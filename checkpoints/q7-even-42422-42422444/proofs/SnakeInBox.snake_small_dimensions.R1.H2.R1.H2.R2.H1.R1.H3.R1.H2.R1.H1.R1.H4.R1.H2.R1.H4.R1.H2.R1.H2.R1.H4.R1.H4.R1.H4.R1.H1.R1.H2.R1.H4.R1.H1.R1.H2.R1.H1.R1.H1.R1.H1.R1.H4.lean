import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32313 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 810733703893778460) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 125356808634426) (lf 1351717) (lf 1351717)) (node (lf 1486229663507824650) (lf 1130512367248523272) (lf 1486229663507824650) (lf 1486229663507824650)) (lf 132507192074417)) (node (node (lf 42333143965709) (lf 131948911968267) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318390292645) (lf 8633995055385167888428) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 138000118136864) (lf 14698569923) (lf 14698569923)) (lf 141303956185305)) (node (node (lf 14161207443) (lf 963886878691065880) (lf 14161207443) (lf 14161207443)) (node (lf 3557072917) (lf 9150639001836842729524) (lf 3557072917) (lf 3557072917)) (node (lf 7181492323) (lf 747672307484590088) (lf 7181492323) (lf 7181492323)) (lf 3178785)) (node (node (lf 972861642219094152) (lf 7822338307344378200092) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14161633475) (lf 119861130461268) (lf 14161633475) (lf 14161633475)) (node (lf 16175145189) (lf 1044943972181000224) (lf 16175145189) (lf 16175145189)) (lf 3424613))) (node (node (node (lf 1204359) (lf 12080701492) (lf 1204359) (lf 1204359)) (node (lf 1026919682161262724) (lf 126458065109076) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1679437) (lf 1130496974353940492) (lf 1679437) (lf 1679437)) (lf 974965)) (node (node (lf 918828891648401540) (lf 131955757736048) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288719399) (lf 8855491092258906521644) (lf 3288719399) (lf 3288719399)) (node (lf 119311441748167) (lf 1130514568150859812) (lf 119311441748167) (lf 119311441748167)) (lf 140754267570412)) (node (node (lf 86321931657349) (lf 112160655638556) (lf 86321931657349) (lf 86321931657349)) (node (lf 1531963) (lf 1035944469373550646) (lf 1531963) (lf 1531963)) (node (lf 13134604255219359170596) (lf 7010429357724455305228) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3391789)) (node (node (lf 120409073885339) (lf 1035947771532460060) (lf 120409073885339) (lf 120409073885339)) (node (lf 15369674949) (lf 9150639019429028773972) (lf 15369674949) (lf 15369674949)) (node (lf 9224444023324234498250) (lf 7969903260431649685546) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3506539))) (node (node (node (lf 9463472261) (lf 16643981319) (lf 9463472261) (lf 9463472261)) (node (lf 58827026571307) (lf 131956697071716) (lf 58827026571307) (lf 58827026571307)) (node (lf 936861435992506508) (lf 1103489670777962516) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023651)) (node (node (lf 1695919) (lf 8633778871607937433624) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 8855274923874838855732) (lf 12819226791) (lf 12819226791)) (node (lf 14564384981) (lf 1130517867088445482) (lf 14564384981) (lf 14564384981)) (lf 3482023)) (node (node (lf 1237015) (lf 8412490002516081475612) (lf 1237015) (lf 1237015)) (node (lf 4094124085) (lf 1080992560946430006) (lf 4094124085) (lf 4094124085)) (node (lf 108203214782563847118798918) (lf 7969741114352389636108) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522875)) (node (node (lf 33537050976269) (lf 14362705964) (lf 33537050976269) (lf 33537050976269)) (node (lf 14430101703) (lf 1080989269525135460) (lf 14430101703) (lf 14430101703)) (lf 1957999) (lf 3506553))) (node (node (node (lf 1237127) (lf 837768490630152203) (lf 1237127) (lf 1237127)) (node (lf 1053944579064430763) (lf 9150395803058917769260) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16174948559) (lf 1130531059885998102) (lf 16174948559) (lf 16174948559)) (lf 2007253)) (node (node (lf 11879456905) (lf 8633850929201975492632) (lf 11879456905) (lf 11879456905)) (node (lf 16174686353) (lf 1026938374865059892) (lf 16174686353) (lf 16174686353)) (node (lf 761941) (lf 1130517868967493702) (lf 761941) (lf 761941)) (lf 3293455)) (node (node (lf 2214797335) (lf 918820090991263772) (lf 2214797335) (lf 2214797335)) (node (lf 17181425840) (lf 981901280690208844) (lf 17181425840) (lf 17181425840)) (node (lf 9076870067985174806694) (lf 7674728321559367811092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375437)) (node (node (lf 2214830097) (lf 131953475846196) (lf 2214830097) (lf 2214830097)) (node (lf 15638077637) (lf 138001997799494) (lf 15638077637) (lf 15638077637)) (lf 8855513644349823500462) (lf 85770966892555)))) (node (node (node (node (lf 286727) (lf 954848891969896476) (lf 286727) (lf 286727)) (node (lf 10773132750418740527108) (lf 136351925076026) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129206509478091) (lf 1130531058946473992) (lf 129206509478091) (lf 129206509478091)) (lf 132507057856721)) (node (node (lf 81000833945388945089052676) (lf 1080966172666970123) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 8634031084182186917932) (lf 130303739125901) (lf 130303739125901)) (node (lf 51133264076821) (lf 138001997414432) (lf 51133264076821) (lf 51133264076821)) (lf 1121531563521933528)) (node (node (lf 46731190509587) (lf 1026940572009267224) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098977826827436180) (lf 1053944574500094006) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15369789635) (lf 7305658325498614562824) (lf 15369789635) (lf 15369789635)) (lf 3227941)) (node (node (lf 118757524668552) (lf 8855355975473992138780) (lf 118757524668552) (lf 118757524668552)) (node (lf 46734412128323) (lf 1026940576035799124) (lf 46734412128323) (lf 46734412128323)) (node (lf 1925227) (lf 1071975465952673824) (lf 1925227) (lf 1925227)) (lf 3359079))) (node (node (node (lf 1597587) (lf 442379) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 1786070) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 1130514566540247052) (lf 42336231399437) (lf 42336231399437)) (lf 974931)) (node (node (lf 385041) (lf 131956026171504) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 954862082686631988) (lf 4228243499) (lf 4228243499)) (node (lf 135804116066455) (lf 1130496976098770982) (lf 135804116066455) (lf 135804116066455)) (lf 210014640652350)) (node (node (lf 117108257235077) (lf 125354795368476) (lf 117108257235077) (lf 117108257235077)) (node (lf 11584834534455804051498) (lf 14631485494) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 128108474179749) (lf 7674512144379207122956) (lf 128108474179749) (lf 128108474179749)) (lf 3522861)) (node (node (lf 120409073868947) (lf 8486529180390187106332) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111747289221) (lf 128657491935338) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224444022773874507946) (lf 8781623053369664536624) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3408241))) (node (node (node (lf 10000375941) (lf 810742494416699403) (lf 10000375941) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 136354877866086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 1103496267847827476) (lf 14027448523) (lf 14027448523)) (lf 2056403)) (node (node (lf 2214731789) (lf 10200989720) (lf 2214731789) (lf 2214731789)) (node (lf 62125695672337) (lf 8412634130898297126964) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564384921) (lf 1130517867491098672) (lf 14564384921) (lf 14564384921)) (lf 3211529)) (node (node (lf 1252030384766599174) (lf 810733698457960476) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 4094074909) (lf 8634031091878768312378) (lf 4094074909) (lf 4094074909)) (node (lf 131407277777063) (lf 8781541968785162420236) (lf 131407277777063) (lf 131407277777063)) (lf 3547567)) (node (node (lf 85837127663781805736230924) (lf 128654404042796) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466157489704943750) (lf 1117019166055792742) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7584210991) (lf 3391869))) (node (node (node (lf 9739988966106397196292) (lf 1026919677798285319) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 119858310594604) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948497) (lf 1130494776270176282) (lf 16174948497) (lf 16174948497)) (lf 8121147495)) (node (node (lf 1204243) (lf 9150395792063801491480) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 1035947773143072820) (lf 3959857203) (lf 3959857203)) (node (lf 6241820701) (lf 1103509466014089296) (lf 6241820701) (lf 6241820701)) (lf 3277079)) (node (node (lf 18143619751945) (lf 1026906483658768412) (lf 18143619751945) (lf 18143619751945)) (node (lf 1597507) (lf 8855392030659290234956) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 747680004065984534) (lf 66528037642343) (lf 66528037642343)) (lf 3490125)) (node (node (lf 2885984291) (lf 14227767350) (lf 2885984291) (lf 2885984291)) (node (lf 15637979273) (lf 1130480481410842632) (lf 15637979273) (lf 15637979273)) (lf 1974385) (lf 128651921014795)))) (node (node (node (node (lf 286739) (lf 1035913685262712860) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 125358016593996) (lf 125906229436579) (lf 125906229436579)) (node (lf 120410416439491) (lf 1103464381473275916) (lf 120410416439491) (lf 120410416439491)) (lf 132506789224625)) (node (node (lf 112710479126669) (lf 1026937272333533268) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739076749) (lf 1117010366875762732) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726246480931749908) (lf 134705744511008) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2056379)) (node (node (lf 46731190509573) (lf 8634103130781108699160) (lf 46731190509573) (lf 46731190509573)) (node (lf 3691307031) (lf 119860458258486) (lf 3691307031) (lf 3691307031)) (node (lf 15504007331) (lf 8560262102494514708488) (lf 15504007331) (lf 15504007331)) (lf 3260711)) (node (node (lf 1270030489893355530) (lf 8486457122796149047324) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 14295802051) (lf 8486529211176512684116) (lf 14295802051) (lf 14295802051)) (node (lf 1630363545429098538) (lf 7453376409769309945894) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3178857))) (node (node (node (lf 872488965) (lf 1753099) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 16644751480) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249052440094493458444) (lf 1130534357749841932) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 679987)) (node (node (lf 1302673) (lf 1080989262411497483) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 1035926877187260468) (lf 7449600047) (lf 7449600047)) (node (lf 9076770979996205891734) (lf 1130512369261789222) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3187075)) (node (node (lf 117110136348821) (lf 136349911810076) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911276715) (lf 125358956118070) (lf 105015911276715) (lf 105015911276715)) (node (lf 9003056068993060733092) (lf 6125012663782550487052) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309873)) (node (node (lf 981886983818403986) (lf 8634112140179386712092) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1630279) (lf 1080989269256700004) (lf 1630279) (lf 1630279)) (node (lf 15906726061) (lf 8781587036667273412678) (lf 15906726061) (lf 15906726061)) (lf 3359091))) (node (node (node (lf 13221666949) (lf 954857684640038923) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431523) (lf 810742494550982700) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 1130493676490096662) (lf 16040714443) (lf 16040714443)) (lf 1728691)) (node (node (lf 3288473609) (lf 14362542104) (lf 3288473609) (lf 3288473609)) (node (lf 1369155862660497424) (lf 963886880570114100) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 136903762026649) (lf 1130517868430622782) (lf 136903762026649) (lf 136903762026649)) (lf 3326217)) (node (node (lf 711652314142883974) (lf 963869286773194780) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228341807) (lf 1117010367815286842) (lf 4228341807) (lf 4228341807)) (node (lf 135805726941383) (lf 8781695091172493295628) (lf 135805726941383) (lf 135805726941383)) (lf 3227975)) (node (node (lf 10537353356) (lf 102266661453876) (lf 10537353356) (lf 10537353356)) (node (lf 13356277897) (lf 8855491123045232099428) (lf 13356277897) (lf 13356277897)) (lf 132507192090831) (lf 3506557))) (node (node (node (lf 1188963496839159814) (lf 1053941275965161483) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 33538124898317) (lf 1116987273641377836) (lf 33538124898317) (lf 33538124898317)) (node (lf 5704933395) (lf 1130511268944838682) (lf 5704933395) (lf 5704933395)) (lf 16712130791)) (node (node (lf 3422773267) (lf 119856968417304) (lf 3422773267) (lf 3422773267)) (node (lf 12148170899) (lf 8486529193584326639668) (lf 12148170899) (lf 12148170899)) (node (lf 729169) (lf 1130534363923857512) (lf 729169) (lf 729169)) (lf 3195163)) (node (node (lf 2214797321) (lf 1116978477548355612) (lf 2214797321) (lf 2214797321)) (node (lf 5570650179) (lf 1053962173263200332) (lf 5570650179) (lf 5570650179)) (node (lf 1621361844068098150) (lf 8560262110191096102934) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3424597)) (node (node (lf 12013838499) (lf 15435874358) (lf 12013838499) (lf 12013838499)) (node (lf 15638143113) (lf 1130488177992351752) (lf 15638143113) (lf 15638143113)) (lf 62129454063665) (lf 810731504870522904)))) (node (node (node (node (lf 1106053) (lf 1080949679992307723) (lf 1106053) (lf 1106053)) (node (lf 125906229436549) (lf 136353133035596) (lf 125906229436549) (lf 125906229436549)) (node (lf 1053955576194228418) (lf 137998104789004) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 8892402629997261095088)) (node (node (lf 112711552835717) (lf 1117009264881107028) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 8486529189186280128556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098997070630109332) (lf 1103478676735262756) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 2056429)) (node (node (lf 117108257235091) (lf 94568469331996) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421721) (lf 1117004865827602486) (lf 3691421721) (lf 3691421721)) (node (lf 1876069) (lf 6051198665889813790732) (lf 1876069) (lf 1876069)) (lf 3195179)) (node (node (lf 102815008792731) (lf 119861130002460) (lf 102815008792731) (lf 102815008792731)) (node (lf 125908377182403) (lf 8634112170965712289876) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307900137643) (lf 8781587019075087368230) (lf 130307900137643) (lf 130307900137643)) (lf 3359083))) (node (node (node (lf 1409392645) (lf 15301640203) (lf 1409392645) (lf 1409392645)) (node (lf 126455515504774) (lf 16107913328) (lf 126455515504774) (lf 126455515504774)) (node (lf 114912724082829) (lf 1103473178103300116) (lf 114912724082829) (lf 114912724082829)) (lf 2007267)) (node (node (lf 1433735) (lf 1117021358502264843) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 981886985428222004) (lf 16040468655) (lf 16040468655)) (node (lf 8120901717) (lf 1130500274902138922) (lf 8120901717) (lf 8120901717)) (lf 3252619)) (node (node (lf 7822230220957885309074) (lf 7527046286976412385308) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1126004372998078618) (lf 1035953265466703926) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 61029942616135) (lf 6272631652368769122316) (lf 61029942616135) (lf 61029942616135)) (lf 3359035)) (node (node (lf 18143888236557) (lf 11543167020) (lf 18143888236557) (lf 18143888236557)) (node (lf 1468229558381068294) (lf 1080992567791583338) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 15906676941) (lf 8781623070961850581072) (lf 15906676941) (lf 15906676941)) (lf 3408249))) (node (node (node (lf 188423) (lf 1053936879865249836) (lf 188423) (lf 188423)) (node (lf 129205167055019) (lf 963869287846936620) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583965261) (lf 1130507970141470742) (lf 7583965261) (lf 7583965261)) (lf 958549)) (node (node (lf 5436219409) (lf 128653061865496) (lf 5436219409) (lf 5436219409)) (node (lf 16174686383) (lf 8634031088580233429044) (lf 16174686383) (lf 16174686383)) (node (lf 137453652033738) (lf 1103496271069052996) (lf 137453652033738) (lf 137453652033738)) (lf 3162383)) (node (node (lf 1253401) (lf 8633886960198017777692) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 1117012566838542394) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394278) (lf 7453223277486374420500) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162443)) (node (node (lf 12819095707) (lf 14631206964) (lf 12819095707) (lf 12819095707)) (node (lf 15638143175) (lf 9150666050922397696102) (lf 15638143175) (lf 15638143175)) (lf 131407411994831) (lf 3408255))) (node (node (node (lf 221195) (lf 116557292929078) (lf 221195) (lf 221195)) (node (lf 11068316686594672508964) (lf 7822338316140471222316) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14295916691) (lf 1130531060154433562) (lf 14295916691) (lf 14295916691)) (lf 2039929)) (node (node (lf 12013707411) (lf 1116976278525100056) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 8634112153373526245428) (lf 1482805) (lf 1482805)) (node (lf 1585317652275527712) (lf 7969660047360073564168) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3375389)) (node (node (lf 84122774184073) (lf 8412553052910864777244) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161584323) (lf 9150611993433217990732) (lf 14161584323) (lf 14161584323)) (node (lf 136905372803303) (lf 909820588183601184) (lf 136905372803303) (lf 136905372803303)) (lf 3490145)) (node (node (lf 15235080355) (lf 112162668904506) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874766020744) (lf 1103473177297993736) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 1657386792259289136) (lf 1053925882802143243))))) (node (node (node (node (node (lf 155653) (lf 810733698323546123) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 126456320278586) (lf 55528894275619) (lf 55528894275619)) (node (lf 1486246156249423882) (lf 1130514566271811592) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 141303419363537)) (node (node (lf 42333143932933) (lf 918836583665713163) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318390292621) (lf 9150503889449974857772) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 138000520839200) (lf 14698569875) (lf 14698569875)) (lf 9445854497302812360920)) (node (node (lf 12013756563) (lf 8412670144302153367576) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025196665124454420) (lf 9150666023434607001652) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6913024067) (lf 1044909887320227848) (lf 6913024067) (lf 6913024067)) (lf 3211553)) (node (node (lf 118757524684948) (lf 8412634117704157593628) (lf 118757524684948) (lf 118757524684948)) (node (lf 15235375299) (lf 1026938377012543572) (lf 15235375299) (lf 15235375299)) (node (lf 16712016101) (lf 1044949469739221024) (lf 16712016101) (lf 16712016101)) (lf 3457381))) (node (node (node (lf 1335431) (lf 12080021515) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 128657088397396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921925) (lf 1103486371706159116) (lf 44535388921925) (lf 44535388921925)) (lf 958563)) (node (node (lf 918828892453732493) (lf 126458468032614) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228259887) (lf 9150638997438796218412) (lf 4228259887) (lf 4228259887)) (node (lf 135804250415303) (lf 1103496268921569316) (lf 135804250415303) (lf 135804250415303)) (lf 974959)) (node (node (lf 99516339658901) (lf 116558702215196) (lf 99516339658901) (lf 99516339658901)) (node (lf 33539064422427) (lf 1053958868151468086) (lf 33539064422427) (lf 33539064422427)) (node (lf 13134604253569890156580) (lf 7231790286609372577804) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3440941)) (node (node (lf 102815008776339) (lf 1053962170041974812) (lf 102815008776339) (lf 102815008776339)) (node (lf 14295801989) (lf 9150666041026793046100) (lf 14295801989) (lf 14295801989)) (node (lf 9224444023324234498218) (lf 8560199070791429079082) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3539307))) (node (node (node (lf 10000343173) (lf 16644104312) (lf 10000343173) (lf 10000343173)) (node (lf 58826892337187) (lf 136354743648356) (lf 58826892337187) (lf 58826892337187)) (node (lf 1062963875027697804) (lf 1103490770289606676) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2023635)) (node (node (lf 927837191354318982) (lf 9150287705672744402968) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452263) (lf 9150422829054728552500) (lf 16040452263) (lf 16040452263)) (node (lf 136903762043093) (lf 1130534359763107882) (lf 136903762043093) (lf 136903762043093)) (lf 3514795)) (node (node (lf 10256632912558071889926) (lf 8486276978811053899804) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4094124077) (lf 1117021358502264886) (lf 4094124077) (lf 4094124077)) (node (lf 108203214782563847118798886) (lf 8781397853597086302220) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244351)) (node (node (lf 85837127663781805736280084) (lf 14631141420) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15503843527) (lf 1117018066544164964) (lf 15503843527) (lf 15503843527)) (lf 62129856929895) (lf 3187075))) (node (node (node (lf 1368199) (lf 954862086109429812) (lf 1368199) (lf 1368199)) (node (lf 1053944578930204834) (lf 837764092583657516) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 16174948557) (lf 1130534358420930582) (lf 16174948557) (lf 16174948557)) (lf 2007221)) (node (node (lf 14026940553) (lf 963869286504759320) (lf 14026940553) (lf 14026940553)) (node (lf 1080961229026328720) (lf 1053959972629332020) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 761933) (lf 1130534361642156102) (lf 761933) (lf 761933)) (lf 3326223)) (node (node (lf 1677910025) (lf 954848888547098652) (lf 1677910025) (lf 1677910025)) (node (lf 2097342) (lf 8412670172889455689804) (lf 2097342) (lf 2097342)) (node (lf 1908841) (lf 7969885233938512265236) (lf 1908841) (lf 1908841)) (lf 3391821)) (node (node (lf 1297054836503805968) (lf 136351522422836) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14027366537) (lf 138002668888144) (lf 14027366537) (lf 14027366537)) (lf 1080995317913600174) (lf 1105931)))) (node (node (node (node (lf 155659) (lf 117658214260764) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 116561923440716) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410282221763) (lf 1130534357481406472) (lf 120410282221763) (lf 120410282221763)) (lf 132507057856689)) (node (node (lf 81000834017446539126980612) (lf 1026932871938015243) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 9150539918246993887276) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 138002265882656) (lf 48933972254741) (lf 48933972254741)) (lf 1153058410180968664)) (node (node (lf 29139004497941) (lf 1053962169773539352) (lf 29139004497941) (lf 29139004497941)) (node (lf 134152566636692) (lf 1080966172666970166) (lf 134152566636692) (lf 134152566636692)) (node (lf 15369789603) (lf 8781397851398063046664) (lf 15369789603) (lf 15369789603)) (lf 3162407)) (node (node (lf 1269787) (lf 9150503880653881835548) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 1053962173800071252) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 1071984262045827104) (lf 61030076604459) (lf 61030076604459)) (lf 3408231))) (node (node (node (lf 1597603) (lf 12482723851) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 15302574180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 1103496267310956556) (lf 44535388872717) (lf 44535388872717)) (lf 974899)) (node (node (lf 385035) (lf 131956025982987) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 117659824209972) (lf 7449468971) (lf 7449468971)) (node (lf 1108004270019068102) (lf 1130500274633703462) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 17249018097)) (node (node (lf 117110136316053) (lf 126454307012636) (lf 117110136316053) (lf 117110136316053)) (node (lf 11584834534455804051482) (lf 126458199326774) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 130307497435301) (lf 7969660049559096819724) (lf 130307497435301) (lf 130307497435301)) (lf 3178801)) (node (node (lf 837756402579759250) (lf 8634103132980131954716) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 125907840311429) (lf 131956026818672) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177963) (lf 8560199086184591867974) (lf 16175177963) (lf 16175177963)) (lf 3441009))) (node (node (node (lf 11074117765) (lf 94561624227851) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 131957099724906) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448519) (lf 1130534358286712852) (lf 14027448519) (lf 14027448519)) (lf 2056371)) (node (node (lf 3288473613) (lf 102264782405656) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227842879504) (lf 8486421107193269551156) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 136903762043033) (lf 1130534360165761072) (lf 136903762043033) (lf 136903762043033)) (lf 3227913)) (node (node (lf 118207768879251) (lf 6862999529118679597084) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094009373) (lf 8855392020763685584954) (lf 4094009373) (lf 4094009373)) (node (lf 128108608413863) (lf 8781587004781436207116) (lf 128108608413863) (lf 128108608413863)) (lf 3195205)) (node (node (lf 86322065875085) (lf 131952938975276) (lf 86322065875085) (lf 86322065875085)) (node (lf 14027382981) (lf 1080992568060018794) (lf 14027382981) (lf 14027382981)) (lf 7449960551) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 1026919680147488820) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538393350187) (lf 1026915279751790636) (lf 33538393350187) (lf 33538393350187)) (node (lf 1080978823360118928) (lf 1130496975293464602) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 8121147447)) (node (node (lf 1543675923) (lf 918817891968008216) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 1053962171652587572) (lf 3959873587) (lf 3959873587)) (node (lf 6241755165) (lf 1130531063778312272) (lf 6241755165) (lf 6241755165)) (lf 3293463)) (node (node (lf 2214797333) (lf 1035913683047727132) (lf 2214797333) (lf 2214797333)) (node (lf 4765294659) (lf 9150539935839179931724) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 891795194289324054) (lf 66528037642341) (lf 66528037642341)) (lf 3539277)) (node (node (lf 2886000675) (lf 1753142) (lf 2886000675) (lf 2886000675)) (node (lf 15638143185) (lf 1103463281693196296) (lf 15638143185) (lf 15638143185)) (lf 62129856913489) (lf 10200743943)))) (node (node (node (node (lf 548883) (lf 1053928083772227612) (lf 548883) (lf 548883)) (node (lf 99517413499013) (lf 126457528238156) (lf 99517413499013) (lf 99517413499013)) (node (lf 129207314800843) (lf 1130485979237498892) (lf 129207314800843) (lf 129207314800843)) (lf 141303419117745)) (node (node (lf 112711552868493) (lf 1053958870097805396) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 1035947772606201900) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974726248130400518164) (lf 138004682096672) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 761917)) (node (node (lf 46732801187861) (lf 9150611964845915668504) (lf 46732801187861) (lf 46732801187861)) (node (lf 7986405399) (lf 1026932871938015286) (lf 7986405399) (lf 7986405399)) (node (lf 15772442819) (lf 5534689831825006821388) (lf 15772442819) (lf 15772442819)) (lf 3309863)) (node (node (lf 1270046982634954762) (lf 8634031075386093895708) (lf 1270046982634954762) (lf 1270046982634954762)) (node (lf 15369543875) (lf 8634103163766457532500) (lf 15369543875) (lf 15369543875)) (node (lf 1630363545428901930) (lf 8560199068592405823526) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3211625))) (node (node (node (lf 1409359877) (lf 1785991) (lf 1409359877) (lf 1409359877)) (node (lf 95668720124038) (lf 15302606948) (lf 95668720124038) (lf 95668720124038)) (node (lf 12249052438445024641036) (lf 1130488178797658132) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 13651122103079349665842)) (node (node (lf 1433745) (lf 1080992560946429963) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 1053941275965177908) (lf 11879702699) (lf 11879702699)) (node (lf 1108004270018969750) (lf 1130514568285077542) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3195139)) (node (node (lf 117110136283269) (lf 6641602571436743295004) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911211163) (lf 128657491050550) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003074083391570215076) (lf 7305604284502109274124) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391797)) (node (node (lf 981886983952621714) (lf 8855491083462813499420) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 179225160597510) (lf 1117018066275729508) (lf 179225160597510) (lf 179225160597510)) (node (lf 16175177957) (lf 8781695123058330501190) (lf 16175177957) (lf 16175177957)) (lf 3424627))) (node (node (node (lf 13221798021) (lf 119858310512651) (lf 13221798021) (lf 13221798021)) (node (lf 129204227498147) (lf 6862999537914772619308) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714439) (lf 1130494776001740822) (lf 16040714439) (lf 16040714439)) (lf 9224480056518695862450)) (node (node (lf 5435957257) (lf 14630977560) (lf 5435957257) (lf 5435957257)) (node (lf 1369155862660481040) (lf 981901279079596084) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 16711884953) (lf 1130531062570352702) (lf 16711884953) (lf 16711884953)) (lf 3178765)) (node (node (lf 963853893275631750) (lf 981883685282676764) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228309039) (lf 1035947773545726010) (lf 4228309039) (lf 4228309039)) (node (lf 135805726941351) (lf 675621310113693716) (lf 135805726941351) (lf 135805726941351)) (lf 3260743)) (node (node (lf 86321998758028) (lf 112162266251316) (lf 86321998758028) (lf 86321998758028)) (node (lf 14564335815) (lf 9150639028225121796196) (lf 14564335815) (lf 14564335815)) (lf 132507192090799) (lf 3539325))) (node (node (node (lf 10268844169) (lf 1080962875676033076) (lf 10268844169) (lf 10268844169)) (node (lf 33538393350181) (lf 981886984891351084) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430150867) (lf 1130512368456482842) (lf 14430150867) (lf 14430150867)) (lf 16712130775)) (node (node (lf 5570256915) (lf 1026904284635512856) (lf 5570256915) (lf 5570256915)) (node (lf 12550824099) (lf 8634103146174271488052) (lf 12550824099) (lf 12550824099)) (node (lf 729121) (lf 5460866824533992112136) (lf 729121) (lf 729121)) (lf 3244315)) (node (node (lf 48930482233353) (lf 7822257242551085383708) (lf 48930482233353) (lf 48930482233353)) (node (lf 6644392003) (lf 1117012568046501964) (lf 6644392003) (lf 6644392003)) (node (lf 132506789404901) (lf 765702099425329184) (lf 132506789404901) (lf 132506789404901)) (lf 3473749)) (node (node (lf 15235063971) (lf 15704342582) (lf 15235063971) (lf 15235063971)) (node (lf 1044953874766020804) (lf 134699301470216) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 1657386792662138960) (lf 83571943850008)))) (node (node (node (node (lf 1204357) (lf 1116978478555529244) (lf 1204357) (lf 1204357)) (node (lf 810742502000967812) (lf 14363033684) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1053962173398221003) (lf 1130493675819008012) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 9445818464107209818288)) (node (node (lf 112711552966797) (lf 14631485575) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 8634103141776224976940) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9002984002601856041108) (lf 1130500274499485732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2105589)) (node (node (lf 99516339626131) (lf 98966515908636) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120623157) (lf 117661971939382) (lf 8120623157) (lf 8120623157)) (node (lf 57731139264581) (lf 6124985642184786214924) (lf 57731139264581) (lf 57731139264581)) (lf 3244331)) (node (node (lf 120407194837147) (lf 1053959971018719260) (lf 120407194837147) (lf 120407194837147)) (node (lf 14295867589) (lf 8855473099850629562452) (lf 14295867589) (lf 14295867589)) (node (lf 131407411962027) (lf 8781623047872106397734) (lf 131407411962027) (lf 131407411962027)) (lf 3391851))) (node (node (node (lf 2483134469) (lf 15435874315) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 16644784248) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 1130496974890811412) (lf 112713566560397) (lf 112713566560397)) (lf 2007251)) (node (node (lf 1695879) (lf 85772107743256) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 8412553066105004310580) (lf 11745452199) (lf 11745452199)) (node (lf 5973385241) (lf 1130507971483648042) (lf 5973385241) (lf 5973385241)) (lf 3293443)) (node (node (lf 7822230218758660702340) (lf 7822194192156302082076) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126004372998013082) (lf 1053967664244621366) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 61029942616103) (lf 7453223273088327909388) (lf 61029942616103) (lf 61029942616103)) (lf 3391803)) (node (node (lf 51129505521691) (lf 102266124582956) (lf 51129505521691) (lf 51129505521691)) (node (lf 13893165251) (lf 1117021364810612842) (lf 13893165251) (lf 13893165251)) (node (lf 15906676909) (lf 8781695128555888640080) (lf 15906676909) (lf 15906676909)) (lf 3424633))) (node (node (node (lf 319495) (lf 1053936877918584843) (lf 319495) (lf 319495)) (node (lf 129205167022243) (lf 8412526040109193527340) (lf 129205167022243) (lf 129205167022243)) (node (lf 1513271052884082704) (lf 1130512368188047382) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 958517)) (node (node (lf 9731940489) (lf 131951596797976) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 8855392017465150701620) (lf 11879686289) (lf 11879686289)) (node (lf 137453652033690) (lf 1103509465208782916) (lf 137453652033690) (lf 137453652033690)) (lf 3211535)) (node (node (lf 13745439023113) (lf 8855247889082935050268) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015844126878) (lf 9150611983537613340730) (lf 105015844126878) (lf 105015844126878)) (node (lf 8781695141208057757862) (lf 7969741118750436147220) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3195211)) (node (node (lf 12819095703) (lf 125356405981236) (lf 12819095703) (lf 12819095703)) (node (lf 14564253833) (lf 9150666053121420951658) (lf 14564253833) (lf 14564253833)) (lf 131407411994799) (lf 3441023))) (node (node (node (lf 352267) (lf 125353386082358) (lf 352267) (lf 352267)) (node (lf 11068316686594672508940) (lf 981896880496148524) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14698602707) (lf 1130534358689366042) (lf 14698602707) (lf 14698602707)) (lf 8121147497)) (node (node (lf 14161191059) (lf 7527109335172172431384) (lf 14161191059) (lf 14161191059)) (node (lf 3557187605) (lf 8855473082258443518004) (lf 3557187605) (lf 3557187605)) (node (lf 1859683) (lf 675614713043927048) (lf 1859683) (lf 1859683)) (lf 3391773)) (node (node (lf 119307280507017) (lf 8633913981795782049820) (lf 119307280507017) (lf 119307280507017)) (node (lf 15235326147) (lf 9150621000632472748108) (lf 15235326147) (lf 15235326147)) (node (lf 16175145191) (lf 936845484885409824) (lf 16175145191) (lf 16175145191)) (lf 3514795)) (node (node (lf 12013887651) (lf 116560715481146) (lf 12013887651) (lf 12013887651)) (node (lf 1044953874766004360) (lf 1130494775062216712) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 132507192107217) (lf 1080947482513244184))))) (node (node (node (node (node (lf 286725) (lf 85770967105564) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 128655343566906) (lf 55528894341157) (lf 55528894341157)) (node (lf 1486246156182241290) (lf 1130517864806744072) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 141303419363505)) (node (node (lf 42334217805837) (lf 119859250151435) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 8412670155297269645356) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 138001460477984) (lf 1744981) (lf 1744981)) (lf 1153058410315284712)) (node (node (lf 14161240211) (lf 9150539907251877609496) (lf 14161240211) (lf 14161240211)) (node (lf 134152566751396) (lf 954865381221548086) (lf 134152566751396) (lf 134152566751396)) (node (lf 15504023779) (lf 1071931485487104008) (lf 15504023779) (lf 15504023779)) (lf 3244321)) (node (node (lf 972861642219094152) (lf 8486421093999130017820) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8338874188302428700867) (lf 1053959974776815700) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16712081641) (lf 1071971067906097184) (lf 16712081641) (lf 16712081641)) (lf 3506533))) (node (node (node (lf 1597575) (lf 442375) (lf 1597575) (lf 1597575)) (node (lf 1026919682631049348) (lf 131955623329876) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 51132727140427) (lf 1130507969470382092) (lf 51132727140427) (lf 51132727140427)) (lf 958515)) (node (node (lf 918828892453707908) (lf 128657491050503) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7449485359) (lf 837768490630168628) (lf 7449485359) (lf 7449485359)) (node (lf 119311441649815) (lf 1103500666968145956) (lf 119311441649815) (lf 119311441649815)) (lf 974911)) (node (node (lf 117108525703317) (lf 14362574876) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638576050203) (lf 1080980466318344246) (lf 34638576050203) (lf 34638576050203)) (node (lf 13134604255219358924836) (lf 7305577262904345001996) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3457325)) (node (node (lf 120407194820755) (lf 1080983767806246940) (lf 120407194820755) (lf 120407194820755)) (node (lf 15369543813) (lf 125358957052004) (lf 15369543813) (lf 15369543813)) (node (lf 9224444023324234301610) (lf 7969930285327948841008) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 16643981323) (lf 11074084997) (lf 11074084997)) (node (lf 58827831877675) (lf 128658296356966) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062962225558880396) (lf 1130512368053829652) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2023603)) (node (node (lf 1187857) (lf 94568200896536) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 7822338320538517733428) (lf 16040583343) (lf 16040583343)) (node (lf 119311441764505) (lf 1130507971886301232) (lf 119311441764505) (lf 119311441764505)) (lf 3383707)) (node (node (lf 1252013892092182534) (lf 8633850931400998748188) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 4094124061) (lf 7822338323837052616762) (lf 4094124061) (lf 4094124061)) (node (lf 108203214782563847118569510) (lf 7453250294686092181516) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3309887)) (node (node (lf 85837127663781805736280076) (lf 125355869110316) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15503909063) (lf 1053968771272491110) (lf 15503909063) (lf 15503909063)) (lf 7584211051) (lf 3219847))) (node (node (node (lf 1630343) (lf 117659824873524) (lf 1630343) (lf 1630343)) (node (lf 1053944579064422562) (lf 918828887084285996) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14027432081) (lf 137999044313114) (lf 14027432081) (lf 14027432081)) (lf 2023543)) (node (node (lf 14027202705) (lf 8412526029114077249560) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 1117010367412633652) (lf 1466419) (lf 1466419)) (node (lf 761885) (lf 1130517869235929162) (lf 761885) (lf 761885)) (lf 3162391)) (node (node (lf 48929945346057) (lf 117658213597212) (lf 48929945346057) (lf 48929945346057)) (node (lf 17181425840) (lf 8486457149184428113996) (lf 17181425840) (lf 17181425840)) (node (lf 62129454243941) (lf 7674755343157132083220) (lf 62129454243941) (lf 62129454243941)) (lf 3440973)) (node (node (lf 1335331) (lf 12482723894) (lf 1335331) (lf 1335331)) (node (lf 15638143173) (lf 138004682154094) (lf 15638143173) (lf 15638143173)) (lf 1080995317645164718) (lf 98965106622475)))) (node (node (node (node (lf 286731) (lf 119857236639755) (lf 286731) (lf 286731)) (node (lf 99517413499043) (lf 14362968140) (lf 99517413499043) (lf 99517413499043)) (node (lf 129206375243971) (lf 1103463281961631756) (lf 129206375243971) (lf 129206375243971)) (lf 132507057660081)) (node (node (lf 95117487743109) (lf 1053954470104891403) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577765) (lf 119861130133548) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400632900) (lf 138002668584992) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056427)) (node (node (lf 46731190542357) (lf 1080983767537811480) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309031) (lf 1116994970222805046) (lf 4228309031) (lf 4228309031)) (node (lf 15772475619) (lf 7453250292487068925960) (lf 15772475619) (lf 15772475619)) (lf 3211559)) (node (node (lf 32437539397651) (lf 981901277468983324) (lf 32437539397651) (lf 32437539397651)) (node (lf 11953940565911115702276) (lf 1080983771564343380) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 58830516477995) (lf 7453250307880231714852) (lf 58830516477995) (lf 58830516477995)) (lf 3424615))) (node (node (node (lf 873787397950718084) (lf 13690830859) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10847144912192639614982) (lf 15436791910) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 51132458639373) (lf 1130517865075179532) (lf 51132458639373) (lf 51132458639373)) (lf 811091)) (node (node (lf 385031) (lf 136354072682616) (lf 385031) (lf 385031)) (node (lf 4228243495) (lf 119858847465524) (lf 4228243495) (lf 4228243495)) (node (lf 972895731106496662) (lf 1130507971215212582) (lf 972895731106496662) (lf 972895731106496662)) (lf 2105593)) (node (node (lf 99516339626117) (lf 128653330300956) (lf 99516339626117) (lf 99516339626117)) (node (lf 11584825526706189451290) (lf 128657222615094) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9003074085041039229124) (lf 8559955859918876213260) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211569)) (node (node (lf 981871590655615122) (lf 8855464061865049227292) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 125908377182341) (lf 136354073329784) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906726117) (lf 8781560015069509140550) (lf 15906726117) (lf 15906726117)) (lf 3457393))) (node (node (node (lf 13221601413) (lf 837764092583575563) (lf 13221601413) (lf 13221601413)) (node (lf 96218878664867) (lf 136355146301546) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040730831) (lf 1130488178931875862) (lf 16040730831) (lf 16040730831)) (lf 1859795)) (node (node (lf 5435957261) (lf 112160387203096) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795126800) (lf 8633995059783214399540) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16711885013) (lf 1130512370872401982) (lf 16711885013) (lf 16711885013)) (lf 3260681)) (node (node (lf 118208171548823) (lf 7527082315773431414812) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564735) (lf 9150539925943575281722) (lf 1564735) (lf 1564735)) (node (lf 131407143526599) (lf 8560262104693537964044) (lf 131407143526599) (lf 131407143526599)) (lf 3162439)) (node (node (lf 86321998758028) (lf 136350985551916) (lf 86321998758028) (lf 86321998758028)) (node (lf 14564253893) (lf 1117021365079048298) (lf 14564253893) (lf 14564253893)) (lf 7449960495) (lf 3441021))) (node (node (node (lf 1188959098322862084) (lf 1035926879402246196) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 33538124898341) (lf 1035922479140749356) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 1130500273828397082) (lf 1728595) (lf 1728595)) (lf 974951)) (node (node (lf 1812111379) (lf 954846689523843096) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 1080983769416859700) (lf 12550840499) (lf 12550840499)) (node (lf 761945) (lf 1130534362313244752) (lf 761945) (lf 761945)) (lf 3326231)) (node (node (lf 1677893641) (lf 1053928081825644572) (lf 1677893641) (lf 1677893641)) (node (lf 5033730115) (lf 119861130395724) (lf 5033730115) (lf 5033730115)) (node (lf 1621357445551800420) (lf 1044917583901622294) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3178833)) (node (node (lf 11208532131) (lf 1785910) (lf 11208532131) (lf 11208532131)) (node (lf 14564335753) (lf 1103464381204840456) (lf 14564335753) (lf 14564335753)) (lf 62129856913457) (lf 10201653272)))) (node (node (node (node (lf 548899) (lf 1053928081825431563) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 128656551526476) (lf 125906229502117) (lf 125906229502117)) (node (lf 129207314768067) (lf 1130488178260787212) (lf 129207314768067) (lf 129207314768067)) (lf 9445818464107210014928)) (node (node (lf 95118293049477) (lf 1053958868151468043) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907620) (lf 1053962171115716652) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307415701) (lf 1103475378200330276) (lf 119311307415701) (lf 119311307415701)) (lf 208914994659388)) (node (node (lf 86321931657363) (lf 8855491081263790243864) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638307680295) (lf 1035940071326974006) (lf 34638307680295) (lf 34638307680295)) (node (lf 15772442787) (lf 5682263784414951669772) (lf 15772442787) (lf 15772442787)) (lf 3326247)) (node (node (lf 1270046982567772170) (lf 8855392004271011168284) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 117111747289283) (lf 8855464092651374805076) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630361895557480490) (lf 8781559997477323096102) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3228009))) (node (node (node (lf 2483101701) (lf 1785867) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 15436824678) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249052440094493409292) (lf 137998641659924) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 2023669)) (node (node (lf 1695889) (lf 1117021358502264839) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 1080962874132054068) (lf 11879702695) (lf 11879702695)) (node (lf 1108003719927611542) (lf 1130517866820010022) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3219847)) (node (node (lf 6641530511650192507012) (lf 774704901438930972) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 102816351084699) (lf 131956025983030) (lf 102816351084699) (lf 102816351084699)) (node (lf 9003074085041038983332) (lf 8781343810401557757964) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424565)) (node (node (lf 1286173) (lf 9150638988642703196188) (lf 1286173) (lf 1286173)) (node (lf 1468229558381068294) (lf 1053968771004055654) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16175177933) (lf 8781695125257353756746) (lf 16175177933) (lf 16175177933)) (lf 3252619))) (node (node (node (lf 1105927) (lf 1026915279751708683) (lf 1105927) (lf 1105927)) (node (lf 129205167038635) (lf 7527082324569524437036) (lf 129205167038635) (lf 129205167038635)) (node (lf 1071971074416656582) (lf 1130496975025029142) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 991349)) (node (node (lf 3288604689) (lf 125354526933016) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 8412670159695316156468) (lf 11879702701) (lf 11879702701)) (node (lf 1117012018962530456) (lf 1130534361105285182) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3195149)) (node (node (lf 963857191877664902) (lf 8412526031313100505116) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1432179320012849198) (lf 1053962172055240762) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 131407143297191) (lf 7969669061156398088212) (lf 131407143297191) (lf 131407143297191)) (lf 3293511)) (node (node (lf 10537304204) (lf 116560312827956) (lf 10537304204) (lf 10537304204)) (node (lf 15638077639) (lf 9150666049822886068324) (lf 15638077639) (lf 15638077639)) (lf 132507192058063) (lf 3359103))) (node (node (node (lf 684626317392527492) (lf 1080962874132037643) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055082509) (lf 8486340038001930223660) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 1130514567479771162) (lf 14698586323) (lf 14698586323)) (lf 16577781975)) (node (node (lf 10134659219) (lf 1035911484024471576) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 8855464075059188760628) (lf 12550824083) (lf 12550824083)) (node (lf 663585) (lf 5534689829625983565832) (lf 663585) (lf 663585)) (lf 3277083)) (node (node (lf 5972959257) (lf 963872585308127260) (lf 5972959257) (lf 5972959257)) (node (lf 13356277955) (lf 8486529206778466173004) (lf 13356277955) (lf 13356277955)) (node (lf 136904835916005) (lf 909817289648668704) (lf 136904835916005) (lf 136904835916005)) (lf 3490133)) (node (node (lf 11476983971) (lf 16107044918) (lf 11476983971) (lf 11476983971)) (node (lf 1044949476048404616) (lf 137997836353544) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 1657386792662138928) (lf 1026904286984699928)))) (node (node (node (node (lf 1335429) (lf 11543085067) (lf 1335429) (lf 1335429)) (node (lf 1026919682631049378) (lf 14631469140) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1053962173263995074) (lf 1103473177566429196) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 9445818464106941382832)) (node (node (lf 774704907479523460) (lf 128657222852714) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1433647) (lf 9150611975841031946284) (lf 1433647) (lf 1433647)) (node (lf 1098995421161226388) (lf 1130507971080994852) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2105581)) (node (node (lf 117108525670547) (lf 10469425180) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120623129) (lf 119860995194934) (lf 8120623129) (lf 8120623129)) (node (lf 57731139018789) (lf 6272559594774731063308) (lf 57731139018789) (lf 57731139018789)) (lf 3309867)) (node (node (lf 102814874558611) (lf 1117010365802020892) (lf 102814874558611) (lf 102814874558611)) (node (lf 15369609413) (lf 9150621005030519259220) (lf 15369609413) (lf 15369609413)) (node (lf 131407411765419) (lf 7453277332776530870314) (lf 131407411765419) (lf 131407411765419)) (lf 3441003))) (node (node (node (lf 4630618117) (lf 15704342539) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 126459138850916) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 1103486372243030036) (lf 114912724033677) (lf 114912724033677)) (lf 2007219)) (node (node (lf 1433759) (lf 702645108377616408) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 8486340042399976734772) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865689) (lf 1130512369530224682) (lf 66526426865689) (lf 66526426865689)) (lf 3318163)) (node (node (lf 7822230220957683957892) (lf 963864888726618140) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1126002723126591642) (lf 1117018059967332406) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 57731273252903) (lf 7969732107153134878732) (lf 57731273252903) (lf 57731273252903)) (lf 3440955)) (node (node (lf 15944730714125) (lf 112161729380396) (lf 15944730714125) (lf 15944730714125)) (node (lf 14430036163) (lf 1035953273251348580) (lf 14430036163) (lf 14430036163)) (node (lf 15906480301) (lf 8781695132953935151192) (lf 15906480301) (lf 15906480301)) (lf 3449251))) (node (node (node (lf 581639) (lf 1080958476085461003) (lf 581639) (lf 581639)) (node (lf 837765199746654370) (lf 8486313016404165951532) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14027448525) (lf 1130514567211335702) (lf 14027448525) (lf 14027448525)) (lf 2040053)) (node (node (lf 11879456909) (lf 136349643374616) (lf 11879456909) (lf 11879456909)) (node (lf 16174686381) (lf 9150539922645040398388) (lf 16174686381) (lf 16174686381)) (node (lf 137453651968154) (lf 1130534361507938372) (lf 137453651968154) (lf 137453651968154)) (lf 3244303)) (node (node (lf 1677910037) (lf 9150395794262824747036) (lf 1677910037) (lf 1677910037)) (node (lf 17248542897) (lf 8855491099955487916090) (lf 17248542897) (lf 17248542897)) (node (lf 9076843046387410583718) (lf 7969849205141493235732) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260747)) (node (node (lf 104464276209814) (lf 126455917625396) (lf 104464276209814) (lf 104464276209814)) (node (lf 15637995657) (lf 137998776573974) (lf 15637995657) (lf 15637995657)) (lf 1080995317913796814) (lf 3473791))) (node (node (node (lf 614411) (lf 125351036895243) (lf 614411) (lf 614411)) (node (lf 11068316684945203691532) (lf 8412634126500250615852) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14430134467) (lf 134701180551200) (lf 14430134467) (lf 14430134467)) (lf 8121032793)) (node (node (lf 10403111059) (lf 8633995044390051610648) (lf 10403111059) (lf 10403111059)) (node (lf 4094074917) (lf 9150620987438333214772) (lf 4094074917) (lf 4094074917)) (node (lf 6913040483) (lf 7969669054559328321544) (lf 6913040483) (lf 6913040483)) (lf 3490077)) (node (node (lf 119307280490633) (lf 8855274910680699322396) (lf 119307280490633) (lf 119307280490633)) (node (lf 13624729795) (lf 8855491109851092566092) (lf 13624729795) (lf 13624729795)) (node (lf 16712016103) (lf 1044931877552914464) (lf 16712016103) (lf 16712016103)) (lf 3375461)) (node (node (lf 15235113123) (lf 14362820666) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 1130496974085505032) (lf 1663051) (lf 1663051)) (lf 132507192107185) (lf 10469212171))))) (node (node (node (node (node (lf 548869) (lf 837755296490422283) (lf 548869) (lf 548869)) (node (lf 55528894275589) (lf 131953878499386) (lf 55528894275589) (lf 55528894275589)) (node (lf 120410416455883) (lf 1130522262853320712) (lf 120410416455883) (lf 120410416455883)) (lf 132507191877809)) (node (node (lf 80999653353768227677749252) (lf 1053944574500093963) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 8486457131592242069548) (lf 130303739125925) (lf 130303739125925)) (node (lf 46734814781461) (lf 134703328296992) (lf 46734814781461) (lf 46734814781461)) (lf 1153058410315284696)) (node (node (lf 1220629) (lf 1117010365533585432) (lf 1220629) (lf 1220629)) (node (lf 134152566751380) (lf 1026922976333217846) (lf 134152566751380) (lf 134152566751380)) (node (lf 15772459235) (lf 7453223270889304653832) (lf 15772459235) (lf 15772459235)) (lf 3195173)) (node (node (lf 118757524684936) (lf 8633995046589074866204) (lf 118757524684936) (lf 118757524684936)) (node (lf 1613893) (lf 1117010369560117332) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465828) (lf 1044953867785797664) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3539301))) (node (node (node (lf 1335443) (lf 1105974) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 136353669906516) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921869) (lf 1130512367516958732) (lf 44535388921869) (lf 44535388921869)) (lf 974947)) (node (node (lf 139275) (lf 128657491050507) (lf 139275) (lf 139275)) (node (lf 3154468903) (lf 918833285130797108) (lf 3154468903) (lf 3154468903)) (node (lf 118211661586583) (lf 1130534359360454692) (lf 118211661586583) (lf 118211661586583)) (lf 909375)) (node (node (lf 99516071190661) (lf 14631010332) (lf 99516071190661) (lf 99516071190661)) (node (lf 32439015923739) (lf 1117009263874179126) (lf 32439015923739) (lf 32439015923739)) (node (lf 125909316706469) (lf 7453151215494289850380) (lf 125909316706469) (lf 125909316706469)) (lf 3506477)) (node (node (lf 120409073901723) (lf 1117012564825276444) (lf 120409073901723) (lf 120409073901723)) (node (lf 125908377247941) (lf 126458468679782) (lf 125908377247941) (lf 125908377247941)) (node (lf 9224435015574619766954) (lf 8560262124484747264048) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3375473))) (node (node (node (lf 13221568645) (lf 810742499986800684) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 131956831289446) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062963875027648652) (lf 1130514567077117972) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2056419)) (node (node (lf 1140957193) (lf 98966247473176) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 963882482523537460) (lf 1450033) (lf 1450033)) (node (lf 16711885015) (lf 1130512369932877872) (lf 16711885015) (lf 16711885015)) (lf 3178761)) (node (node (lf 1252030384833748998) (lf 9150359765465805717532) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 4094074925) (lf 8412670162993851039802) (lf 4094074925) (lf 4094074925)) (node (lf 131407277777095) (lf 7674611223571009454092) (lf 131407277777095) (lf 131407277777095)) (lf 3350935)) (node (node (lf 85837127663780156267462668) (lf 126455380754476) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127008023044291) (lf 1080990369036763238) (lf 127008023044291) (lf 127008023044291)) (lf 7584211047) (lf 3375485))) (node (node (node (lf 1122313) (lf 119858848129076) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 954857684640120876) (lf 1417261) (lf 1417261)) (node (lf 132505178579089) (lf 1130493676758532122) (lf 132505178579089) (lf 132505178579089)) (lf 991351)) (node (node (lf 936845489248239752) (lf 8633886957998994522136) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3691421747) (lf 1026940573888315444) (lf 3691421747) (lf 3691421747)) (node (lf 6241820749) (lf 1130534361910591562) (lf 6241820749) (lf 6241820749)) (lf 3227927)) (node (node (lf 5972893719) (lf 119857236852764) (lf 5972893719) (lf 5972893719)) (node (lf 2097328) (lf 8634031101774372962380) (lf 2097328) (lf 2097328)) (node (lf 66527500755045) (lf 8781695095570539806740) (lf 66527500755045) (lf 66527500755045)) (lf 3457357)) (node (node (lf 2617548835) (lf 13690830902) (lf 2617548835) (lf 2617548835)) (node (lf 14564237449) (lf 1103458883646619656) (lf 14564237449) (lf 14564237449)) (lf 1076488969238724782) (lf 14362402827)))) (node (node (node (node (lf 548875) (lf 1026906486007955484) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 14631403596) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314784459) (lf 1130484879725854732) (lf 129207314784459) (lf 129207314784459)) (lf 141303419314385)) (node (node (lf 95118293082253) (lf 1080976068271767563) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577741) (lf 1053959972092461100) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400632852) (lf 134704670638112) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2056411)) (node (node (lf 46732801155093) (lf 1117012564556840984) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309015) (lf 954875276826345526) (lf 4228309015) (lf 4228309015)) (node (lf 15504007363) (lf 8781541966586139164680) (lf 15504007363) (lf 15504007363)) (lf 3227943)) (node (node (lf 10404224881745549475850) (lf 8412670146501176623132) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 13758931139) (lf 1117012568583372884) (lf 13758931139) (lf 13758931139)) (node (lf 1630363545429098570) (lf 7674611236765148987428) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3457383))) (node (node (node (lf 1089541) (lf 1753223) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109417990) (lf 16107880560) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12249052440094493458500) (lf 1130531059214909452) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 811059)) (node (node (lf 1215997189231296518) (lf 1053967664244621323) (lf 1215997189231296518) (lf 1215997189231296518)) (node (lf 7449468967) (lf 1026919677798301748) (lf 7449468967) (lf 7449468967)) (node (lf 1108004270019068054) (lf 1130511269750145062) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2105585)) (node (node (lf 117108525670533) (lf 131951865233436) (lf 117108525670533) (lf 117108525670533)) (node (lf 11584834533905444192282) (lf 136353804124214) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9003074085041039229092) (lf 8781316788803793485836) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244337)) (node (node (lf 981886983952629915) (lf 9150611967044938924060) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8412670172895966150788) (lf 1053967671492427876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906726093) (lf 8560226107782356140102) (lf 15906726093) (lf 15906726093)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 918828887084204043) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 136355548954736) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198023) (lf 137998775877654) (lf 13893198023) (lf 13893198023)) (lf 1859763)) (node (node (lf 2214731785) (lf 116558433779736) (lf 2214731785) (lf 2214731785)) (node (lf 11216124826914795126800) (lf 9150503893848021368884) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14564368537) (lf 1130514569895690302) (lf 14564368537) (lf 14564368537)) (lf 3293449)) (node (node (lf 118208171532435) (lf 7822230220953321111580) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228341815) (lf 119861130248250) (lf 4228341815) (lf 4228341815)) (node (lf 131407143526567) (lf 8781623033578455236620) (lf 131407143526567) (lf 131407143526567)) (lf 3211591)) (node (node (lf 10537353364) (lf 12080037940) (lf 10537353364) (lf 10537353364)) (node (lf 15637995717) (lf 1117024663613931632) (lf 15637995717) (lf 15637995717)) (lf 132507192090855) (lf 3473789))) (node (node (node (lf 1188963496369373188) (lf 1053941277911760948) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 24741897609229) (lf 1053936877918666796) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933443) (lf 1130507970409906202) (lf 5704933443) (lf 5704933443)) (lf 974903)) (node (node (lf 1812127763) (lf 117657945161752) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 1117012566435889204) (lf 12148170915) (lf 12148170915)) (node (lf 761889) (lf 1071975466422616152) (lf 761889) (lf 761889)) (lf 3162395)) (node (node (lf 5972893717) (lf 1080949679992520732) (lf 5972893717) (lf 5972893717)) (node (lf 5033746499) (lf 1053959974239944780) (lf 5033746499) (lf 5033746499)) (node (lf 1621361843598311524) (lf 1071939182068498454) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3391829)) (node (node (lf 11476967587) (lf 15301640246) (lf 11476967587) (lf 11476967587)) (node (lf 15638077577) (lf 1130485978969063432) (lf 15638077577) (lf 15638077577)) (lf 62129856716849) (lf 10200743947)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080949681536499740) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 131955086458956) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982156300482) (lf 76973665943564) (lf 981897982156300482) (lf 981897982156300482)) (lf 9445818464107210014896)) (node (node (lf 112710479093893) (lf 1080980466318344203) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693907596) (lf 1117012565899018284) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1098997070630109380) (lf 1130496975964553252) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2105595)) (node (node (lf 99516071190675) (lf 9150638986443679940632) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307581975) (lf 1053954470104891446) (lf 34638307581975) (lf 34638307581975)) (node (lf 8634112179769926238370) (lf 666609712812425228) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162411)) (node (node (lf 87421711769747) (lf 9150539909450900865052) (lf 87421711769747) (lf 87421711769747)) (node (lf 125907840311491) (lf 9150611997831264501844) (lf 125907840311491) (lf 125907840311491)) (node (lf 13355938164155175485482) (lf 8560226090190170095654) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3309929))) (node (node (node (lf 4630585349) (lf 15301640199) (lf 4630585349) (lf 4630585349)) (node (lf 126455045701766) (lf 15705260138) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912724082885) (lf 1103472078591655956) (lf 114912724082885) (lf 114912724082885)) (lf 2056437)) (node (node (lf 1302663) (lf 1117021359509012586) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 7822257255745224917044) (lf 12819243183) (lf 12819243183)) (node (lf 1777753) (lf 1130534359494672422) (lf 1777753) (lf 1777753)) (lf 3227907)) (node (node (lf 7822122132367603810436) (lf 6862963500321660567580) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1126004372998078634) (lf 136354072559670) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892455) (lf 765688905285763084) (lf 1892455) (lf 1892455)) (lf 3522869)) (node (node (lf 18143888236565) (lf 98967589650476) (lf 18143888236565) (lf 18143888236565)) (node (lf 179227241013254) (lf 1080990368768327782) (lf 179227241013254) (lf 179227241013254)) (node (lf 16175177901) (lf 8560262142076933308496) (lf 16175177901) (lf 16175177901)) (lf 3375481))) (node (node (node (lf 73735) (lf 1035922479140667399) (lf 73735) (lf 73735)) (node (lf 102816082649251) (lf 7822230229749414133804) (lf 102816082649251) (lf 102816082649251)) (node (lf 1712209) (lf 1130500273559961622) (lf 1712209) (lf 1712209)) (lf 958565)) (node (node (lf 5436088337) (lf 126454038577176) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849709) (lf 8486457135990288580660) (lf 132503030849709) (lf 132503030849709)) (node (lf 120410684874907) (lf 1130512371275055172) (lf 120410684874907) (lf 120410684874907)) (lf 3244301)) (node (node (lf 963857191810515078) (lf 8486313007608072929308) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819325103) (lf 1080983769819512890) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394310) (lf 972858889278324756) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342663)) (node (node (lf 10671579287) (lf 14362771508) (lf 10671579287) (lf 10671579287)) (node (lf 14027382921) (lf 9150639029324633423974) (lf 14027382921) (lf 14027382921)) (lf 132507192058031) (lf 3383707))) (node (node (node (lf 106507) (lf 1116991672695062580) (lf 106507) (lf 106507)) (node (lf 33538124849165) (lf 9150422824656682041388) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295916739) (lf 1130517866014703642) (lf 14295916739) (lf 14295916739)) (lf 136356019618006)) (node (node (lf 10403094675) (lf 1053925882802389016) (lf 10403094675) (lf 10403094675)) (node (lf 837768498751226002) (lf 9150611980239078457396) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5973352481) (lf 666607513789169672) (lf 5973352481) (lf 5973352481)) (lf 3326235)) (node (node (lf 5972893705) (lf 981886983817609244) (lf 5972893705) (lf 5972893705)) (node (lf 13624713411) (lf 8634103159368411021388) (lf 13624713411) (lf 13624713411)) (node (lf 15638257893) (lf 1044926379994693664) (lf 15638257893) (lf 15638257893)) (lf 3318163)) (node (node (lf 12013854883) (lf 16643981366) (lf 12013854883) (lf 12013854883)) (node (lf 1044953874094915720) (lf 1130493675550572552) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 1657386792661942320) (lf 1053925884748972056)))) (node (node (node (node (lf 1597573) (lf 12080021511) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 125358553464916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053962173398212802) (lf 1130494775330652172) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 9445818463007429755056)) (node (node (lf 918820095555379332) (lf 128657222615051) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288719403) (lf 9150620983040286703660) (lf 3288719403) (lf 3288719403)) (node (lf 1098997070629994644) (lf 1130512369127571492) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 2007277)) (node (node (lf 117110136283283) (lf 102265050841116) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120606745) (lf 1026937269984591926) (lf 8120606745) (lf 8120606745)) (node (lf 13134604255219359170628) (lf 6493920523659648335884) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3375405)) (node (node (lf 120407060603027) (lf 1026940572277702684) (lf 120407060603027) (lf 120407060603027)) (node (lf 13758931077) (lf 8855491114249139077204) (lf 13758931077) (lf 13758931077)) (node (lf 129207851638955) (lf 7674755355251759988778) (lf 129207851638955) (lf 129207851638955)) (lf 3457387))) (node (node (node (lf 4630814725) (lf 16107044875) (lf 4630814725) (lf 4630814725)) (node (lf 32438747504683) (lf 128658162139236) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062963875027697860) (lf 1130507970007253012) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2056439)) (node (node (lf 1695903) (lf 8412417942723020161048) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 8633913994989921583156) (lf 16040452267) (lf 16040452267)) (node (lf 8120901657) (lf 1130514568553513002) (lf 8120901657) (lf 8120901657)) (lf 3350935)) (node (node (lf 7822230220957885309060) (lf 981879287236100124) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9224227823600260169882) (lf 1053968763756265526) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 61029808136231) (lf 8560027917512914272268) (lf 61029808136231) (lf 61029808136231)) (lf 3473723)) (node (node (lf 18143888187405) (lf 116559775957036) (lf 18143888187405) (lf 18143888187405)) (node (lf 15503777987) (lf 1053967671760863332) (lf 15503777987) (lf 15503777987)) (lf 8855504637150434525356) (lf 3473785))) (node (node (node (lf 1122439) (lf 98959670804491) (lf 1122439) (lf 1122439)) (node (lf 1053937981860438178) (lf 8633886968994110799916) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 132505178595533) (lf 1130517865746268182) (lf 132505178595533) (lf 132505178595533)) (lf 2007269)) (node (node (lf 14026940557) (lf 981879286967664664) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833297) (lf 119861130199092) (lf 132503030833297) (lf 132503030833297)) (node (lf 1126020317460381850) (lf 1130514570432561222) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3260687)) (node (node (lf 18143619768329) (lf 837755296490635292) (lf 18143619768329) (lf 18143619768329)) (node (lf 1556656) (lf 9150639005135377612858) (lf 1556656) (lf 1556656)) (node (lf 9076870068535266164902) (lf 7453367392674450538516) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342667)) (node (node (lf 2214830105) (lf 128654940913716) (lf 2214830105) (lf 2214830105)) (node (lf 14564335813) (lf 138001460928574) (lf 14564335813) (lf 14564335813)) (lf 1080995317913796782) (lf 3539327))) (node (node (node (lf 1155085) (lf 128651921014838) (lf 1155085) (lf 1155085)) (node (lf 11068316686594672459788) (lf 8486421102795223040044) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14430134419) (lf 137999849668640) (lf 14430134419) (lf 14430134419)) (lf 13872496543863466164312)) (node (node (lf 12013723795) (lf 9150503878454858579992) (lf 12013723795) (lf 12013723795)) (node (lf 4094074901) (lf 8855491096656953032756) (lf 4094074901) (lf 4094074901)) (node (lf 7181475939) (lf 8559964864919107715080) (lf 7181475939) (lf 7181475939)) (lf 3522845)) (node (node (lf 84122707067016) (lf 9150422815860589019164) (lf 84122707067016) (lf 84122707067016)) (node (lf 14161600707) (lf 9150639015030982262860) (lf 14161600707) (lf 14161600707)) (node (lf 136905372803301) (lf 1071953475719790624) (lf 136905372803301) (lf 136905372803301)) (lf 3391845)) (node (node (lf 8338730055520019054755) (lf 14631256122) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829040083011) (lf 1103486371437723656) (lf 58829040083011) (lf 58829040083011)) (lf 132507192074449) (lf 774704900767711243))))))
set_option maxRecDepth 524288 in
private def p32313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd82725c1d71c953b163478691006200cc6128c3f01ee072c0d84ec385d60d3c1954ec198d6162c63a4ebf858e0d9a75ec44d018530d606d8e5a986702c472141bd837a30cc60781b7182930ce0df81b9186506f661a8c65037a306275dc0af087a1c6238bc7c30e2d3ae606d80749d6f1a3c3468cbf1bfa32f2753c68f0d1a106c75384210062022275ac7b50e1d3ace62a8c3b17fa3ac60ad81429d5f1c14365c7b50d9538c6348868d00f201ec6348ca903b238c2735ce6b1d5b01640a24eab80b202bc73c81489cd703a40778e6a8e731f5c39c4e6b9cd631a2754c0bf06b53a9e347868d1bfa106c613843919c13a9638c872d05991b563e286d49baf1cac16847b18d1e1a346348c750a7e37f463946338c661a546eb87b08fab1a546eb87d49d4737243be4e9180960272386c07b00b607ac74882490e1a3a863e287189cef39dc3874e9f80b63a4274ec6d90f861b4a72fc04d0141396e020809c8e17010402181d28d7f112472f46bd8eae02bc35f86e28d631c2c38986b10d7a1b1c3aa8e5a9d371b7405746b9815e1b6436e86b10d721b1c3a88e5b9cb601b274cc0af076a1b7474bc7b50ea13a5638987770ea93a4e0f282649d2307ac1154e5f8d1e1a3472f4e8f86de0ee2746c53f076938c671882bd1d17009c1324e898b160dbc2024e8782c60c4a742c0e901de39ac6354e8380d2000c0a142cf859e02ba740c08705961b54396c7c50e5939fe02180749cfb11240614e759cea02ba73dc7b50dcd39e63738e778f6a1b7273ac6df1bea050a167c6e1059e1cc635e87309cb7001c1da4e478b1628da678c07900f631aa37ac5cb14b91b163e186e48c6f016401a80cf02be0c4e03480af1c8e1b1a182c7a50de908fe34c86910d1a08fc72d86b505820c1414a81f504c90c1635a82c11cb608fc34b86910d1e192c31f8637069a0b1c182835b05ba076c63189ed13b228e4189831b0d5228ec3ea86850d8a158c665c7a70be91ad665b86911cea332c15b8cf106b608fc35a828319860a9c03d805b03b6318c05786dd0d721c3c1888e4c99e332dc73a8ccb1cb6191c6498ca70d3218dc06780d7181633b472981db18c60f8c66e853307de0c444f7851d19e139d672d8cb7047e099c34c86910d1a0b1c14a82bd04ca009c7358c7b00f239d406a8c929ceb0a8402d8e489cc7398c3854e6d8f861c2a72dc6b5047e0a2c3ae470180be01d235acc31047e39d464980c9056e01dc35a8cc30e02396c05b81db03b2318c63d81b900b239b405782a7046632da72dc23f1ca639d2380c699047e1ad414c8cc31862324c06480771cb60074011802703da39ac65b8c7b00b60a9c0dc870102b201d40b88c0a8d6b08fc73a82b70d221a341408265003a009c7358ca7047e099c3258637060a30c401d8c93019201dc63d81d10372021c48d86d506021ad46258703026a05640f14e758d321a44346829705360af4739c1ef04c9396e11f82db0ebb1a5c1b3474d8f861d3221ec7c50db508fe72d8e61198601ec6498e570162076c0ec8c6318f63914077823f0192033c06b8c31181633b402080a1084210e421e8ce719ba0db40c884010dea1e943ae423f80b201ec348868f0d1a39b4057823f04822d52736c0ef1cd939c606a870183c602bc72387009cdf1a4434781ae9cdb1b6c35a86f1032139ae0ec8e309cd31ba43d287109ccf050c0348e658dca398e3e186c69cc31a4434682249cbf10e420d4e5d8d7a1c4a72dc68f138539663ec879b8f961e6a72bc6910d2e395672883669ca71a44728c2b706b5393e38980af0d7a1b82725c6910d1e392a112c2bd04c1087610e801d044939360f582289c9703f40d94e49859602bc3958e478f861b62722c1b5036e06e46258c311c87012404e4e4199c637f46734e3f8d2202dc05c835a9c7b1a4471dc0b101660d6a71cc063058238de0f682329c6b1f743d6c5f50d831b043d64dcb8cce1aa46e5867e9c67192431b83a1092d38c6348868f036538be330839b092d1a1e33084c30d0d38b60fb81f90ca51b0e36187c09c57024422347338f961cca70dc65d0d56386a714c1f30059389e2c286149bd7198423984c5024a126239ac6951bd61cd2712c4570c29388e33984c71c431ab470fc65d0d0d1ece3d986328ee31ef43b84e1d8cba15e433886849c3715e43414e198d220ce419d82f304bd385e3de87349c2b0b8416c80c29c2702440e84e118c8e18e43504e0f857a0972706c2bb04bd382e2dc83a7087d38262d7840f087d381e32f84969c0b07c40f7833c9c070ce419e81ef1c030af412f4dff80be038403a44b386fa12ca6fec44f06fa107a6fdc663060937e638587c30e550cf6348833c9bef1d4c6fac7a50dd137ce17683049be302ec0164def8cae14946f6c6950f0237ae3de87cc83e707c40f986529bd3190432684ae8d171ab434546898ce21a226f3c65d0d15379608b820d0059378e15c85e48967113c20b44ad8966190c2564de186ee10dc22484169bbf11f423f86510c760c146eec219042200b26edc6491bb318ec3504dd78fae1f1a6eac2bf04c1374e0fa825c9ba31ee43bfc7cb0efd373e34a87250f5e1f3a6e6c5551b81372e3db8dc98fae1f526e3c1050359371632686430aba155c161823288f311dc23c802c9b8708544f04dc183ea0aec11d4dbf89c610ba33fc6550cfd) (ReplayFast.packedGroup 6 0x32ec7838cf1017e015c347868d006a07a400b824906d2162c76646e58db202ba370c05700e106ee34b86e103b60d943728c7f017e1a3405e871103751b9638280bf017a1a340dd85e70a6e3c1c02b868f0d221b9463280cf189a099401581e5083e2f7403e8c74989b33c463581eb17b91b9638280bf017a1a340dd85e70a6e178c02b80790dca31345ee8ca781a2034c64186071919313605e868d0d2207940f58e6a8dcb01e43728705017e02f434681bb0bce14dc02b80cf17ba004405786db0dba1f143da86f10e1e06541a7822e8dcb1c1405f80bd0d1a06ec2f385370dc2076c372805718b232147658079019e2f72382c0bf0d1a02f40dd85e30dc2076c38282ad05423214662860718ad1c1605f868d017a06ec2f186e103b631fc65682a30e0a32aa0ddc6e103b606ec3d8c7b1055e0ac465647b1996e0ab466a41bb989a1b840ed8f07017a015c3468691037632dc63d8c9319aa01e405786d90f861b1c3d88cc304ca07bc65381711e151ec67838c7b00f2015c05786db0f8a1c6437880b1064a07ac12382671c8a064a0ddc6e103b61a5c1b28c4d1e0e02fc02b868f0d1a06ec7698caf19e231ac76080af0b1637f420f86dd0f623a0c6394caf9e0e02f402b8ef9182a01dc0188c61815e307e36c87c30d8e01b20ddc6e103b606ec3538c848377313402b8079015e06ec36c87c30da61b840ed86a700f202f434686911976098477c82671e1e30920ddcc4d00ae01e405786dd0f6a1d4436d87c50eb61bc436c87c30da61b840ed80bf0d1e1a340dd8dfd0836107c210836918c20ddc22b86bf1d26307c7468c2703723a9a60fc079195e307c01b81b901113a3602b8e8c9d27015c7494c61817e1a3c34686e103b6015c03c80af0db61f14378875b0376107c1b48dfd0dba1ed43a88c611d2731fc7468c8898c31b840ed86a718af13d466841bb80f21a3c34686910dd61a9c5ef8ccf0b162d542028323064e1a8c0dd46eb8d1e1a3434886eb1909313637081db1e0e02f4347868d0d22033c06880c701a631946428c93190630646468ef90d7e3204375cc8b064a162c5aa46e18dca3c1c05e80570d1a1a446268c5300f21bac3708c5504ca00ac7498c63055e31845ee80d1018e3bfc62b4c61817e02dc31f86490a6e14fc29d8c5b18c20f241ec84ae9d271b947838c4d017e1a3405e8c530dd601e402b85e70bc614dc7498bdd0542315c3038c4f1dc713d462f4bdd9c9e08aa370c6e518a61bac7838c4d00f202fc05e80570d1a0a9c5ee8c630bce178c29b822b0e261ddc37080af1d2703440698c570c0e317a5eec6e518a60a9c7838c4d00f22f7402b868f0d1a1a447498c5d0b162d543518323064e313c06780af0db61f14378875b080a06ee009837106e618cc0dd81909d271bac05f80570d1e1a346fe841f18b60da429f83b50eaa1ddc389822a9d070da47714c1b858e0d92375c0bd0d1a1a440f281eb04ca3152372c0bd00ae1b9460d86eb055a0c5c7418f17018e3bb47498c190e1e3be43da8c810e863c5278bc317055a058c7334eed869a3b1a741cf0718c91bae37586e519091bae05e86e5183602fc34686eb05420a9c1578c831902324c73082dd0bc51bae7838c6506221baa735c26519011bae02b80ef1d261c4c3bb86eb0291326e0f5832504ce091a60dcc7f0dcb3c1c05e80570d1e033c0af8f170dca31a43ae8c1b196e326c6548ef9183e0744718c1b9124d326e71882ab015e1b743da86e71cd5306e05f80bd0d1a1c462f187058c0e13d465a46e58622057c0678f071e261b947418c6d18ce3bbc78c8c6a8dcb3c4c0af80cf00ae01e40778eed0e0a1b9437481b90f861e9436386df0e223c2c60d8c9a9e17015c7884c1b82be033c7858c1b1dde308478cc2a71ccd3c5e0a08f0703b93c5619283549d9702f4346869103ca07ac7654f11806a01a2787c0311e1d3a0e0af80cf1e0e02fc05e80570d1a079c7338e83055e1ddc63d87131e213c4e0af80cf0542399a788c22d0a6e179a787c1b9010d3c366618eef194d326e05e8c9b054e02ba785c15f019e02fc05e80570d1a399c03482a1054e0abc0028035193608b477c85370bce330a784c05700d53c1e0ec8ed08e0715542f341e38e06078a782c2b119853c0e29b82349d2702f434686911c9a08a47498c809ccf015c74187770e2608a400880051ccd3a0e02b86cf0dd63a0a73bce77045d3c0630882e29dff3be46094e738d220adc764443d802e02bc21e86b299371a343488c9b1ce632e277ec2b90bcd3bbe0f78eee9df707bc14b47578e8e1d5a77cc68d0d220a0c1304ef79d3a02ba77ac1ef04353bce15c86149de30e4c6ee4eef8d1a1a4414082629d5f3abc0f146d780ae031c043806b0d961b5a776c0ef028538de0318e369dd701ec1234ee98d1a1a447704ee78fb21cee3e5873a8e0b015c06781e3028639ec3824ee58dd21e943a983b69dc71ed43a883b49d2303741458e909dc307d415d82648e3b1c7400b86bb8eee1aea76fc2b504653b7634a87b90f961f220d8c01b008207540d84e7f816202dc73f4edb8c0e178a76cc5c10ac11b0e36187749c6f0ad471b47bb8f7a1eea76bc6e1015d31666378e4b18b13b561a683628edf1f2c3b74ed38d1e1a3451b4ed18d2e0d8a767c34105d20caa766c41f199d3b2e1328cba9d9307641ad4ec78d2e)) (q (ReplayFast.packedGroup 6 0xecc783c00700d93c0e347868d083d3be652385cb14953b3603182b5018530666408cd5183130b66168cd51981394e323863f0d1a394a381c2c30e051c1602b868d0e093a1602580a49ca70ae42f185e70c021572678c05719e1330e36e87b50e1e1b643e186c719863ba465b834d0f6201c402b868d0d223c3415981e71e16099411481590046009c18b815118c51bae18b8e66816f0ec465f86eb016d391618b8eaa99e314fc5ee4cd585663be2663c0711ca532e623280c292171a3c346890a994f0ddc06e844692171124072890b083d3286160835a992f13d463f4c6d847e3352627c0571d1d30a602b83b4983f1db422d4c13804a107a485c02501851d66348868d057e0994015868f08a2107a382c5e70a6e2f7205bc0570d1a1a4465f8ce51dd20afc06980b68dd71134323863f0d1a3ba415f85e30bce17fc2ae4637857e099205bc265196607bc1568ca1015e00d460f40718d1a02f405f8f0700e2034406380d3016e31b460a8c770d7e3b6c76641e387a612ba0ddc68d0bc61c0c663860719c106de65c8607198102de03880d3018e033c0dd8ee900ce1a3c3468c811832323435f8c8b016e324c2c581e3191206dc0ed8c4f02c6242c1e9818683c701c406780c71832034c64686bf191606ec7748c81016e324c2c5868f0c7e1a3432483b1036e076c25a8ba8836f01c406780c71832034c64686bf03763ba464080b70dd6324a05bc071019e02fc05e868d194e178a038c1bb1e0e02fc05e868f0d1a01c405b8c731bfa1c0c76640b780e23c1c0dd8ee919e202fc05e80b7036e2d5c0ed823f0556320462a8e8502be18dc0c886f10f8a078a31bc1bb1dd206dc05b80bd017e01c45ab823f055632040ed8c5502be1d7475b8f0719e202c402b81b51e0606e46108e910092325c04f8035084201a436387c30eb2173420141b7816e06ec0388f071dd233c402b868f0d1a02bc36d87c50de21d6c0db81db047e18dc0c8801301de316c62a8dfd1d4e317231bc68d0d1e1c146fe875d1c8a3c1c0dd8ee919e2015c05786db0f8a1d6c36c87c30d8e18dc6278c8b02c63c1475346378d1a1a3c6fe81b51e0e06ec7748cf100ae02bc36d87c50eb61b643e186c70eba06e4609815f1e0a3a9c6148e910c6e3282782c057000e01aa382c1b500e21d7478381bb1dd233c46448c5b03721c12722c1b51e0e06ec7748cf1190231540dc8c211d2218dc64b41b78db61f143ad87190de233c4347868d036e064c0c88013193e0c946668cd51bfa3a9c66741b781621a3c34681b5193e39043538ccd190a37f40db81b9199e30fc612858b0092100c210809e9c83324c66a8e45064a099c0ca8011048d327e7718cba8dc71b8c0574b5796ae0aa41558ccd0e0633525abcee9197632f43818e92831f3a4c0c74705984e3a4431b8c9e83bb1a3c3468e40816f01c43ae81bb017e02f434685e30e06181c64484f519c101c678381bb1dd233c402b8071016e31ec6358f05055602ba05bc68f0e0a1a343488b55016e01c41d88f070c8e18fc0ee823f0b9617145a98b57198b15ec2ab47058e0a02dc0388f0703763ba467880571e1e02bc1d8868f0c7e1a3432484b503ba331411f4f0f816e3c1c0dd8ee919e2015c36c86db0f861f1436386f10322000c0778c4f02e201aa0c7ccbb0556335205bc18f00e23c1c0dd8ee919e2015c0ed8cbb19aa0aac05786db0f8a1d6c05b8c519d12333a05bcf0703763ba46788057031e01c466a8cbb055602bc05f80bd016e1a3c3468e828e0b06340388705047e076c1d8868f0c7e1a3432484b518a233162e68ba898a31c140ed875d037606d47838ee919e2015c05786d90dba1f0c3da86c70dce33140dc8eed1827015c60981711d223c446284cc580ae33146274705836a063c038875d1e0e06ec7748cf100ae32ec66a8c85055606dc0dc80af187e309436d8e9118661f1464e82670d661c643824f0580e206ec05f80bd016e1a3c3468ecd1d073a0c20f4f03990206dc61d4eff82b60512776c05702be05120c7c1bb1dd201c40c78ee38d4e330a746c03500d9063e0388e8d1d9a3c1c0dd8ee919e2015c74980af0db61f1438c86f1064a3bb412382671dc6004c1b7818f191606d40db81b9188e30cc6144eed837602f405b81e504653b8e78381bb1dd233c402b80711d2602bc36e87b50ea202f405b8ee29dcb015c05786dd0f6a1d441b58ee3876a14dc11c4ecd83763ba47838ecb9da63b0463d4ea78b161012673c6a719cd3a4e1548f049d1b01c478381bb1dd233c405f80bd016e015c347868d083e3a4c66182b11d193a4e78381bb1dd233c405e80b700ae0aa4746c0af1d071b743da875106d200ac02b8f030769315e20f837707e901c603880bf0d1a02f42f385371e0e06ec77480570d1e315c74183b506d20dbc20f8c8a9d0733c43a887b50dba02bc735c2a91901315e05f81bb1dd23c1c67880bd0d1a179c29b80710eba178c30384f519820aa435c40718eba02fc34680bd0bc6181c783807118ee13d4632407198ae01c46424cc582c60512038c05703b6313c0b180ef00e239940a24c578eba02fc34680bd0bc6181c2f3853718ae076c73580ef198939ae3ae80bf0d1a02f42f186071dc5331602b815f1dca0512657c34b0c651c0e346870299570c9400981948d73015c35c47118d7a0eda382c1bb1dd2) (ReplayFast.packedGroup 6 0x4405b8369056a018c1638071031e06ec0798cd101ca030a0c7c0ed0d4e33442258ccc81db03b4676844b19c503c6660844b197903b6226845319c100461b482b500e21a441ad80b706d20ad4774807900e2015c07680f1002103ce35380c301ca33b2078c2c700ae1a342f185e7186206dc29b8cd11e1e0aa474c40ed816e0da415a8ee900f201c402b80ed0023063c05786db0f8a1d6c0088cbb19a231b44858c50802301e402b80af0db61f143ad87190de202dc1b482b500c61a3c34686911e2e0c945aa8ee5032a064c35386a519ba004c00880f301e22f946768de1048e339c1a5858d15261002076c0790d1e1a343488451089a33946688be319820dbc1548325015e2d5436d858d0d4a1f1437887190eb606545a98192816f0da415a80710d220d6c03c805701da0da415a80b716ae02bc36d87c50eb63ba4347868d0d220dcc1b8832286e703b41b4870309ea322205bc0ed06d20ad4774806300f2015c347868d016e063c05786db0f8a1d6c1b88cbb18da3a247418cce86e31a9c66940b786d20ad4076868d0bce14dc2f186011dd20ec422b807900ae019c347868d09ea1c140578c57016d03b61b482b500e21a441ad80ec864f1a3c3488b4e83bb0b7405040ed81da0da477488a3031e01e402b868f0d1a1a4405786db0f8a1d6c0ee832397be32ec6668c6d1bfa333c2c58c7f16aa100c1b88373064e0c8c21241dd86d23ba4451818f00f2015c05781dd01db0da477488a3031e228c1b482b500c601e402b80af0db21f0c36380ed0d7214dc11a81ed1d1a3272076c07900ae02bc36d87c50de21b643e186c708ae0ec422a8369056a018c347868d1e2e0c947728193032a1a9c66e81b501d2000c076837700d6312c20e815900a20e6c09b48a386d23ba403c80570d1e1a34348845108a6228c6668be1197a337c19282a916aa02bc2c686a50db61f1437887190eb6064c0ca8cab16a71004275801101e603c46578246914701e402b88a3015e0da477484f50e09228e22886dd0f6a1d4402b8f15199e0dbc1d947059cd6321205bc6dd0f6a1d4436d87c50de2313c61480b7199d0da603886911ca20da2351ce77015d0ed61538e4c86d30da41da8cd101ca2f7c03c807100ae1a3c34686910e0a30c43d88c6d015e1b6c3e286f10eb6228c66680651bfa333c06182b31976162c7538b550806004c1b88373064e0c8c3518191152713ac31948a398da32b434786470c7e1a3434883b10a7e15844518bc516a6030c2e282b3178e32ec16b8245152530c634682b91db51c161b483b519a232b403c80570892112c2268ccf199a1ec4636836f0a7e3a621dac07900ae0da41da87050f6230c40574c9b81ca309a618c7b106d21a9c36d87c50e321bc403c8ced198603941928e4103251c16038868d1ca60ae42f180650c0e326c65a8cc1055a07ac38243b586d20ed43d88c3099d71a9c6764c3198621a9c03c8057015e1b6c3e2875b0e321bc4347868d0d222f946768cc30892339c19281eb19562d540c98195048e10042c686a509d603cc0788cae876b03041b4807900ae1144226845319ca32d4670836f055a02bc36e87b50ea20ed434685370a7a177c3008cea984f0acc061436980f2015c347868d06d2309c7838cad199a01946fe8ccf1e321ec463680af0db21b6c3e187c50d8e1d6c3888c7e9e3301c434682b90bc6179c64d853719760a9c66b4f07984e3c1c3d8807900ae02bc36d87c50de21b643e186c700f2015c78b8325032a000c0364f178d4e330a783c0710d1e1a343488e530572178c2f380650a6e326c7838ca9064a0f145a74f0780f20ab466bc057015e1b643e186c700da00145ee4c9b8d1a1a4413082df85be030a613c36900f2015c347868d0182309c5ef8ccd1bfa114c66787b118da02bc36c86db0f861f1436986f10eb631fc003801306e20dcc0ca8191068a326c65d83270b16100c212c6a3084a18ca64dc68d0d2233541308c2504ce109c0454c7f9d4e100465d842719aa3092613c36900f2015c61387b103ba02ba618c6a7196d077663f86a70db61f143ad86f1016a01e40ee8cc308020c942108423084e064c66e8c31036a325e026809e98ff1b643e186c70e21309e06080790d1a1a44228845319be32c415680af0db21b6c3e187c50da61bc438c875b18fe10040038cab197a33541308c2704ce022a63fc2ad016a01e42108423084e335c6138cd5009a32f464d80a08e23015c783436987621c4472987b100f2015c05783b11ca61b743da87510db61f1437886d90f861db4363868f0d1a334c63f841b083e10841b4845b0b8e30a263fcc7f185214fc64b4cd389ea324a63fc07900ae001c009836f00d606440ef8c8a8e2301e402b8c7f195a334c63687b10a7e1c42669c0c100f2015c3468451199e0dbc78b8c4f0a6e14f42ef860119a53c5e3a787510f8a1ed43ad86dd080202bc21382a7184a335465d4c7f80f2015c78b87b1015e1b743da87510db61f1437886d90f861b1c03c805707660edc003801300d606540c883251986077c29f8c7e9e2f01e402b8f17015e0ab464b4f1788a23c5602b86db0dba1f143da86f10ea20ecc05bc07900260dbc0ca8325016d05160578e7902893c4605786d90dba1f0c3da86c70ea201ac00383b29e1f0da41b78f0319c93c3605786d90dba1f0c3da86c70ea2))) (q (q (ReplayFast.packedGroup 6 0x19c73082dd0bc601f40ed8eef19aa099c01d80af01e608fa01dc01100762fba033c0671da502be323863f0ab20f742b0407180222fbc1888bfa80cf3b4415b869106b6076c03880af008238fc347863f0c923ae40c881cf02fa12bc0dd823f00ce162c6548311165106ee0208ed1056e1a441ad80bf1c7a1a6434683231ca6178c1e882dd0495064615b869106b6076c03880bf1c7a1a3c3468e5b05ba178c11f80670b1632a418889ec815f3b4415b869106b6076c05780bf0d1a06446348c6518d63b2c60a82a70bce03240dd41919da2074415b869106b6076c03880bf0d1e1a340c8858b0d6a178c16e81bd12ee091449f41bd8c7e19240de8e7f064e05f4257419183223202193c68f064e0914546407180222fbc5fd831100e10dce3a3875e81e7171407941b9808a37fa035c04300d506463478e311841021e231843e807700445f88bf517ee2fa4077803b0372032404381910da60d463e186ee80e300445fd8bfd054e162c0388c0a84eb005c35d87128363010c34786910361092e21f80a0815f016402d8c5280e301f402d80110d1a1a4415c832300e202bc36e87b50e1e092c11881e503d609945fe424b8572004434685370bbe179c3008453181214f4600424783da087a11dc3c50961077675d824a837714dc62641b78cde18ca0c9c2bf0bcd03c613a80cb1c9103b636f80ae816f0394045c44b018501d677b808a80e300445fa80d7180901ae0bc807480231d74663801080cf08ec63140119d8e0044769807100ae1a3c346869100d6019c6378c5918da06cc762802901ee30fc0ad80b700f60aac2c58ccf083e11243528312816f019c0db82b31975019e03580710d1e1a643468067016e3ba415a819301da03c422b841b083e329c76640b780d61ec40338071016e064c1598ee300f61a9c347869100e206cc0748e4b18c632dc18b8eab019e324a0c9c68f0d221af2078c0111d95019e0c98067018202ec0358ee9048e03b60088ed300e231dc63d890b1d81019e0088193018201ac76980710d1e1a3434887b1037603b40ee8e4b0366009c07480f704ca03c42c580671bfa242c670406780ce1a942258cde83bb31dc2258c72837701ac0c980c100e206ec4858cea837701ac3d880c11da601c4347868d0d2206ec72581b3004e03a407b826500ce033c7718c930b16322a0ddc0c100223b4c346869118f631a463a8ec100fa33541328c1503ca031c6784193817601ac038868f0d22064c0dd8ee91d2610941a841bb832601ac3d880d3018201c402b868f0d1a1a441a88e4b0366009c07480f704ca019c1fe8dfd1d6e32c462d8c4500f60c5c0ad8e7480cf3b4c02b806700f602bc36e87b50dce06ec2c58cb318ba077462341bb80ae318c62581dd196d019e060805700ce06ec6548c5500fa0c5c0578e791d650d4606980c100223b4c02b868f0d1a1a446398c7b1bfa3b0463a8eef19aa098403e8c67182a099c0578035084e3a74045419380d602dc0c980bb048f1a3c3488071084908ee2c58c5483bb0c5c75841939c9618fc1d886470ac21a44060868d0d1e01c40d9802704ca3a4c01480d308ae3b4c02b864908aa12d420e8421193e01ec05786d90f861db422d84f50326170c64941938d1e2e9a05bc0110d4e31ea035c01100e21a3c34882b906461a9405b8c6f1cde06cc01080f706e2004462c8c6f0d1e1a4403881b301ee30fc0ad8ec500ae11442298ccf199a0dbc03540b7816e077434682b90326178a0eec68d057202dc2f180711ca6019470a419380c601c470a40b786461a9400880710d1e18fc348864908a2114c0ee80b718ee339472581b300fa317c25a80e9169e0d440c941dd8022114c05d83230d4a0ae403880570d1e1a441238c7300f60aa472581b3015e316c07480f70dba31143da815b0dce050c2c68317196102de008845308a20c8c35282b900e21a3c31f86910c9202dc0dd8c7500f60aa472581b318ba12d40748b4f03270d3c75540b786e63ba405d83230d4a0ae403880570d1e1a440c98e4b0366009c07480f7047614dc62780b70ea60aa43d28c5518761ba477f419386e63ba400880b506461a9415c868d18d60aa40c980b70842108c213853718e230542ef804d03b90dce008845106461a9415c80710d1e1a4435f8cb3037631d4156807b06e51afe15c80710d1e1a3434886bf0366009c13286f105520ab465446f186de01f419186a500ae1b6e05786dd0f6a1d441d946bf80220c8c35282b90d1a31a415680b70a6e14f42ef860118f11af673781b3004203dc1b8c37101851a9606780d31919163600880710d1e1a4463984258366009c76f43739c9606cc62e80e91c890dc606e81d480d701ac1d983698e9a1b1a191c44d186106de00880710d1e1a343488c6f036e32ea123c01100e21a3c346869118e606dc65e41bb802201c4347868d0d2231d465f81b79d1606ca0c9c07d00ae1a3405b80af0a6e1b642ef87c30bd2307a05bc05700fa1af462740118eba331c0dd8011018e034c0c981b70d1e1a3405b8c2518da1afc7238cce816f1a4434780b70377004406880cf1906004406380cf183106de6758cd08327064c2268c311d8d064e00880d3018e034434786911992334405b8c2c831f17bc168401180221d72079c68f0d1a2f2c2e58bc6816f0c944ff401186d20ad4038869106b6) (ReplayFast.packedGroup 6 0x8fc7754e61853e07a413482489cb714e41dc4e5383ae03f40ab4e4d8666383a725c5911c8f0d3411e83369c8b03740504e4193c2278c2b589da9c7f134c3454e3d8d5a3b52718c4fd0a41387e2a187050ef9386e3bf85209c0f048c1834e03841a37ea6fbc12b060d37ce35586849bcb11ec26d413f81ee06aa09cc13f003604e26f0c5c50d513736326852c9b8311d47174dbf86c21a141a686650d5133c623a849699db1ab43504ceb8b561a82673c51f19cb1d2c3ce4ce38d561a82670c5b30c3d337e36e86c10bf1337606f80a099ab193c2994cd38e861ba2668c6731c3d333e3898432999b11d424c4cc987361272663c1a105da0cf2661c76f0efe147c316848c998311d424e4cbf8b0214b265ec2ed061132ee04d81d4996f0bb41834cb58dbe1c1c2c94cb388e6126a658c3a1093d32be36e87250b2932b623984988e3f1c1c38f4cab874e14ca654c2150d75329e33186a0993f095419e4c9d8b8a164a649c5070b41323620784d8991713242574c898342136a642c3a11c0d320e285802c99031dc42474c7f8d5e1a8263cc12f093931de2858509005931c638386de98df12e4247810703a90b7e23a84d885af0b5c16f4c6d82620c22633c113038d319616e83668df31ce437c4c6384aa168a62fc6df05d21ce41964c5d9dba19fa62dc255066d316612a8c5785da0cda62ac2e90659314e0f7825e98a301f403b8c3e989b01f403d8c3a989704c41854c478cfe31163dd879c987f11642184c3b89fe1652197c2eb069e0cba618c2bd06663b22616c05b0eaa3a5c72e8e9b001a08aa612c07d0dc9308600d821a8dab1b543a74c1f86de30661dc836986d201b260ac0591d1e37dc0a44c0b85460d52604c03701a201b2603c50d0b4103ce76b80f306a9301601b83b918070da47844c018082027a5fec2b90c0e11342f04bfb88f613625fbc1d701fa06aa5fac5bd08892fc6187814297df194c0f9802d0a12088a5f4c21d043e0bbc1834be58cfa15c23e2c5ad0f892f8e0d581af020a13623c6c26903d21e32193c515064d2f8601480f901f606442a6c54d0aa2194a0eec07b05520c940ee4bdf9cc608aa5eec2e316af1abc1b14b558e6a0c0a5a9c06103b6030a5a7c5af0b4d2a4e283852c92170fc40c14613861a0ed2306c6130c1a1a82451c35901851f5e1ae86a08fa704dc09f80f91bf51f4626084731c5d1f3e1b583b28f9b174406147cb81ea055a3e4c4e70d291f1e00a83b88f8b141c2d346d986221b623e1c2e90651182630786090d410a4614886a08f7b1ce436f47b583e6087a3d9c2c50bc91ec634e83668f5f381410d47a586d60ee23cfc5b105291e660ed879781ea05423cac45301851e3e231861e8f1b0a7c75282488f1316bc35047839bda148a034c6c50db100ce01980688ef316c414b437b85961de4397437986f60de432947099e12399436c420984121c2438d47818e5a1ba23bdce9507711de6365806c8eef01dc74040f180ee03c203ac07700e91dd602d8bdc8d47016c35146b180ba1ac23b4c1271bc91d9e15182d08daf01dc36b47638d5e38723afc6911c0502de03280b68e1b0a9c386406d80ae01b2037c05700dd148e32b85228453016c114424980f609220cac07903290ece02e83b2877301741dc43b780ba0eda116c05b045908c602d82308457016c115422f80b608ba0a4c0590291051e02c8146880301f4200440380fa100a044c07701111d7622c8dbe8607196c18144938cb2124a248c6590921123e32c848e880b01f4202448d8cb21232292c6570a49147e32b851e8a43195c290424b8cba092a035c06100d51d6e3de87b28ea31ef43c6474b8f7a1e02373c7cb0dcd1d263e587628e431f2c39046fb8f961bea00bc7b5002d1d1e3da87948e131ed438446e58f861b923a0c7490e811cde3a487368e531d2439446ff8e921bfa3a2c77b0ef11d0e3bd87748e5b1dec3b446fd8ef61bf2392c7af0f3d1c663d7878e8e271ebc3b3470f8f5e1e0a383c7d70f311c163eb87888e071ddc3cb46b38f8a1aca378c7c50e951bbe3e287068d2b1f4c34a46e98fa21a52373c7c90d291b7e3e386948dbb1f3c34a46b78f9a1a5200bc6b7002d1ace359801680d3033c02b8068876b016c1da46d981de050e02c81428da7018c76f46878ce61a1a344c65d0d111a2e32e868a8a5f197c29743098cc60c2235fc0631b9908ce03182328b471a342d1423780c608da11ac063046908e6031823886731a4419c46838cba1a0a24cc6610931136e34784da8b4f1a342d344dd8d1e137226cc68f09b10546030815082ab01840aa415780c2055a0a9c06102a514b632f852c8a6b197c29a45318cbe14c2299c65f0a65127e330849e8937198424d44978cc2125a24ec6610939169634685a48b531a342d445a18d1a1682183c663060d0c2e331830a8d0b1974342433f8d220cfa19dc69106750cde348833689bf1a3c26f403b87fa00ea35ec6711c351aee3318df28d6b018c6e040118022301a352c011180519260088bfc8b1b00445fa445580222fba212c01118110f262dc86a080d33abc03443278a2600b2191c7af0e49092e26386730d0508fe3968718837b16f421f41bb8082017c75c419180ca0f220bece7b0e8503ce3bb8744815f0c4473340678e1e1ed43a1403b9da239cc7698ed1056e1a441ad80bf0d1a)) (q (ReplayFast.packedGroup 6 0x216c050801d003e012c20c80c10892097c44f883e91670684457c4db0ca20cf244fc07b0b663fd46c784f51ae5216e3938fdd0842196c03e80770b7616dc4588c4d0f421cb421983870716225c7fc809f18e20d043fcc8891fd222aa393cfdd00fa01dc03d88b310b616cc1a388af040a09f4393872d08660e1c1c588950ff2125c239889e98ab01e403d8c549ff3007c0248cc108393fde05980b504be00ac20c47f9899e13343fc4fe18b6601dc03d8839103a3f847fac839040a20727f9c501195d3fc629f8561107531c62dd85b7116231c4626485b916616dc42d4fef8d2a1bfc0e24feb86660d922ccc8231fd63f7462887131fde3fc47fa8ff303423a2426d84dd0ca20cf42cc889e9feb16c44538e89113d3fce32d8853068e1b727f8cff31fe216c44434ff38cb60d0436e4ff19fe20d041a3884c9fe3196c36e4fef9fd6196c36e8349068e20542d887fe9fdb0d241a387fe91733fb442a85ad10b51fe645c831f0ff13fb62dd85b1115d3fae7ee807d00f632743d0872d18a13fa60d08fbe9fcf196c6384fe58dba1c4c2184fdd8cb601f403d8fdd0b5a16ec2d985b9111a223c42783471fc731c464e4fdd9fba196c44585bd0b6a16bc42a88b1115e0d1c6388fd69fbf3f7c03b807b111e213c2d58205068e22347f0c27d0e3e31327efc5b70b7a223a7eecfdd103a16f44164fdd8cb601dc03d8205068e3f6e6e7827c9fb3130424b4fd780fa01ec64e4fd5899212b27e9c2b504713f46013801b04413c467888001001e300a7e7c1ed046d3f3628385ad0a5d05a61b580371f9a1b1c3a683b8806705a401947cb85da0ce20aac1550f960622358c0df0145178622882bf0b3a1782002c0050d613f360b1806e9edf07ac7b74fcb809e04f26a9c38b1d0533f61a4834b14c105766a98cfd02ba33e27e4c5050aad1b5e19e82810ebd00c601886d69f8f079c15682289803036c6004fc5808603d40bc81369f8724e44a0838b12753f060f7821e9f7f11d426d4fbd8a2200b27ddc4e11f7312e462e4fb78d5e186a200c36d084610027dac33d06b538360fa8e0c8d470ab418686a29f6705c40678f089f6316bc289840d0b41177e48c8929040a246a2eec5dd0182177a7d7c2550529387e27e8e310b8e387a7d6c04d01393df629f8f7c9f5718ec31a84b49eff079c7bf4e739ce613e27d4c52d1f4f193424e4fa583ce08a27d1c5c70a813e8603280610c9a190425a46c38d8612327cfc1eb0ee93a7e1538e9e8d4b00ec3524f9d8a0a14ba7cdc64d0c8212c27ccc4fd0a3d3e5e15686ea8abf1abc7b3455b8abe19042ad4f95881e16827c9c5bd0136111a7c8c2050a4930662da85ab0831001600a8005183133d62d9852c8dab018402f8cf481131b540444cfb8ce61a12602c36b180933de339806500c211cc2584cf59aa633dc0b5816119e933de0308d5300be33ec0ae8cf69aa705c40b681631aa53e3e1188e6902913e360d081ce9f1716ec10a8cd599aa37ea410c8270fda0c644104f898b7614d27c3c06500c63e16282855c9f071c047c0c01d04653c1636687531e0a0eca2cfc59d0b3e155a7bfc2a10ee902be0b180ae8d631ac41154f7d855e08aa7bdc49702753de605a80b30bcd3dde21d8f7586ee105a7b9ce2d04653dc607781489edf0a9c118461d80a20ebc24a83f88c33186434e861c9edb08f41fe85a892071b74392858e917f3db448188bf021e263a481c10b0226240a7b6c8e512aa043456a4f6b9ed6200408788089ed7043408588629ed3018c0614f678d221a827b2c6690cfd3d8e2668e2e9ec313fc28f4f5f8d3a0d92243c62d090e148a7abc34b1ead3d760e881cf009202827adc40f08893cf62828f3c9eb31cb43c24f57810a3d5636e87130869339e2e284ff19ce163a7a9c2f1023e0c227a8c4ff0efa1c1c2c7478189c61e043ae4f4f8b8614042c74f4d8b7a026c14b4f4b87260e940164f49809a02927a3c361058e17d27a2c5cb0a853d0e3a587aa9e8319c4342c6ad0d093cfe018807497bf2f7c0364f3d8aee14b279dc4e10cb23cc279cc6710d093cde35683629e6b0b8c1b34f33898e3342798c2eb1e5f0d3c76d4f2d86b60d8a795cdc90d513ca63a1848c9e4f16cc3504df79bee3c960958651099e1262791c5c10d513c863738f1f8f723c76333867e9e37193c6fd41d3820e074a78cc67504753c5e0428f158d2a1bfc0e34f0f89fe1482783c6dd0d8217ca77fc245065a164477bc7250e7d1eb63d686dc9ddf1b74387851e9dcb1c942c84ee38a023b7e1228edd98e216423eac7d50d513b6e1a18eb89dab11ec26f4ed38d86123a765c2c70bed3b1e64086b69d8b334c2464e218c0e0d9a62ec65518b9132e33984cb1c413b0615a8eb09d77172c37387d91d1d3ae612286df0e720ca275bc69b0d2e3ace0fd81fd0ca53ac60f682349d5f03942354ea78a7e0eda752cde5083d3a761568e9a9d33084c093830a9d27076419981aa9d1f19b43544e8d85660a04745c1ef04b939de0308e769d1311ec6444e8389fe148a740c4270846348a73fc5f51cf31b043df4c0398060eca0b2cd2b02ca344a73bc06509590da61b483b68f1b162c3c64e75809e04ea739c7450dd139be15e80c29cd716bc2d14e6781d603bc68a414580b20512732c0530059398e0f4826f1dd50b2e16d85bd01260a5a11fc29f0596) (q (ReplayFast.packedGroup 6 0x1c9455d48b78cb22afc65086950e8221fe19682eb15651fc60bf87f090ef15a464e8873988a3d92437c28106bd203e67285208feb01d420384651b1e00640ae806100be203a03ac3fd088e1fd403a839d031608f4436cd790cb625cc5a48d3b18be2d1a03ac7f5080e111c205839d00e920863dc867e8d8718b42ca407589ae1a3c03a466598be25e228bc2bf0c3101d61c383fd0d5e1ab403a86650a2e1b0c1a0834912fa25ec4bf89790ad6339a361c6ad0cb206ac0ae8bf7070e062c11e86c31012208469d88bf10d7334c24948219022205e18d8813863e2322408cc5f16bd20260c183e702fd1b0e32c84b7097212ec0c189131a76245a28bc6ad0d5e19641c3823d18f612e47208d750cfe18b436140758356057434d83fd1d6e145c1328075056600b47e8829a8feb111c205823d035209444048447073a1fd2407c17f10411fde45b831b10fd1fd612881a9088e101c20583fd073e05740168387047a1abc356807510d61fd41a48817101e204c408856519cd1fd6030805f0cb21b540bf87f71a761fd2435c86b10de21b443988770ace339a591cad515b2224632b8d3a90130ff41ce839f005a1fee43188931012224432d83491a7501d6032806300c2017c1c386af1a66156c2b183e5030601d43fd87f719ce1fd2018c03116452fae18d896897cf0b741b04b23880e21946c6836290f30fac43c45179d66099428b80b90ca6040c01641e383c612d243cc3d30ab506ae00e801b04ca02f40d54865816602c413280270355201618d8b2282bb03dc09e415b863625b2075c65b1ab2317c4bd40758976057202ac9970636258a018c28309ae101c205868f04ce06a419982510d4200c46c7802d007b11941cf8446806318d432e842100320184032813d096a00c421b886510f2018c02f80550cba03ac01e811310360c6c402403d987a310461c8beb007a0ab4063807481d7018c0308c23181a304460e8113062e2012018c06300c2017c02a865d08422194075815b1ed600c4089887991320c6c43c403180c6018402f8031100a2ffc5fc831717d9056e6248c3d18722fac06682ad1e7d03ae6118be7181a30ac6088c1d02b6034c07582ad02890a0e20380930505363e12781a701852aa64a78ab715b22b5c55483450cda172c1a78ec31dce1aa24b9c341069225ca5a5c65b0dbe317c3838c9d1695363615e8e9303b200840614b498cb6351c5a44d7995aa253c55b8ad90cae13fc1a28cae9aeb196463d84b90cce19fc3dc879b0dce16546504d738b962bea6accc5f0dbe25f43838c9c9a8f0d0462f4d3b89fe32ba69cc56b193a12e469bcc451e3934d632c834902263c52699c2bf0bc5343630f861b057e15ec2f342838506343401081a51cde0d7a698cc9d12b52aee2ca862f09fe0cb455d4d0d85063a4c1af4d0795760d144aa4cf789722b9263dcc9318f5328655f834512b1324e4ae8345158531ee5818fe316011dde2758f568197032c3bb4c758aca387a639c66d1f4531c60698f0498d70d0c77f418f81b2063a634c05b1d390da6069836897c3114c5f04c658b623eba62ac2b51f0531360728f008f1f16d43c7476781aa1d9a445c6af18c9216e0ed8ca0907f1594718475980f21a34347807d18ea37f4639807b18d63ba4634875918f6191c31f8ff08ff30d0462a47618b5a324a393c4c319ed182615d8dd28bf7208c01984e30b6616d42f48fdf111516662db85ab0b6a029c2cc80b501460284459801f083916662db85ab0b6a029c20d84191166007c05240a79fee227c0504033806616ac2cc85ad1162208c2d8885d040a01dc03d885d068e09f4394865b0d2900ce2cc883f0066029c03b807d0b6e16cc41185fb043a34ea2fdc5b30b6e3fd2053c599014e20fa111c41b083211d41bb849c814f208c2cc80a700663f7421085fb0c12088c224807700f6351c27a8d36844700cc03d807710463f742108599014e17ec30485b3083200ac00f82228c1301e403b8e0d0c120304228844f04be098401581fd083a068426d8d311a6a34cc3218ff08c13106c20c802b0702322413145fb904616640538fed0bf600cc03b807b1046166405385b3043a1822111c2230c133fd469c45fb9046166405387271fba108434f869900fa01dc03d8e0d0ff2115c2fd8609089210c420c876106fa216a44fc01d003e225e12f80c108311fe64118599014e38343938fdd0842225c06082bf08320df43fc48979c1a3f74210825f00561064228844f0ff3225c03e807b0c16156c3fc489780fa01ec30c857b0ff320ec7f387f890b7156c383883b0ff314042ca428f8a7e0012053c7271fba196c03e80770b7616dc4588c4d0f421cb4219838b112e31c41a483410ff22062019c8230b32216c41f803301be02cc39380a71fba108403e807b113e0a3c059872704c20a247f0834710a5227e03e807b014a007412f828f9b3e13d46bc40338e4e029c41f8fdd0b6610840508049009601040518ff5036a01f46838d59006635d2144c1a109b9029e7ee869f0d3a1a640538001015601f403b807b04ce16ec2db8291051e0a244588d8d1b3a31343d082cd0e5a1cbc21984310d9614740368da31a1a13c41f88da090b7208c2cc87271fba108442d80b501be1064015801f1ae63fdc41f88230b66088c44f4d738cb616dc0478819069231c242dcfdd0842) (ReplayFast.packedGroup 6 0x1e9a5c6c5c519ce17cc1c384571f25219e1278ab910ce057255cc09b08a2107c01283771f26119c061819903a1266634889798cbe31fa05dc0bb083d057604d82dd0356117c21b846712f20664061403f806200fc0ae895306920d044bb495395720d144a9497b92f632820aec031007e26644d1815d171930ae33a84aa82bb08f41fe815d14712fe669d8fe317812e6633984aa971b00c451b4b3386362cca4d1c9a308c606aa4d1c451057e09d24ccc03115a600c401f8733133208f41fe8659185526662c0899904ca030420f838306ee14b24ccc1fd03de14ba399c23d07fa35e432c8aeb1a762b9a13ac2650056107a01fc0311bfa08f41fe824f15a22f545fc8b5b007e09d45cc8ad284eb09d439989a513460d2464e879d0f7612e462f8f1d133226842b186751f91268e1a489a2934b1ccc57588a5988232743ce87bb15d212e462f473395de0d244d34275934a2bb201fcad1006208f41fe8c450cb600fc5c68fe3144500fe622865b15a200c45ea8bf9047a0ff46248a391fc6310433388a513462f1408984b90b8e15a460e8c5f0f721efc399876f0e32123c249862d0c6211bc238854306060ab418681e71f4a00fc13a4c5f8ad23d92624c65b047a0ff45e78fe31799311e326864109551fc6392834d0fe131161fe823d15a22f54018832d185730ac5754c41873a3cf2615cfe315d9308e2b18f1c983b171c2b48dca9823075c07e81ac97ff18c42474bf997aa2b44018823d07fa21da5f3c56b0be92d6e22885e2969303641518e48933f12dc255487797ce196c5a4899f173221da4cfcb5b0c4a269c25c899e95671dc417f848e933f2acc4cf46258cb60d240898625195e1adc25c862d19012d6e5fc8b5b13592fe632d83491a762f025a4cb4917db20145d04b499796268c32d8349179a12e45a48bbe97cf2bac5698aed15de12e45598ae697ab1ab45d845758aea141457f4bb18d2219743504b9b8cb62e347f18b99869226325afc79b16bb1ea42f94b5b8cb634ec4d2c34913492bee57d8b9e96a319cc26384aa95ff19c42ab4afb8b8e2e6257cc9b302262e7a55dcabb07e52bd62e285cb17352b8e2e28d7295a300c44504ac188fe194a075c4ff01d6147a55fc5cb1b952aee1fa84d30e012aa632e8ce29143093c35782dd08be107c01283771fd622844bc497d8d5e2f9a4bcc69118fe111c31e846711460ce2450c2dd08be1a4404980c318fe0d6431e833888bf117c2288fb6806302e4018424d8972124a0aac155030d02e64ad8407081602e404d8cbb049a074243fc0b9057a25e40ec81d08173008c05c8264849b067c0cd8979049a0acc450887e92f3099406181ef12eb0b6c14d49738cba33b24adc09b116f06840e848a1809e0a6a437c6af06c103ae6728594807b1a3c0d084db0c7631fa018c03109b6379431d864d0906006401e88b715a2196c4b9823d07fa256c43b8b84807b00c400c84db0906193431d8de508160ff44508975116e00f411e80eb10dd25d645b86590d1e08f41fe86a10d5a256c63d8cf71576199669d8665196922de357889c914300c400c84db090619346f28ae3114225ec35786ad116e256e205803d8c1e00f443f48b78cb22ee45dd8baf09722d22450c63b113b1a3c350487f84ca02e4016403d83de01d200cc4db09061944326863b1bca1a3c19c86a1007a0062405c5c51b95189669d8fe317a900f6128824f047a18941a4880b080e102c016809906b200f243bcd3b1fc62e52312c6af0cb6101c20583fd0c4a21bc307802d1fc62282437c65b1a763f8c5d84625913a1894016403d807a030a361c053088d189604c835906ba189406140198d1e136c31d86a10ca20ce4128824f0906379400c46658b8a2bd200cc40b080e0d641ae81570d860064332486d993a1714432c7250fe31f7435446c3827a00b402f86d50fe1199606180990c4b0a6c022846501cd183e1d582170a65165e2318581073a0fd2196c6550cb22b72141c5050aee14ba0f1c5c71d1d06ae16e8fb682bb196c7f140c7888e014c14d4075873a14ca018c28309ae062c11e83fd006201d421b87f517ee1994063815d12e6118c0f18b4b170905764a78ad9156e0d140ae8adb1e7a2b5c2808f4f195e1e8c312874106590576307852d0a0a2aa2063c6650fea06ac0ae840710ca36345fb8075086e135c0c5840b07fa165c2318f3d0d5a078c0c880c701d70d041a48974818f08f43618ee101d6044c06346c38cb212e44ce8b510692317a063c0c710de14d2063c3ef07d633e46958d5b1aba35546ab8d6300ae031c156815f1e21078e0f186410a5a0f541f584ac8b2f19943fa8075086e062c11e83fd08c63cf436186ad0b2e256c64984b910da0d144ab8d311023199c408486d90ee2af2408c569188d165e32c8fe315822bec2e585010b2e1e8c3a08ec315691b0e0c58abf19422bfc57c86ad160212e433485690cfe1ee439d887e8ccb1fd403a83fd031608f4231886d031608f445b88110cca0d041a486ad12f225f469c897e8ccb19640c5823d1a76199408986ad18be1adc36e8b5b0ee21c9425c86c3091d2046408897b86820d244bd48118cb2062c35688110972245c62f8b5d169315ac790491786362cea45bc659116e1ab448b8c9309722aee4ad8d07156713fc2b58d370b29256e4ad83451581245e34a86dd0e82))))) (q (q (q (ReplayFast.packedGroup 6 0x32d45c885c1112903ae52b834b1645032644588971942383411e845f07fa196435780c901e603ac62189b512b225144c389ab068e08141c586e90dba37bc3a1870f0ac6229425b868a98871abc0798c4319ca19646578c3b11221e741a3874b1272341e2ef8d52995f25041a38caf196a3fcc27d85c10fca26a2672c98b135e33944a34cf98e96354a621c659129a24cc4aa838b18761e743d0874b0e5a354c21982771a0d03ae35780f30192196444588971942383411e845f07fa03ac4ac8945130e26ac1a3820507161a543748def0e521cb42b18279085e0b1c22b861e81e706847b3863b09b503ae11e83fd01e603aa61ec3470fcf0c6c49a40f38cb23d9c31d86350c72136c0d080f3112230ec1a3879d1f861d2c7b085630ace15744a140f392820d1c7f98cb51db226a2075c23d1ece18ec31a863909b606844aa80eb0ac6159c2ae89568193222c44b8ca1113e029c11e8691036a04f406480f30fce0d2432c869112e633e261cca81162e08145aac2e716a91f9e11e83fd0fcd2b8617383028fcf044c1a486af0cb234ec34889731ece2a745bc8085181903ce1fe8d0d0cb2117c1fe80f312e633f2079ccb5195e34ec2e084fb0fce1f9457b40c98d5e383411e845f07fa2b840898659014e383422f834906423d9c31d8c431872303426d869500ba01dc0c583330dfe070c61e831b01920ab40794ae195c2343652f834b19d92b864db834b0cb232d46578d3b0b8213ec3f38c8115c1341e65a8caf1a76170427d89550fce06842b0864309b5339627f838b18760814672852299f32a8c5bf8bd319ef08140428fda99db19646764897804e00a444b4ced94be2bcc566838b19cf0214671c6e90e5a10ca650c89f194200ac669c38306ee086c2994ca1883237c40fe81ef177931fe52f8acd010a3fba5dec5810a5d2e6e27084e509c626025a5c04b013d2b4e5b384eb132525ee4bd8302934b159c7b249a3840214d24bdc6310921254e0c58d3492071ba43a1824c9163115c2b18614914f1d0c24948a19aa63d6421948958af6156a443ccc31e3d21fe5648acb10ef172c01848718a0a15cc297461b8892114430d48679e9614b2406c4830352136a3fac4b70fea266a401c31b12c11fee22484188feb11ec61547e98b963a3c1a683608fcf2bcc7f98af08fcb15e457f47e18d561d662c28de68df31be42b18f2081d725344aa838b01d51cce32c8d3b15c11be665a8caf1a76170427d850115e2199633a855686630cc4329445f86fa113c20c436587e6011c1fc429188a2179a05cc01901721a4435782dd052a0a5c22f8291083e18f4014833d02bb0cdc0ec81ac8173006405c840b080e22bc0d481a702ba017c032859682bb0b5c0ae820f052902e600c80b884eb13fc0d7cded0a41057616b802d01320a5a05cc4070d2231fc16e82cb0c7618f414a829709b60cdc04c81a706ae030c0118220806313fc4814019806200645de80b90062219c00c40b9803221fc018815d003100c605c8019806200641b28275035e1d64332801906ca00c437c823d07fa1f843f389530e651f861b2801913450d961b2868f0ccb00c400c83fd0df201e411e897912e61fa43f287e10cca2d2a3f4c80310ea218419683451fc51f8632d80791a8e201a332c07900ee34d21b2c68f0062006437c823d07fa199423183648df301e403b897b10e2205444a888718ce1be43fc43658d1e0064018823d07fa0d943f086658fce25cc33247e78cb61f9469d8fe311611f961a48341100d19964018665068a21823f0c07900ee21c440a8d3511290d9620386af05ba3432063c381020a37c420f40198032031c1b28691006208f41fe897300f201dc3f088a7173634d440647e195a60cb44388875134a3f8a312c5810c290d9600c88a0818f0064348823d07fa22844b98876803309443488031081600640d480c70cbe1a843f0828508760264299802d1f421f9a063c0190062031c21c87e11ece19741998407047a0ff465086251b1e03941b247e18fea0062063c0190352101c20582510d2200c411e83fd12e6334c312802d1b1e026416d80c68c4b1fa43f287fb0c4a1f82669c01919430ccc4be4c93886e112424b847708ea107a640c6750ac131ee23c849709320ddc63cc11d005920464088f4e98df133c24b4c4986362472622c31b13e92fe618d89f2978f107c224844697830ea463c4b8d8f3a1d2c7b046658cca224432a8af69213195432b8af6807f00fc07b8cc8807f0e6c717849d099e04d2018c031007e026c4848b8c977b026c5c6c275171a06cc0e84b8d804e00a413280c1083d09d605e80bf04e92b46014801f02752ace00f822090ff026c16e86af08be21fc1b24909807e00c45688867988a28dc433823d143a24241fe8a39193a1e743dd84b9121b317c6208a34921337f41fe809b121a32743ce879b0f761dc43d48b8d097231bc62f846d174a0c7c5de867509561324484490d8cb62fe45e084ff097216543ce87bb15663c742368567063e2eac5e3890d099230aa622c69112e628ea609c90f06322cda05dc02501752bb64b98ba0957311f401648a589261234180848682bb093c55c82dd02ba117c6094867847a0ff4433899917aa2bac5698aef114a2bb2433c691047a0ff44338aeb12e631125c6c56b171931165738aef15da15ac64e8b8d0e0e) (ReplayFast.packedGroup 6 0xb1c2c7871f04fd123627f877d0e1e1c1c3df858f0b82308c30a438980aa101c4458389091a044c1a484e90cb21fdc423887b0d5e08145d888b196aa2d0a43dc69115522a8a423c69115522f4a3fbc6af0abe18ec26d87e9834e19e43fb86f48ec72ffc181448d911601541c4834909d219641fe87e90ec600c436e85c10e4a1abc24647638d5e2ec4521448d8ec6081424682748ec71d8c5338a9e8fd3222c02a838902260d242748659080e0ff435787e900621adc36e85c11c2e1dc4392831b11621ccc5338a6c8fd3157c31d84db034e0c6c43d86f59c2a0d9a1c4c9df0d5e296c27486590d220ff437a838915fa00c237ac4ff09d2101c34883fd15e20d2c35088470c76136c0d38e150dea163c39287dd0fd229742bd878e8deb170453386f495e319641fe80310d6e17043dd8a67097226944ee4a5b87fa13a432c8a5b155e0d2c337855f0c7a1b9c36e87d90e4a1ccc5788a670b82164c5bace470d512bf62e08a670b821d8c2e58afc962b19d456bc3c50955299e23181b68ec7118c713448d8ac6118c30a41b78af61852064c08516e9015606488b3091a06dc270894f0d2225cc02a448d89ca06de06488b3036e248c0db888b091a2b643b18869083211242288ac917d91d8e44581b7091a2a245b3808515b20ff45c982050cb60d1c34a86e90e521cb413f8431058e115c4028ba10d56161430f448d836e117c44583fd091a21a420c844908a2295456487630cb60d2436e87250e662c8418d8b9c8ec7295c56b832d06962bda246c1b7111612322bcc74b0a42158c342448d87fa117c24687630cb60d2434a86dd0e521c9439985790d5e299c102803104ea17042b186150c2e1124163841904fe00ac04286d30ab62d92533c6af172e260670e8b908d7b10c413f84570d7915e622f83fd150a2a2c54380310d5619c42bc85c10c2a26042ab476394ae2b1456a8add0696021432b80310d561ba42e085cb0e5a2b5c21885791c49123632a848d06921a5437487290e5a1fd44a980850862115c3b1899f86362c7a4a9c31b161d1d8e102803104ea09fc2e087628feb0c6c53347638ac61af61638618891b195452b8ac515aa0d2c04280310dd217042e5872d15ae10c422b857b04131abc30a41b7819222cc22f888b0412246c0db8987128a12344d58869083211242288ac902b626d2246c347040a10b61c5842d136a196437486b70e861d2c291862d09fa12344d884b70d7910b632c86e90d6e37bc3a1874b0ace148c4d8862d0fea12320dbc99911160324459820912360ff4216891b0cb20ff431283470dba1c9435781b704de26bc3998763135106de32c83470d6e1d2c4c1899f12c213fc102848705ce06da312c6911552251a216c8b3085a0d1c401826f17d510b645987e684df0e2c32c86e90d6e34ec396874b086609bc6a9420991160824434841908a2112435786248413222c104842d07fa2c5408983490cb2117c1fe8b3b12a602145ba8bd30d5616141258bae96eb19641c58ce2967719645408a9b15460e2c37487430926124425b846d17322a3a58ac1130692196443f8953010a1ba4396831b08660e2c59d495398722dda43fc31b14dd10b61fe8a5f0696266467642098192117c4458209085a21a420c844908a22b2452a83490cb20ff443f8b150dba1c944a98a9f8e662a7a58acb7b15ef1b74392873295931aac2bf861490ff11242288a550692196443f86dd0e4a0c6c4a983fd0e662c5252ac57310e2156c71b861890ff114422483490cb20ff436e872506361ccc35786150ae629b2216c2090192222c216476b82260d2421987650ed61dc437f849118ce11b40c584da885b21fc216834902261abc4a9899f8cb21b7439286e90e861a5439b83fd0e661f9410282750606158c31882e7091e12dc6f38b188fcb2de470e8b74885b0d2435786590dba1c941fe87e5085a2a743998e1d153110b632c842c8fcb1b74392845f07fa29f454180310e66170453f85790fca18544c0c3830ff521fe32c83490d2a1cdc089831b0dd21d0c1fe887f11622c4c4a9c8af010a254a458c659040a09d41818631112f19f4247487f8cb20d2418d86af14d62994216c38b085908264cc820890d300ac00f8cd28e6714042e5858e885b13fc37486b700621cb43a585c1085e22c428f42098412222c34883890cb20ff4374872d15522bdc5678a61071602142194389955233f2121c5631e461852104c0c908be222c19083fd085a1abc7b388af0316090c31c86350712082437cc34b136d0e2632c8a55069621fc01885c11989090e03d86591592296c434834b0482090c04286950dd21bfc39681c5038e10cc21880d7022204241c4843c84130e2c32c86e90d6e00c4396874b055610cc6a98085010607a41048e62885b1abc7b389b70c7618d41a586590e66267c37c40c991160ff411e88971942032467284e5188622dc2168992916f029c45b442d8d2624ec4c0898f040a30ec3ce87a30e961ca4741842d04f9339627080c8995f19743558f669647376426d40c99116225c65080a701922c8c6218caf116e264a657c23d07fa1abc079893b131e0d1c4484c439116029c45b894e964703244458897194208f4657865b0692310c32d8e0d047a117c1fe8b22995f0ff4445823d112e328406480ea98872a245b38cf717252c8e1a488911fe6)) (q (ReplayFast.packedGroup 6 0x166600f8377089202d4075c585157502e600480190b6616dc13d83fd001200642db85b30b6a276451980eb16e602e454b40eb8b9a0d1c075851b86362c4217dc2330ac100666578599001200644cc827b89c2196454a8aeb177e2f341a382050cce12e413d86e90dba17ec3a1870f05f62294243851b0c6517ee54a8aeb179a0d1c3338fba8b3332bc4cc80091bfa0ff400c89d90b322f0c3578659152e0d1c10284e1006209d42e085cb0ac638445e4855f0c6a155a2ccca330d5e19641fe84e10b3217341a382710062159c2e08a671469173618d8a688b3312e427086590836112422886150ac63c7413887b914f60e2c6614271868e09c2148c4870c6502e61a380ea8033002435782dd0c36106c27080b900323d3213dc659152a081435b8e170e961dc4181862f0c62225c2904271840a09d201ec81b05210026004803d0b6a16cc2db869d0fee09c413d8b6715a6264c5448085172608141a3865b0dba0c8c75f827e84f700f42db85b50fee002413d892288e30c8c389872504fe10c42c782c708ae119e2e0861884f709ec13883490cb600f42da80090b661a741fe859908ce08142388205069216d45b584e509fe196c35b80310af2172c3388b6488cf0d2432d85b50b6616dc34e83fd14f22a2c2758e1d08cd16661a4865b16c62e5c27586df0e0e1ccc4c0427b84e2002401e83490cb616d42d983fd133e09ec102895308e313ac04286dd006209d419187130b82158c35e442d8f3a1d2c718427b8b6e1fd2138c00913a909be0708c5481930b9c58c4009807a16d422f85b30b6e0ff43fb8009019226ac4ac8945130e08141a384e7085903262da85b30b6e1a74274865904de09c4089834904f6081406486dd0dd21adc38787431c2e0c0c31786310a42123c2b184b70cfa379c5bf40c9869213a4064427b8692044c274887f167509c62748d0c84df13a45bb8af31536021469a818b1bca2eba004c3fd04e200241a3847109ce09bc01e85b30b6e16d43fb827b08e2139c1388009068e196434e83fd0dba1c9439989a917d638744d7427b88e209c4004803d0b6e16d43fb85990bf6021408984e7068e196440683fd0dba1ba469a83230e261bf40c58431039222bc06b823d1c1a227c7f9827b04fa04f47bf8d1a88e300f42db85b50fee11c42da892088e309c4004803d0b6a16cc34e83fd08e2081408984e9068e196469d86e90d6e08f437e87431c2e22bc181818b0c62070c279848e88e313a41a3865907fa1b7439287330fca0c6c58942778c620c0a004c271007a16dc2da87f704ee002401e85b70d3a11c470e8946891b229c3c24471807a16dc3f34083896e30aa004c48d0e3a0e2c273803d0b6e16d43fb827104ee14dc2fd85e906420ff408983490ed6020c1c584e709fe196401886dd1a761ba423885cd0e1e1d0c0048eeb0a3e124c38d874717c911c61c584e70cb200c436e8d3b0dd20aac387874308e11c7601e85b70b6a1fdc13882770d3a299418d8e1d1505123601e85b70b6a1fdc13882770b661a74535831b1c3a2a7213bc5b30bf616dc1fe8277091a1c744a187330f3a1d2c683471d8716139c2db832107fa044c1a4876b01060e2c273865900621b7469d86e90b9a172c387874310ae11c66a984910406398c23784710e39123632c85b50b6e29fc49c85cb09d20d2401842778cb216d42d985b714fa250454c84e706922bda138c03d0b660ff442389db091a139c1c5826f04ee30ec138826d114109de1c584e70f3a1e843a5872d1aa609dc219484780aa00f23fbc8b7116512362da89d281e7139c36e40eb89ce09ba02ac5b7136d00f60798055007a248a02ac055101a222c24680ea8fd314d429783ab190503ae65780ea88cf2a1443b8a8681d7222c02a80f301d60d24272865b080e0ff44df84670fd21fdc5d047e9880e0ff442386af170a1fa46f248478cb61b743928733108e081433e8274908f12dc5c8855f0c7618d456b8b8288cf288c32d840707fa119c3fbcb971132081469d80310d5e09d411e85c110f622ba233c65b0dba1c3c34a87291e42158c32d8463143e08140188e830b820e1c3fb861881d70ff4445805501e6101c52b886315b22b54196834b0abe1394075863b0c7a00c411e84db066e17040d383571c2a030c2338fb681e7222c02a80f3101a123240dcef30c3d200677e861e8877068426d864d0ca21d7c299843b03a11236348839d0b021234296853503421896327875e8b2f196434a86e91e421cdc3a18563091e124c318838713460c0a246c39d08c61604223852d186a193c2cb80650cbe0e742c084470a5a14d4326864100962fba1c4c6591d8903ce246838900aa222c34886250d5e03cc55489b48c4b00f44008407108e18941a38205195e19641fe881b0d5e157c270863b006209d426d85c110f7158c0d38e150c2d211e3488aa912b9200601e8caf135d1fde22382c700fe09fa246c389091a00f4496448d891a0e2402a888b007a200461e84b907fa138435786590dba1adc018870f0f7617044d28847040a1fda423ca6712851fde23187f6900300f45f5448d8712123401e8958891b0e2402a888b0d221abc423887b080e0ff4400855f097218ec26d81a71c2a118c27f848d0c3e158c2ef852090f700f44aa484783422c8a3fbc4ff1d0614841c38563088e185430f807f0b82) (ReplayFast.packedGroup 6 0x23f2473c9b50d5a160c125899a917b2a8c5bf88b588b2021421848b18eb212e4489865b1e421adc18d85630ad2385c3b8896d0226123c3188303040214c42828b3e900b196c489875915422be44d98b7d010a1ba437e81c91772077c48a8b4109960c6c5ed45978eb22e7c5448b67132611640428fe481e300fc0ad87e1122616fc2dc8597100a22f4270865b0d2225cc4da8113177637940c58d3500fe111c22b80f10a0a14cc10088b081e322d432d86e70f521b7c6e48bd70b8e078c5a188b10bee0d4c07848bd8d2225cc5ed48058b721a4457645978b72244c40284e1097222f42dc865b1e42165c2b48113188226c245ecaf90b2d21de1c1852c8fc316fc21dc8b3116e16e421d45bf96662f34356858304962ea22ccc34715291346326865107021d7c20e85b90a65056e2cc8fe9122611d426d818b0cc2196c01f83fd02b61f842688387073616fc3ac86e90e5a22f43ae887716fd23064c38781136521ee1028dee90ef1ab47b347e1874213462cc8fe908ea136c0ad89130316196c1fe849d092e041c3f087590dd21bf439688c10386077c268887b10ee2a8a268cb7f09a223f2460c9b50986266a3f0c59902b611d43e88f631775056e01f85991fd211d426d818b07fa1f840ad838707361d64489865b0d6e1ba43a588bd0f022ddc540856b1f2122f639686fd16fa2a8443d89b282b7244c32d8497096e22f40ad84e5063e3c842b584cf122122f618f84cf12291f861d0859908ea0c6c18f8c6f11ed1d6627284e3130d16665fc8dfd179a2ea417dc47305f510b6340852c80ab0e9c24e85b90176193c2858383114e107c07b80bf089222f40d6403f807e01544ef40eb82a212d201fc03f11e610741bb801f0836112405a8dfd00aa10b40758bcc885b0154599803f801211d426d818b1fd20154330869107fa1d64355803f085a25cc2d987e11182239c4ac859914be2bcc0ef834b1281230649c896d0632230249cc4e50692196c23a86e90dfa1cb44a2887b127223840ef81c2928b0d2432d8b7711fa042c61c47e189a21f824a0c65718fd24e6083810b199a21de26888e08eb3002423a84db03163fa402a866107fa00fc2af85b70b661d644ac8acd0b32297c484834b10ed1d66330855f0b6e3fa43ac891386920d1c4a247598cb611d426d86610abe16dc0c58fe907fa1d645bf89b5154621a443b47599fd2056c23a84db0316139432d86610abe16dc23a83fd0eb21ba437e872d10f627223acc31b162d10b62db8f6680ab002402a86ab099a1d6217dc4c3173106ae2718b7280ab0154479841b08a2112438d805511e606ac00482fb083a0e041bb849d024a007c20d8449016a37f41fe8b57069a10b42bd870107e90bee02a88f303561074014841b017e06b401580c1070611446fe83fd1c320bec1a6842c8c370d1c4a3442d908e2f220d5c05511e610741bb8381003e00ac20d8451089210b405d8dfd00120ff40d5891318f6127425b81251272186c4ee857b0c321b4c2ad493981722aba489c41b01821074015845108921c6c1c18029017e37f41fe81ad1c320bec1a6884715d123ce401800885f7229c322856105f63834160833a91cb025c1d48446917b2f040168377088e072c24e48a7867a380419c442d80aa0024401841d06ee0e04216849d024a205a44cc31f11e510b640181ab08361124228871b083a00ac060825f070600a405f8dfd07fa06b419e864505f622641fe88a1085a229618d89f091430c6c4f7489990c6139444c48038cc211c62da855e84e3374433f40c98c9e0cda02ac0090cc20ff423a8fe909b6062c2af85b70b6616d402a80c9121225745678a6119fa13ac43b40c980aa002423a86610abe16d42d985b71fd2196c0648947135e0d1c10284ff10d21adc43982e712e1032602a80090cc2157c2db89cd00120154330855f0b6a200c23883490cb60ff4102827109fe196c23a86b7019221ce70b874b060621cc291480388e20d2432d84750cc2157c2da85b30b6e0ff454e8b79010a2cf418c8913099e125c36e8387199d11c6330855f0b6a3fa4434405580123fa4238891b08e2200c004866100aa157a401c3fd001211d426d818b0cc2157c2da88030caa0d2c36e86950e261bfc4e9887b869621ea238c00908e23fa4624442d8caa172c21682fd006111c6401800906921954330855f0b6a16cc2db847509b6062c1fe86dd0d2a1c4c37f831b08e2279c13889b888e329ac43d8b1284e30d2436e84ff04e20214102856308e1200e00486610abe16d47f488030b31227e18f88bc9007139400486610abe16d47f484e310052266271898512720814216c567085a1cca01fc00908ea3fa401f84da8ae716cc28285730a59225e33a865290ef1ba404286fd0e5a21da01fc5b5073600fc231849d0092111a43dc08510ef10cc0e38873870e041c24e486989ca138c4c5486389c613944c148578f3a1d442a1459989c613944a640198b6621a2004c0090b6a2f5400c4009803200246fe841b0b321072423c5cb0e66396474747f58b662b223f3c5851be51f9632f87858b66157a0d5c5b3083610742248451035621a23b5c6450ab91d1e12f871d86b20cda00cc01900122e3c4ea831b16391c6e2db81aa8d7b13944c6461b8e66159c43945fb9e521e1205cc31d11c9006600480190b6a107420d8dfd0172))) (q (q (ReplayFast.packedGroup 6 0x29e27080a716022d0c10281d2814f068419e823d09c2195c0538347133634ea053c1a1067a3834453875f03fa074457280a71da907f60d0833d03fa0ce41ac8256915f0f141f945bf916e16fc51d448d88fa143c44b4275871612346a9426d916e289a0e9c1a105ce0d1c0e9823d115d09ae32b826b0dce1b7c13a87a90e0e17d4134898484d709ac3d4877f0f363c3c136898493572e344c2490d8cae24324d4c67f1ba23c3a4d2cf2b0f4d268e04b81d4933f1ab4343499389c2287212bce131326095a4cdc3fd051122de71188b69333309c1b048b7945206846448651067a0ce44538023116e0d640d08e131cde264e2038288901f11647394273840237ea135c4ff0bea09ac139880f1309263610281d290cb21944c249878b6a2aa24c2c4ff0b2122de0d088b709b9260e6f68f60930313845c449599e8617e24aac6dd09fe3b9249cc1a11271254e1cd85cc9283117465c479580ca1e52486ccf90d6d23ce10086ba9067195c13a443b85863dca02ac43b00a916fe0d089408a3704040a940bb869a08f462b40558a3619e447985bf073a16e405d85bf0a3619e44798055146e16e46208a1d0b720bb425c8a39121a1ee43db879b1b9209ec51a478588fa0ef41c245bf8cbe1e1402a851b0cf223cc51c8a1d0b7e116450745bf897223f417689170cbe1a444198a29146a16fc4a9491585da381a28dca3b0b06245205dc4630b0210fc05d82ed122e16fc2d9851b10fe14bc0ce8ef092a719d46ef8652928b0ff41c3843e92830bb449cc75f0d75245e096821906112456356824b1451244e1d28530922307b42ae490f873a10fa481c4e309c22b1221dc1a108761372479c8f313b123f60e18e7918bd23de28288c090ff16cc65f451b8b0216cc43f851b05e60bd47a548f391c628ea332c66511e30b0c11948e78316073a471c31b13d913b60f784ec91c3141429848c1878a1992438c5b310e122f62d98534916313842718b60915318a41c4487f90fe1d7c29745bf8a1614242df489b8cde1aa2449c31b13d121fe327850b114d0936270824c90b336dc27a8d86900b15d419b4257804607fc12b80c28fef073c729818280ab0e8402a47e18a02170c2c840559fd201523b5c131060d01563b58055026227623d7c4bf11c51dae24e8651060e01544ec4759858e0d7a393c0dd05c51a26729817e8c4b15d419c45bf8aea00b40ce88a68aeb0bcc17a802c89df2f1c22244ed8566097a02acfe900a913461bb8418885b197c34882f30a16194a1c1c4731fb101561d0805484f714042e58e4b1d1d01562df8055068e2a5c13d8a8c80ab16fc3f280550706196c31285c5085a09ec5b684e308b21b7436f86c11b9217cc2fb8563058e1ab46df442d8cb606ac4568b73175a1b7434a845908e61b0439b849d0be6041c09785630aea14c41008ae1166d0e0e5e7827b1755015632d80550fca16e47058457088a025c31282f90706171421686dd0d8217cc2b1852d0aea22b4393889a885b01542dc844509a2025c04184ed09de1a2413d889b0aea10b46c44689975a1a066f58c128c630c644874383812e020c2dc88a9179e15d41c18cab03961eba312cbcd04f62ea22e6c125099e127a2dfc31b063e23c46f58b288aeb1934285850918f2127228dc52d0c4a14d2268c0f10bb90e0e24f849d0d0237321c0c69d06c509ee23984c3092d070e2e385690be5056e1d0857280ab0be402a40f18b723102041c65f0b723d9a02acfe91bfa015404182fb1519020e02a8fe90b9a2a5a02acfe91bfa020c32d83fd068e03c417d8055083611442ba8b6d09c61b743928733174d015632f86910b720e9c02a86a10a5a1a046498497093e111c0e584d081e300fc0418fe9068e196c1fe81c30dba1a5439286c10e6e03c42e28fe302b6163c20e84fb0c5e0e041bb849d020e0c0c10082690a62158c2fa41c389c6056c28d81aa82b71f44594831b175903c659a831b179d015632680548107020c5478a6f10fe2a8c18c84cb11c1020e01f815b01e20e0c51184e11226196c13d85bf0386081435b84e11226385c3a58771107e24b408983030c620b9c596848f167e11ec1e280828387138432d89ab02261ba437e8baf08f6136c0c581c303be2444265891717a516fe27089130cb62f4457c82050d6e385c18182e7168109ee01f815b01e20e0c511891304f62f2a2ccc44f08be384c06141d38cb61adc36e8e1706460c0c13e807f03a50e0e0ad87590d1216fc1c08c890b3200fc0788bcb07062efc1c58b708d131dac1a388590d1216623b5c76b034222cc20384db0ca20ce445382bd0046384c451476b807e056c07887590fc22a5413dc4e10cb62efc35b82050e9620fc5e2827b0afb15f47a04383807e03c454a8dfd09c22efc3fb820508a2178c2ee8d331bde107c1ab82c30ac60e0c3b583368fef138432d8bbf0d6e08143a58def107e148c2b18bc509f62bfc13d47e197963a245dc4759971622cc45b88930d130684459840709b6194419c8e1306b239ba2cbc57d0d1103c63f0891301e20ddc1c3815b0cb600fc1fe87f7083a165c40283fd0cb6244c46081130eb2240c45e47f7873a03c22dfc7f7083903c63f0891302b6196c01f83fd0b7e03c42cb8805116222f63ac845f1226196c1fe86e90e5a239c45e88f3116a2a3c23d8b5091e72c5c5b784cb0632) (ReplayFast.packedGroup 6 0x2fe45218a4f0aca29224d8ca431362278a5fccbf9148215a451e4bf98ace15ac5234bef858a178a5f1c1d906662f8a268c44909a10cae175832a847f07a4134823e97db0a7c1684beb808a088410d85bb0a592f960fa82bb04652f56227837d03212f4e61683b9001e00543ba4b858b5a2e125e8c361179f1a7414a4bcb8b6e0a525e4c40f09bd2f1e07a8152978b0b0c11c49999146266462b4bc18cea0f142b04bbf895612d42648151159e02fc75284de977b2a040168117060d2eee32b8c5d0c4e06ba5dcc12b099e126a5dbc68d0b5e25ca0d5c5c503563c3a5d9c34d0f523d1a5d8c6451bf509ce1398de096872d0c186883e975f105426c4bab86a62eaa23fc47f096120fe0f18ea3107d2eb645289dc975703647244b6f89fe1c3c3928b6f0a412ea63478ca696bf2d7c2c749558cae25525cfc259049e00225cec05718c12e6610d8cb71c1d2e460f68232971b0dbc1d94b8b8b3a34ca5c4c0df089210e404f801f082d2e1628385a297070e842dd8f3c96ff14345ae4b7d89c61b9a5bdc1e716652de61d0887e96ef13a42494b55899e2d525b8ced30cfd2dbe4c28201047a0a525b6c5b70d5e0b7430b4b658b763e9c2994b6196ba09540644b5d8b62318a5aac3a119e12d461d08f3c968719b463a418f854a063a577c5ab15dd2d0604d8bf48d7b138435e460f8b7a183a59fc5b919552cf62d78f5a9677138c6284aff8b762bfa484c65b12112cd61868fc6966714fc3bd8f7c8027057c6388df51dda004c0018c0296630f1426483f8965b195c3734b2985b60b540614b09868a2c22591c2f1060d20064008614962f0a6c14c82d504c92c4e467831f13a925d604789749623013402881cc81b7036c0504b058a120e6429646898d120732580c14d030d2bfe285820f0a5d2bf60ea81d101ee39d209dc05102752be6016819d0c492bde23e8384951f08645474af3848a09e2578c39908ee1272577c5cf0b452b0633a8ac095db13842718b6a95d716cc5de4ae99ef21862041c19f01052b9e15982608033006420c4ae585660ae42d14ae185660972541c5070a5e2a0c56cc0530a592b4e0f78262959f075c07e8150836707640d94acd804e3082564c37700592aee16e829a8f870d043e14aaf8cce3172124c58b04912a8e03081db02022ae40ab4aa18ca20c1a4d7c6510c9e26ba196c65b06592a7e16285e6953b0d0c7614a9b881610fa54cc48309b2136c20c819f1be12a5e0cd84da951f37745408a8e952b172c7714a898b66098c5448760951f046c1834a8d9e3614ba544c5a70ba60972543c52f0c9e14242858309150b046c0164a838a0e169c77a852e95030bbc178802c94ff179c30c4a7d833e137a53dcf5306120bbc0164a79822a07320cbc197039929be23c802d023a1262536c09b088529ae091830a94cf196c6a34a6589722c12459c05d1e2103e607c80fb0ca5029e33380a683bb07ac0ee4471811e0742041c48309b5009612a88b3004a197c12a85070b62169c2d1845114be020c322860f1e9a103423885751bc615dc7c3402584aa141c2d885a70b46114452f8417004a228c19d819901860b541af48a386ae228a1aecde30f660d7a041c33d066e06640d083570186009420b808306ba3d3252fc08f05b60a5a43dc34710f5296e6298c56936b0c6446e49b39ca6073a2cac23d07fa16524d8c205139926be1c28574933713fc2c7498d97f2277a49cc9f3063a236245bc9e9115b0c6c4ea4899901609ac139c34d1835090e33387b90fb2090c33f426b8b8a39fc78e41ab8efe2d72053c66f165d01562b285c304d50026004805504e6194464480a705da06aa3fbc4cf0fed09ce053800900aa09cc439c9ef0c630c6c4ed40b98172226455740b9863602e20d5cb3106362b9a053c009116e01540538fe9178500260d5863117f206ac45b8bcd00121944644463180120bb44ef81ab835618c400482ed13b118c674486308deb1abc37a468189722752318c631035700243288c8911c606aa318c00905da19446448ade835721cc31881ab014e22dc340487380120bb445b8aef0c633fa405341ab916e2a4445b865700120b9417684ff014e19446448ae505ea0bcc102834710e61adc0d588ad166e2f040168395093a049431848df8cea194c3b5c50f1f79021e2da839b010d18ce0d083388b7f0c744634599863a237a004c5bf04e600242cc8e8911c5166674489d8801316fc13980091fd2008e47189d8801316fc139800911c62b7a004c5bf04e6068419c88a7067a008c4eb8009063626e2004ce0d047a0d641ab834d19121934321800909c2224a004c347040a06843338657131a1adc373862f0e961f6429086a909ba159c2b585c1001216642b08bb68b7f029c45b82730b7e3a243408aee8b7f029c45b8fe9175909ce3b58273014d0a462608cac84e724e470389ed04db0c74469425793d20c7446741fd84e626a2053c055116e029c5e180a7116e01547448bb2814f029c45b8a97116e3a2454840a784da16fc05382e50ca2138445b81fd04ae2f34102865709c20d1c36e870f0d2a1cdc181848709fe18cc3378b3684af08141a386570d2a1cdc18181071f1907f645b8c8915dd029e13685bf116e029c5e684ff116e138432b81fd068e081434a86dd0e6e1c3c59b82e70cde0a4418141fd916e2bba0e9c5b514cd)) (q (ReplayFast.packedGroup 6 0x7d435a85530a9e058c689885b15460cc26cac3dd1a59359669486ef89ea345a2a5c6d31a3d10de1878d1286d31a9c69742cf801600347c7420b853a0ad415b8d1b1a4207ac18b82311cd23dc2036c07b0aaa349402e85491a5a031405a80b1016601b467980e31b1234a468f85f1053e09a4167406d83d208042aa8d250a9234b429b80c5016a00d40368c1f0d8e1b243678d270e2e0da437787311a3e0a7c1348e6104160b342c48c930be20ddc694843708310da60728d29006a14dc2a583691a49152e68b80e51a5200d43ba853704021b1c3678e6d0e06359468d85550a9634bc69685eb0ada13dc64983cd1a5535960f482a7045507e606280e119e6365468d80b31aca34940fc82349acb345c0708cf301ca34a4062801283f303140708cf301ca34a468b8d951a3607dc0fc802b016a303c6068191094235926cac2a7015d364e0ac815f1b2305446894d8f9a2e33cc69581730dc136362c482649b13017c07080c29b0f0a8c3724d7980f60aa474d4c9b85420a9c68f8c9b1a3935d61bc8e649ae70fc46b2c4f71a55358e1dc853d1a59358668f80d9054a17bc35a82cd04d234726aec035183d0f6e1eb8d2907b6356e69584f71a2d356668e8d191a3e0a4c13489c48eeb034c036401580b61b8c3ba8373002a10123c8c07b1f3d15c61f78d2d0bda14fc1f68d2b0cfa15c43c8874d1cda355a0c7cd590e5e063a6acc53f1d2e3ad46abc3b9002a3df26aac0d9055e0a3a6a3cd2309a310dc2684d3b87ae3492687c53b1a1e2f7e000800d17bd335e03e8cd68dd7344c0b286ea9a732f9468e4d37831e14e43978e97076d1c463aa86cf0e22396a047c08f03a934ce027813689470d0c1758eb88943128c250865288573a046b04429885635942148d28885710ac2118d26828f057c0a34d3180a60eba09ec0510279116e211845a9a1f0abc66b4d0d8d9a01ba683c1a70f9533e61bb85a699ef1384272892299db11cc44b4ce9879614b2672c39d192130e61ce8c38901f138c40744f988b213e2126c38b0499155e1d08382847f036411f40318cae00c221ec6450c9e155a0c6c18d0879331629e8d0e997f1abc6704ca38d563ce2649cd190a3a348a3f4c5b90fd132462dc852c991f04640a584c50309321e27586e697eb120426c427184e23d824c7c4e509c2263a5f9c12519752efe589825110092c4e01681a90c490e561ca840b17e9122e283802904aa0bd45ae87c5067a11440d484168913095463280dd8532037404f42ff8d7632dc0278c9282db0d2c27286e682d7326417f816b02da0c04245831b19c6044c4f5810709122472245c69b06ce32640b68113060205ac17f81070cba28c432e89310913075424484c91949122632f8663091505b634d836702d605b466286350c7612240a68c8a8913038434d836300be198c72888a313b218d431d880d09b2104c208844f177d05b60b5810703121324662416b85fe1224589816d02d60c7c6478bf319c606e463e83f11922197c33183e7190e14744ed4b138d360d9c33188c70912041c32f86610cc6328c589821d02260a2c0ea88ba99470c0463e84f5194512262448cbe99c71a6c1b344898d3605b40b58bf309120c0463e8cdd83720d9a244c1070cba19843318add021a12244ae4cdb88a21eca47fc45911fd336620485a0998b198c4eb4cbf8cba237264cc65d0cc2289c33088930cc2198c4ea4ad79946184464c4371849e0cda17fc2ff096e041c1b881888a4710d47ac852489170a2c10e437185fe12dc083869b03060dc40398cbf06ce0d8c15b86350c76148c5a9437189160dc456b83e307de336a56bc371198a2b5c1f484f719b1331664883e9190d2b5e27b8ce885ff05bc17f448983aa06ec5f942ff8cba237417f8663118d0bfe330866316260dc4245848905fe197c46a42ff86020bfa56ac31b15a90bfe17f8dee819b0b041b04089819a2e342138088932f13f477747658d361a7c30a881b0eca18d431d80c308a612aa087c997021e25723b2c6350c76018403284b0895f1a6c34f84610c2a114c1fc4371896e0dc42458cc5197d0dc632e8371197e12e45184371896e331425c84b7198a12242b181070cbe197433189e31486043c08988dd12622b5c5ff8a4909fa12bc3b2837100fe07523b2c6350c76148e1e084aa86e31974421865f1486198c4f1869b0d3e0dc440d845708c6286421a87650e96148c1008205139a0b5c30b82bf05290dc634d869f06e2030c669c4690c3d2b5e25b86350c762b5a257c6350c7605342574ccf8bae185a662c65f0c6a1974330863b143e289c2b38ad7144132fe3308a1a997319bc1a783450fa932be6f08ea31e1d32ae2d88ca18a1a168a649c25504b6087a641cbc51fa6185a63fc2c716dd31ee33086a098f303e40164c75869a0ca2579c34315e531c6661882098df38b46114c6384a20cf2630c0490149317e1778dfa98ab16ec10a8f9c98a316ec14d4c438b7614ba4acc9590a490a26207828881a303442f88bec81b7198444e40418082036a620c04b19b930f61a782eb065130ee2e2859095df143457745e18c02178261cc5b90a6930b62e78c06845f0c34156822e9857102c1c24c23858208ca610c65909d21b9a609cc131b2636ac29f8db49827304c6c885391b29304e29e853b1b59300e6918d1b1a4a079c1b58b3297ff) (q (ReplayFast.packedGroup 6 0xf2c691803707a600540b28d1301d23ab46fa8d0c81fb39a47b740d7886e005600a80d71a5e0b0c68d82c51a420afc68e8613002a035c69782c31a36016c07e8d150572347c6d08079002e393a06bc01501ae347c0a1c2b70d4d035e00a80d71a360b043ac40d79b42005407e8d1500f2005c06b8cf3028634940ca853b1b2906566d087911a3a0af43518d208287063c2b88d2881af016c07e8d1500f2005c74d8e971dae397419280fd1a2a01e400b8b9d071a00dc06b8d2c820313d469440ab802e14fc5e940158042004c08080c3018a005469080ab1a3603f468a801701d2016c03c80ed060a06541ad41018156346c08081431a3a016c07e8d1500f2005c0e68d25089e114c6938d2f184a162c37186c706e607720e6c0ab1a3604040a18d1d00b603f468a8079002e0734697833f88a2349c187ce9b1d2e2e320e6c0170a7e1e42080c0ab01fa040406a83511a52112426f81cd03cf0c3c67941cd81aa34a42258d2f039a079c1f7855a83cf345c68d80d51a52112c692853f03c226820a1c0ab1a36016c07e8d1500f2005c0768ed71d361b8c1828e5d1d2e0dcc0a18d2f03ce113c192cd250a7e355a0f3c0fd1a2a01e400b80ab1a36016c076830501d2009c0f38265032b0c840ca41e79a4e01e400b805b0dc60dcc74d86cb0b120776202836f06da349469183d1079a363a0a1c0e9004e114c2288d251a4e06541b78142802b02ac68d805b01fa345403c80ff002e03a4013834d06d20d442008305002a114c22886e31a4a349c1b9819506de0c9419f8404802b0da41a880fd1a2a0d340558d1b00f203fc00b802703ba14dc2018d1d03ce16242ce80151a4d100e00b879083bb0da41a880fd1a2a01e400b80ab1a36016c01480ff02021b8c1b98401060a0d340748027181e30340ee8d27032a0c9468e81e70b361624329840506de349425481f883bb34540ee84db083d077602d85890b3a077468e440186d20d4407e8d150156346c02d8079002e03b21a8c0210026031406a80c3089a34a219fc58903ce3472118c7c70461079e19c8264828710141908d8c819f1cc41684017853a009c1198016815b367c0a140ab804e08ca00bc29d0042009c0098d1b055e0a841538d2f1a3e347400b80ab04be0b5c2f140ab9a360a9c68e82af1a5e16746938589055a348405583331a2a0c841508d1f00260a7400b8d8919e6008468b833f1a5203a40ca86f30dee1b2c1b984050806001c1b78e811a4a0f340678d2a8157346c1508d1f00260a7400b82ad1a42008406182a71a3a009c16d8e0e802f346c1568d21053a004c1ad82af1a5e114469384531a4a0dbc010833f1a520a9c68e82a11a3e0ab469080ad015603a4014801b064215d41998d15032a1bcc37b8e9706e6101420085891a461b5c68c81e7002e00d467983e91ac50cfe1578d2f0026113464d40d38a76034a158c3d91ab5051e0af82b1028e035478442b180b203540008007000600d40a18d190dda39ec76087570a6e30a469285551a5e0ac474d42ab85660cfa124cfd31a3505ce15c8ebc819f033c0b98f08845f34740f2822d855609220a0cd731a2d03be37086c70d8a1b6206bc3cf1a45035606b8d168027359436483511a5a03bc67980131a36035468981db1a4215bc11740d58d9a03bc67986c901aa347c1a88d2d0026346c0a08311030606e468c81e70ade08b2366c0ef07da33ca364c7150eae0d4469680ef19e6004c68d83d707c63494691853d0f4903561a88d2d01de33cc68b80131a360a8406a83d71a4a14f45e9456f8a7a34ea1a8c0ef07de33ca077c0ef1a5a0d4468b44f387aa34921a8c4f307d634aa19fc281189903be077830f819e345a077c0131a3603bc692853d17a60ab469083510d9a0cfa077c30f01dd0d460ed8cd681df03bc693807d0026346c37086c70d961b14634833f1a4103be0098d1b07a60f2c6ae8d230dc200dc36386c90d9e0d443788703071a34bc2b782a70542347468f859d01de2ff22b7cd5d0026346c02d831300f234540eb81d90dd50e361578d0e81df14dc1e58d2307a634ac22f8dfd084203bc0f78c930ade12e41c640ef817a099419081a71a2a136c0ca865101de0ce40ed8d129b573acc13246eb8dd634826d0c0d51a2d0cfe0ed81d91b42344a168c2a505a1004e009833f19e5004e68b81711b56004c68b80cf00ae076c6908f090d962f946bc8d1c9b5702f401a8da397223462366cdf50d9a1b826cfc1611a2d004e19f8d170026344a6cecd9d1a55004e67980cf02be367c0f68d19006a3c2436386c5002607646d0ce671d590cfe05880bd047208cc5f28b91003a07dc380833f1012060c26483f11a5a23846498a2a867f34740ed81d7029a348468a833f064a27f26cfc0bd046536762798d169abb34ac0b98d1699af058c689430f82e2345a154c30f1a41004e690830f19e6033c0098d19006a3c240a3c6c70d8a051a009c6a71a5e33cc69082a900263492353c6a71a410aa62aa8ec106bd004e06780b1017a22cc00982b105460aa46948d2f1a3e3474303885b85020b8a168c5ed05a1153e1e58d2281a70abc225844f1a52349c0698cd683f3114c0c8406d855634bc14f8d1f00da07e2054c0a90a6e2f12198c1db02ad02a605483311a3e38dc6ae8d1886630dbc1dc87570da202a46078c0d053e307c3708d1d005e) (ReplayFast.packedGroup 6 0x1be363805d8e9a0eda00bc2b11a4a000c163800f19e6004c7588d19006a1dd436787311ac208d40748f688007359468f801700060f546964017800634b46928017004234bc0698d1b07c2348c1b58b3316f607ac68c82ab1a39005e02e8d25002e004c694806f1a4e050c68e8c27001e33cc62787570da2035436a86e08287349400b800f19e601bc6938c4f0eaa39740698e9f1a35034e02e80131d9901be69480d300ba004c7668d1b1a4a005c0378d2f02862e2c68e4143801e33cc06a82a700090506159885a81a701740098ecd1a3634a469280031a5a1804697806f855e003c67980d5051d01766928d650006005c0608d2d001e33cc0108611089234bc1718d2700ba00dc1f08d2280bb099c0378d1b00ba34641558d1d0b161c32037c0610d8e1c5c3698be5045d01860078cf31f66345a02ec36f16f5005e00180171a36359469680211a5e14fc27940178a6e3f4a001c0030a6e092400180130a7614f46978d2505721e52001c00300c6003c6798d1b00c2344c0b1831102fe1fca001c0171a5e004c001805d1a35000e06980171a5e003c679801500263b341e18d25028634a42248d2706de396c3ab86d11c6e346401a814100de000c0ac8150828703540a0810081a7034c1244141801e33cc01a8c1f1a4e11246b240d3802e34bc009805d80ba050c061405d855e003c679805d000a034c692405d801e079a00bc00f19e6004c00b82b91a52030c2288d2708a6349462787570da2035402e41019c6e346202ec00f19e6005400986e11b26345a007c00f020214dc1ed8d25029234bc02f80130dde34a422683e30186348c16182bf06d6346c68e877b1d3d003e08081651a36038c69480e11a3e031429b83db1a4a0504696800f053e34e2007c05d02e61d34372800f077105ce2f88dd682cb0f6c69280e11a3e0314080853702e504061ed8d25028234b40b28d1b0a7a040406280e11a3e05ce1508bd2820305940a48d2f1a2e017c009817302fa040468f417d9a360f6c0a48d2f00be004c0be80c3089a03b4694417d828234b41ed8d250a7a05246978d17057e0b1468e8d211d3e37e43b34173828234b40a48d2f00be004c0b98d1f0be234a422680c3058a0d7a0b9c1491a5e345c02f80130203005c0804169808e1c020b2c149178a34ba0a2c02d06ea0df40a28d228293050469681490a720f6c692414987b61bbc69483e3029205946018d1882cb1bbc69483db1a4a0f8c691836b07721d5472e81491a36038c02f80130ae2347c0b28e9f1a39059661382b305021184171414982921ad468e8fd31f9e347c1498d1904d2271a0a4c3db1a4a05043778d2907c6348c1b583b91d2e01742e0855b029238dc5f28e391a3e34746908da11af105262e0814107b6156c3778d2907c623845f281411a5a1bbc69483e3192634641ed8d251a460dac1dc874f1d42038c0098d1d1ab207a476682b50892118469382e304ce08b20a2c45b1a4d05061f781411a5103f62a48bc481db349468d82a100ba03540c78d2f08a2349c03e830e81d334bc2288d2706de01f402e80d503ea347414f86da81af347c2f88da108a6113c6978d27046a07b40fa8d190f1a3472056ceb11a3102ae6d0801500261b2c370815902a2059202cc5070a65008669685ff089a008468d80ab00b1008669683eb07de062468b80211a3e33cc00a80131b220c4478940ab816615242f2405980260b0c7b440219a5a00842a38d2507de33cc29b83e11a46004c0b48d1300c2005a010c44d1a5a17fc6f1400399ae344c6d08d1f01aa34a40098059016e34940018021076e018c29e8d1a80071d4c3ab8df50da2000c75640599b42347c15c81431a5d000e001806e8043004c06280d51a52368468f81731a5e02dc0618d250892396c1b78d26802f03940b94015804e02ac68d8c230156346c0138d2101ae00546d08d1f056a008429b8234802b348407480151a26035c0a48e7b0156346c02c80171d5635e468e82bb015a0da2055c1dd0156347c0ca8d2501da34bc29f80fd002a344c00b80e900420b3c75540fd802a344c07482b3056e3474690831701fa0522076c0ab1a3e0ae405681451a2d02b60568d150052009c03d807d1a3a03b469341458156347c15c8351002a344c00b80e9028902ae00a8d13002e03a46d08d17015634bc0be814582c205120bec02700f601f468e8d2702fa167431b40ab9b4206540558d2482fb02b468a80151a2603a419083331a420c5c0a4817d181503b6228859d04ca06a420f40ad81da073469780ad1a360054689801700260ae41a8820b1b1202be0578cf28417073469780151a2601e40ca8d2500b2005c19f40ed802a344c0568d1b0622347c6d0801501da344a0e6c0ad1a36005468981951a4a005c29f82bd0416347c6d08231062e0734690420b857a065469280ad1a3614fc00a8d130566082c68e42bd832a34940568d1b0a7e005468982bd0622008215ec0151a2602b468d83110463065469280151a26005c03c80590dc61d5c76b8e5d015a346c29f82308043065469280151a2603a40108013018a03540618d290892305469340ad804e308c01380ad1b42152a056c0151a2602b469040ed802e01e40748eaa815b01e402c801701d203b46fa80d70159077600a83111a25073615b82bd1a3e34746d08790832b1bbc69483d719e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbda155c50705530e7443f42a78b4e168415f85e4854726942f9429f8b8e01b214ecacd1f950a3e282889684930ba41a08302847706844534235808205fa02cc5ad00b108c65f285a2845f11ec646422d89f6189c79185a2845700543268bc884533854437420b843a08842db8efa83eb11d464640138a0e00542dc8059167a07bc0258285002507ae1a5834514ed07a632c886a83cf0074013813683bb17144c241cd8b023f320cac1d10092073a0c7c2450fc103ee07d8ab882fb164477b832882e7064c54f833682cb03dc0d6415f8092027a0a4c483090237720a3c4c9047505162d3829908a23dda0a1c5af1f2904d6015825d04c60afc7d841018a2a0052077c0270036087a076c5b104aa0a62074c4590be503963468cea81bf1abc2db82dd0c3d035e2e987cc81ab14c4327830881a70e2c28f40d187521272067c5050aee244a062c62909d23b1a057c4eb0d6d02b61e28f84815700a400f8134815312fc047c4bb170d022e48384b9120101be399850110ad01b62b284fd0be63d0c28f4069898a32b2032c34b19cd018e1a5808509d63f6a030c3a10936193443f405d8b7614ca02bc6af194d00de2bd8b6c806b0914175834f06860ca2017c1151975008608d81ce802f16c412a85a6802b103c5a74013813a02cc06f8e0904bd003e2708b8e801b1a7421f844501be0272005c5bd14d9001e0268ac8800b17742f284510b4d000e2d78c068003001468980070552003468d80051a260004001800b1c6e34640368d388017003468d80051a26003c6798d1702be000400180c51a3e039c152829f001634bc68e8d2500421ad405485630a6e154c6938c050b3e351a003c00d1a360014689800f19e6345c0af80010006031400a80071a3e0a7c1518d1d1a4207d437080130d8e01a468a4007801a346c00080051a26000c0038d1d00da0402003c0071a42003468d80051a26003c6798d1702be000c062801503ea004c68a8709005e00d468c82811731001e00180e51a52003468d80051a26003c0038cf2801b000400a82ad054e348468e800d1a2a0754749400d800a344c001800f19e6345c0af80c501dd002e000829f1a3a0a9469782a10d7e346a000c0051a26003c67981630002003468d8017000603140078cf300ae002c18940178006005403d80791a3a34540fa80139d26023c726400d800a344c00180c5001e02ba000c0051a26000c062800f19e6348468b815f00023e5c68d4001801e33cc000800b806a34640f68003016608ca000c0051a26003c6798057000603147438d21000a344c0078cf30002002c03086c70d8a058c5f84007828e345a002c00f19e6345c0b88007000a003468d8fd30cea00da006c013002a0544002800f002e00343a68003000e03140078cf31d4e2e341db8d2f1a4e14dc29e8d2d0bc2347415388b2806f00343a68003000e00140598c0f181a3f4c29b8f73094e0edc692401783121294692400d8d8e000c68b80c5001e33cc0b886e0800f00140038d25094a3672003cd1f000e346c150800d0d8e1d34736801700c61f1c1154017801e039c001400d9a3e001c68d82a1000603140078cf300ae2f4c031800d1a51001e00a8013000e0542006cf0d00021dd2003c005000602cc6078c0d000e349425384a91ee5001e0ac8003018a02cc0078cf3000e1b1c7858da2800f000c059805d0a6e08e2002c0150026055a001c0171a52001469280650006001c68d82a1001e33cc6d08013015634740458d23006e01bc5ce86c700fa00347368d270452113c737830d1a41022e0558d1d000a34940328003000e346c150800f19e6368402b801301163a6c03e8d27089e030c15f8d2f015a14dc5ef40ad800a34940038d1b079e20ec29d8d2c8157000c0038d1b0542003c6798da100ae01ec74d808b801e33cc00180171a521b2c0378d23000a34941e680aa80df00dc3ba4017800a34940328003000e346c150800f19e6368402b8013089601bc06182bf1a3a01ec74d86cb002d01be69780051a4a000c0078cf31b420f541e980ab1a5a1cbc16840179812153a002c0071a36005c694806300060a840078cf31b420012031c53f0a7a008469740178762000c0038d1b0542003c6798da1002635540768d2f00c6347415f80c30fc6005a031c0071a3601ec0078cf300060a846d0801780ae3c32003c017058634bc001808b1a5217bc15d8d1d00f60a740318da1001e33cc0378d1903da001c692800f19e6015c00a8b9d0dca00bc3b68144800f001c29b8fce800f34dc0038d2c8117005c00182bb1a3a01ec1618d2f053a36840078cf3011617b469683e11a4600dc5ce408b857634741608d211b42022c3958bec811701ec6d0800f19e6015c6c3406f806a09a41bd401780c6004c00b8d291cfa349c045806f1a49022e00b8d2900c6004c045406f80fa005c6948063000636840078cf300de008469782a50d722e7429b8035015901be0018da1001e33cc00980c3089a34bc0678710802f018c00182c70026005c69680c300de035c6928d3701d208d2037cd2d00de0f0c692406f8a6e003c67980030be2368469b8d2f08a217646938c4f0eaa1cc406882d31a3a099c706401780060ac469280170a6e152469782a5000f17bc0378da1001e33cc3ba802f000e00dc01a8c291a4634643aa852903da1cc410f82670599) (ReplayFast.packedGroup 6 0x1a9634b86a519c12f7607c818495d302747488ae896972d2c14b4bdb88ae32fa5ecc5630a6a14bc1d688a2807b00f430a46d78ac62c141d386d70a5a2f5e285812897a7323c01640419e9201041fd4bcb871607a2187c34902260c3a547c4cf199a2a3c6784b8f971e28aa5e2c4b9143d2efe2b38bbd897228825cccb99150d2ebe015801f043d02e605c856713ba0c7c46b4b9d89820f041b24b998ace138c5094b8f8ace28b25c6c19b1eb92a5e23d8a96971712fc46a4b3396660d1c1a089ba96f70b8430f4b778d5e0d9a5b1c6af0ac61f1c66780c2966727441a189b6965316ac2e78614962712fc4684af987ae061a56ec46108d2030a564c4b914352aee0dd83f486cb0fe41b28700952704cc5494ab989d62332554c3a909392a862ea83c30ab52a6675783669527047c0164a8f872204a2543c4e309c22d8a44bc7691bf503ee07d8896950b11f446f4a8181ee04da53dc415002d29e62e280e894df11643bb4a6d905e201252ac655155e1adc0f48e170a3a09224d7c34b16591786091830b111617840c449a582460c2c44585e102fd26861a18b2c933310542d04989813607424c1c24510c90cae1a78739065625060c58fbe845b08f411649378b8a1b4a489c50d1cd517662ec85db0185243e23988de920f066443749059a22058c6b8436d86da3e4a480c05317d123a60ec81ce83cf079c184472f835a05940778cbc8dd71cbc37546c98e5e1b22363c72f0d8d1b1639786c487531cbc1d441298e5e04a2087c72f021d0e36397838c82931cbc0a440fb8e5e03ea3b5c72f0ed5237e39788de84531cbc11440d78e5e035a461c72f1cf9001e3978006916b1cbc6ba48b38e5e2efa454c72f1625228e3978c76900b1cbc402486f8e5e2ca2435c72f1331219e3978bbc90b71cbc57c48598e5e26ba42bc72f150d210e3978a8e905f1cbc45148278e5e29ba40dc72f15011fce3978a7a8fdb1cbc4a046f58e5e1bd22bac72f0ae9189639786248fd31cbc3f447e38e5e3d2a3e6c72f1cdd0b5e39782d68f8f1cbc70a47698e5e1da23d2c72f1bb91e563978dde81871cbc061402d8e5e00b223cc72f08f11e463978dc48f1b16f46534629858e2f9a2fdc5bd12e5147e273838b06f6189c31485fb0a3d1e1e11e85a28bd717ac787477b8b7a026c14c46d38d8231fc2fa45eb8da61e1a217c5eb085d032612a80c9002d1dd664682890c9a1dd23bcc107196d1dd6207801517c613723b6c72f0d8a2ebc01647678ca60c9e39783268eab16c43504753833a29e23a7c72f025a2a12397c72f0d5a3ccc417474d99fe05c46b6473382c605846814731842a16ec546472f8e5e39dc417472f908620bc2648827063a1fb2386c70d06111cae098870d18d91ca672883628e2f16c42d147158b6a015a388c5b9121d1c36328849c8e13026c2de829a8c670bb4319470382622a8424e45b78b6e329a37bc5c30be51bce0a186f18c9a3232377c4fd0aca147a376c47519911bae32886c50dcb096c19e46e188ea371a36dc4e51db510f61a18345128d10ee32786450c9619442ae843b087908d672982348db3298c1a5895e8daf16e41d38fa88dab15fc6514423884617ca030c4cf00c11a7e28581ed0a5d1a6e34f869b0c2917c62f585f11b511b4e3948af28da313ac41946cf83721ec2366c6570cb22e5a365c07b00ee01f46a246c988f21272054c4e707163d52045c0a901151b1e34786530d8b120c240802c837f12e45124089807206fc04446bf86ee0e745c284188d7338dc71c835e8d6b362c6c0853f1aed1a9e7e5813d0a651a8e00b845116b91a0e1a2834112b918de2d8851504a6168a309c2550ef1163e27184e51311108e211858e8c0300fc16f45ff9262159c495405f89e22162021c05f008631e21d7c341126d011e02383ae8bdb144c20a85a88bc301145f4459f963623bc25e8b2e8b2336e42f68da48b1702f405881db17b915c61c78a9a8adf27dc2aac4b913d1154e12a8b848a9f191432785588447110c7d6843e81570b3c16f84cf083202ac111454b881e000a2a3c4cf1b8113e632b898289eb11642fc44f38b9e074a262c39d00b1130e228841687ab176c603410f95fe219a086c3d519d1042e261810f021a042c56e44c3920a230c08988e8895312a46bd85ed1b0912a62f885eb1afd0cc629983cf0a5d03fe07f833082530464094802c855f19b415741478cea051a252c66119d9116e2058bf487c3009c1f043db89d20f6a18bc4cf062d113e16e8bca889716dc55d44378b5a2a4a20fc5ab1859101660c8aa88807139445a440189d234d21f0c01b153109d6273827487b70d2463343b989c630fa063c4d7018d0ede357881a876311cc6f584d903590ea60278e28871b076473742c188c216cc2ea83c314a908e6160823886f7138c1c584b918e101a6095806886eb13844548fb886e704942678cb086df138c27c436d858e115c2fc436b8ce6130c3414369869e30721a8c3cb0ab50cfe35782e10b66160466943338cbe3c9a105c5b705ba082c55d43258d5e036a18bc1290746126a189c58319f50c3e32c8ec6860b0e4424b42d3878a19d4168c47309550b3e67884d105bd0b362de8f66857b0d2c35b42bb82262dda15cc2051c610ad61588bd90b962f6a158c5c50b8e2f5a157c5011e8909fe1a5808509d6373c13f42ad81fe)) (q (ReplayFast.packedGroup 6 0x1abc0e985c101e200241b283ff863631344ea436593e626e44f282d9068625544f7435189c213944b1404389c6139449040198032010c2b183511bee119c28e831d157222ea1a8c04300322e6c35785b517521af20adc6630ac610ec6fd830701de013c123876b0ab9010e021857307260e9400c85b310e208440ad85630d5e31a4056835104220cfc40d85b317ce19e433e8867060e1c04357833f0cc6158c26a801117c238841b242d993ca27cc12289b8838b37ec18380ef1a65010e5bb80190086181c0e28c4f123d0716021891d0caa1b7c39c892d123200d448f40438032010c0e2834b068a26ec35783ff05b20d9a0e2cb770ac600640218467038a0ffc1638df704020b6432a86df0dba0c8c31889bb06561662318c65504fe09e43188245142918c618e88fa87ff198c2b18dfb06160bbc21d83bf1525010e00c804306960d144dd83ff0c0f0bb416c8dfa8bfb02f412f856c87ff1abc2b186bb06c238e41ac8aa10de90b6616c85631c6e314c550856d0f8d079e17781e68087010c5bb405192221e42021c6b1003219542b182c7008608040778e3715421f1c2c5805107fe285413f89c887ff010c71b856315421f1c2c5863104020b1c32a86dd06461b9c3578b57069a076412185fd0a9e156c18383c508be041c26e83ff174a2e0457982751379014630388790a9e156c18383d7009e061c09b404385b2198c33c85631bf60c2c328864b0c8a193c177843b1ee60f141df854f1036010c3038051024e13541fd46b18d5e16d40e985d50b8200645d48655038a32e41ff46318ac612dc5648675078a3e6c2ae456d86b2315a1ffcb57185a27fa0e2c0190ac60ffc6fb846713720d2c4f380850caa1ba437e88c903be27b44a081c488cf1abc2da84630f1e074c63d839b010e0b842ea8f03088e007c04e43ff80320ffc4f989b913ce27a41a58467040215b22efc34b0caa1ba43a1824d93ce09342b6c90d13dd119e33185631bf610ec1e289ea849b080418589e713de041c12643ff8d5e00642da8ba913d909de1a5834514a507962678cf082230c6c08841098ac60d341ac83570d522b74233403f82260d2435b830f1c2e09da00cc537007e056c07882c10ae621c400c8387074a3d2414e821b1dea0794365810902220ffc2b6831b129d15b6275831b15890ffe27484e706362532088c111161e13ac4b1411189d2139c4b04109888214642f48108815b19d405641098ada1e4c2cf86550636277c48d881f13a62754042806500020ffc08481110d65167e48e89cf13d231dc4f3403f807e147418d84e512351476272891c807f00fc220c9b9063626da219c919069226da023c44113e500fe33e859f0b7e335c2cf803f008e133c1bcc5630082335c10e86550c620c6c48d89d3010a1a543748d3d0dfe1cb428e843307fa276423a8c9b1999011e2b188ad0caa1adc18d877113b6246c4e9838b010a02a424989d913ae115c0b5868f0cea0f1426488af166210ec1bc80468b3f00fc4f985938cfa1106409865519ae1adc3b8874b043a158c22089e9099e010448e89cf13de279c10280851a7901063588040888311042ef89691aa62582220c9cf13de279c1c582ba807f00fc2df85630b6a1abc0e985d50f1e0b842208b62829b05347ea444199a61f442a38a28807f27cc2b186af03a617043c782e108c6335c33c86550dbe1c1c2c98b07007e12dc2cf83c506c900fe66b86af03a617044f986550dbe1c1c2c98b07007e227c4a4403f99ae1abc0e985c113e6195436f87070b2627a435b8771007e0e1c15d89ce807f335c35781d30b8227cc32a85630dbe1c1c2c98b0708c619e401f844103760fec1fa83c509a9164e401808707fa164a66bc3470696246a669c31b13aa0c6c626835916ad2c1e33c89e9186615bc5834c33868e0d2c4a44b078b6a1abc0e985d50ac61e3c1708b63160e0e1c0f481070b162022583c65513e61b7c38385b50d5e074c2ea85630f1e0b845b185c108c62c1c01fc3fd007e164a583c441186a30cc2c5817e8b2700c42c98245160d333e4e3834b12552d2e0ce81ce92af2d2c14a49439286255a664c21108f1328e6f0834d0eb1326e26f81070316071a5edc2c717b508d66f5812503aa08d40e7490f8cc2243a649c8130b7f0c6c2df4c8795260c1a409c813139d31fe33386a898f324bc1a589ca98ef0214089800098e307a40898aaa98db30b45ab435186a2185252dc0bd06b2296a0d2c6c5034a137a634ce37199e08ca633c34b068e252a627c34506862462626c9df187f26dc79d89d0985b0d6437a4c299bf60c2c0938c24984f0c7446a4c258cc6158c21d83c71035308e1cb8c908887024c2214c1f8096013c0ea4abd874e324253ac349190d1d6622c87590bed297636284d892af29741a1834b157a00244ab4943868e0d041a48a750012250a60cc34b03d12da627084e316d130562d68b50981f27742b489e0977b06fc2b48bbc981b158c29880d50a12142c5494c0b8b76043a604c0bd180f02c41714c0591ae15a446d4c0397ea15a45fec4e114412fd62708a2497e302cc060846a97db1ae42984bd993f60d0c4df4aa980360eb45ec8563160a197c296864d0c8e19045544517823a1272159c25f0566145a5f3c5630fc6228c29640e58d5e03922e8c5d11ee92f8e27084e314152f7e25c84bf119d) (ReplayFast.packedGroup 6 0x2b8c6518aca8b2719ac15dc6550dbe37246f0834d0b8a195436e86c10eb22b1a01fc01117e2177c35285690d62178c2b182bb007e0d24619893485772ac447b8aaa807f00445f885df0d4a15a4358856310fe23dc590859312d6004432a86e90e86158c01f82bb04020e1c470870a90ff2c6c4b284b910f31954638803f070e08044708b2a8e531ca43c9c31b13c11ca66228ab48d4b004435289e08bc700442b186b10bc61924385cc0f0e1631122f1c0110d62178c0788a2f0e1715a45d645e380221ac42b18bf10bbe178c60786b30ad22292359c011145d178e2dd8aff0a0a178a358c6b10d661be600886791c8112d61e2867509691b2e35886b38ad62282358c0110cf21a9472044b59daa2c5425a84c9159d1a960088c448ccb138427289948c930f1457f85050cca02b2323c18901ea061a1b8c3710185178e119810d0ab502ae16f84490155177e22685e28b3f2f5455d4573874222f224cc39b088d0c162678499099e0c14094451788c6037a1ffc66b0cd22ce21bcc5630e610d960d384dc834700a400d88050c4a093c0d180c285b3084c0938cbc84df0bb444b8cb68023222c008424d8c7a10ea073c46905c201cc07340b988d22dea01ec2eb18d500662d9846318720e743c78e91088d0046008803d003216cc5bc83a11552011e32685171145006601e80110b66158c00c8247122e215c1088be70052210a00cc0470022002400c80b8848f193c17782f102131f8c43f40b997c60ffa02bc2a90c8e166201ec0110012015c00c85630d5e0d9401e85730c6202e207fc8d5063a27ba02bc057002200642b180090d5e03fc0848b990499087e5008567140504262da84630f1e329c40080bf1ca23b4207fc0190171015e00880ff00ad033622f84d107ed015e00880090032011c5cc8246808f004400480cc802319f42b1804700220e8445e8b790a16193c32685b30ac62c14643821b062e324a023c0110032011c2198df7199e09ec2b38c26808f158c00c80110d5e00f402186610cce19e432a86e70fb209bc348804705da37dc65b86bb0266047c7e0821f0ebe296c19b802b0dc20d5c08483a915ba0b843e38b9d0ced011e0238057099e16fa137c6550ac6006400886af007a010c34a8741171e130402b8df704de0c7446588d9006a2312137c9f305b227c44f785cb12a9015e023831b06f226da023c047137100f62da8463007a021a008c01100ae1abc3488019066609ba2c9c4b9164109ee48e834b1371004613d86490d5e00642b185930b66320c008859f06361be448d459f986626e22c9cccf0ace27141a5892884f719245cd86550dbe1c1c37387d90032015c2c9833f014616cc35785631906004413d831b0b7e274c48d89dd136e277c0428ebb13ae0c342648d4084f727cc4dc89f104f6167c32782f50d4d164e5cd80190caa1b9c35b86df0fb21d2c38385930636177c2b389db147e0bb413d45df93ba28f45098a21148a1aec1008d528b272e6c4f989b913d224742ef85928c931abc00c85630b6a118c3c788010c2a0b8422882228867335c219441d80962ba202bc67d00ad09be5df8bc480af1abc00c8563019a09bc2d98c830c92004619f85b30ac62a3410c821117ce00a4433870100ae191c347801110fe10741ef86a48c932e6c1ffc65507fe0c944f889f313ca2a544dc426f803203345cd8247049a09bc5c78649146a159c519464988f6379426c8bf708be12b2137c4c9171d0936137824c848f2ccc12340cd80321abc2b185b508c61e3c40080bf0e5100ee48f834b1375006600c803b019a18c609887030c0f0c1c2ebc3a30722206a192c32506860d04528432594c60d1c55240cd803200ec06683248b9b19d41e284c105a115ce2e681251cbe0752192c2351925033600c803b0b6a118c1cd8e2b11ca021c4a985630e020fd41928dfc80770334438857307260064078803b116206c41f087a50636240a2ccc5b312f1033633e80cc8363138c2708b0e81d72a5c23d808301d503360d8801900120d9401d88b1171a1abc06680c11e59033635785630f8e030c2cc85d708be1364321864d019a15622ccc6af0ac61f1c06185d7019a156a0d8c01900120d94357803b0cf2158c2da81d30f1e376c2ea87c70c0e015c07f859909aa004438081b10e15166631f85988c0f00241ff85e189c227a22ccc3c50b1612d2233c65109550ede6fd830b025a206a160c74f061109860ed84ac807700ec00c800906ca09842d982c10ae621c45b183931cbe065c599867d04c216cc1db86af0caa0d8c1a686e704850ede01d801900120d9413082c10b662d8c2b1857310e20e4c72f83b7032f08443d2874f032d0ede28285b3021a21c42b983a50d5e086c34f8e210ab5098600c800904c22ccc07f826f86022f6418e826e860326e41a189e484c3006401d830104c10d9605980b1016a0d6c11440ff8d5e03fa180c6af0012093407fce07134a17841b184c901fd093632a86e90e86093418e88cf04df23144658f3b11b109364f9824d13d1098601d80190012091e33e83ff13e627944f489e7139e27bc52a8301121901c640d874f060d00ee2b185b50032118c07880090d5e0edc0e9878f04c217042ea87c706ca329c3258e070076192c6fd858b183e091c0dc8070807719544f989b913ca0b641a18cb50c9209bc01d43658032))) (q (q (ReplayFast.packedGroup 6 0x164624487e88ae715dc47b44a38b0215ca056c577015912761a18c6687c300a41f044898a12308a21dc6550d99063603c818c86eb12e41ba4145828a168a037c5cb00dd01962758064818b1884062441b8b621222202c5ad15050f1e781840486f3210c1db430f8ef616545a04153978e2c8c0a94301868a24d216cc1311959076e33a864f03b6206a09fc2df083202fc09f8fbe84e7004462e4233840226a20edc3c70ac1043e347847b11bd04162708b1e81a30bbc54980d1103503ee2708b1c815717143d487d904e617d201fc4bf11dd004600880fb020a00fc1bc870a807f03ec08285bb0ac6141462a8f9d021e00fc055819d05ea0cf41428753192502ae2b180fb020a315432480ab13ae0d044fe41058156041401f80091665041607d80ab002204140ed834b0b3e1c9c359801101f6041405581db0696167c393856913e20c74602410581f6033c35880f10a0a02ac008856304661c9c6fd803b060e08443af8a5b022e2f9c3f1802d020a059434e83bf070a104454c886b00e60fd2119c0ab04660024180831d118a0d0c4654275914e17f40b28306846702ac07d80110ac608cc25186f904f60c74468426f92460d2c4df403b989e00ea119c0cf01e214142b183a116a2303434e821108f21b2454983bf070a106c2088a9919ba0fd20edc9cb0ad2271a088c5f10b2103ee00880fb13ea044407dc0110cf22ffc33c801101f608cc16c81db08761e4a0edc0ab002200fc6fb86cb03b631e40df8a25068a281c35d8cb704de0804083827514721cac50b42d9846600445204233802219e43c980fb015610ec331856b0ac624a41a2834b1402271434882ed05b20c1c1378117061e237c51540fb80221d6435940ab846615a405589f101f602ac4f584c9162a11ec4f640fb815608cc2b489f1093a02ac07d80f10cca08cc32a88c913ce203c0ef891d13d60f1433a80eb13d9127624e80ab1025106e282841b17da11442ad449d81f60e8411985690156195424e891d13e2232425f81df01e2203c4f340fb846615ac4f780ab81f6004433c8793015637dc34447598ad6309a2dfc4e115a902ae05580fb002219e43c940ab8b7e1a2421d80aa8e57143c1df838f090230aa344c2330ad603ec61345bf81f600445fc40fb81f61a2401f83730b7d1a2607d86890aae158c1d088e1170603c42828233019e127410884790d922a4c1df838507fa010c32a876a894708440f342bb81622e3207dc2330ac61a240788be301f600fc32a86dd0d8219ac18d89df13a60aec47b86490b8200244db87590946274215dc0f1057503ee34480cf0d6203ec70380aa8df302b447888f681f7141432f831d060e37ec10888d111a61a3c07d4689846615a45d68011063a301434484cf025632c2344c2330022158c2b4831d180a195460186e90e5a1cc4393859f145a1e543c889c71426100c1fe84d9146908ce00889f50e561be411980110cf21a243c9c31b1c811a2633c8bff0877048c33185631c0e0c2c21d86b1078a011402586888e5700443c986f904660044393c5630246381c185873105de0bc410c8be70d3a0d8c1b381d5056e1c9a37cc2330e561be40088bf90e5708cc44b80ab0e55225e1198df7007d1cae2b18233007e00445de8731145e1cac3c8c39d192230e428585090432219a395c4c90022272c2cf8563142e010404285dd1df2353a24ec1310e56127410c8cc88d6727d418e88da86ff0a2c7224105820a1e94187c02b06fe1e42119c01113ea0c7400888da83b70c3c4d6415b83b6061a055c03f0ac6056c06786b1015623dc11980ac815700fc0ad80cf0d621acc078856318aa14140558655060e37ec08b82110f4a1f8c1df8791070a0ff43b5c6e90e5a2494506840313811ac633185630d611ace0ad803f0ac6033c35988f7015a3094119c2c3046608446fd40cf8432033a0adc03f0cc6158c37c856b0ed619d41e28c2902b609341068213060e1e4408b88df0d1e28ca3b5c56b14551be601f80110d660f142b1824d0cea198c0ad8c29060e084c10681170ed61b1c51c46cb8022292a358c43b0d4b0efc40d459f925e15a4495430f8ad624ba13bc27712660d0c4a5403f8d96004460786a50d9600fc18786f90b3e2e0c4e9891b0d6226da37cc6f90d971b2c187855710ff0c6c4f5430f80220c3c38540938b7a111c21f80990126101c43f44b588f612d2187c30f002219e444b80f11c81225e352830f112e246c2b189d30d6226dc32489d68d6311643584897861e1be243fc82f11650c3e187887986923122187c0110e161b2c05586a50ad2158c18d8679123a15bc4f4831f10f20c3c464846d88da1b5e2648b148ccb12e425f88ec8b3f0e842b187d101e216e470584470dae167a055c011173602ac33280f10ad6263a251c34d09451ac628286550ac61ddc1c385311e7a080434e85e39d7e09fa088c56b13dd02ae332856909c213944c8403f8d6200fc00880f10e1500fe01f81110156177e49384eb141d044601f81110bbe253c273894c8bbf13a42758ac48223044401fc6b1007e02ac1d085df06360e0c56f45df87420e0c4f54593858e3d7a01fc6a50ad21ac42f180110ac62fc42ef803f128623dc2c98a59069625422c9c349068e24f201fc03f0cd600445f885df0d4a15a435886550ac60c6c4ef86df0dba3724360859311ee) (ReplayFast.packedGroup 6 0x24ee3358ad51f75191e56a8aae83c3078472443e990c6167c02c8fcd19260fa41f281890c8e04f242bc3490682257a2cfc86315aa0e84251805910ae24ec0f28c4513ce24744f889f30b3e11644d2493b8636079664981e513b123864708349068e24ea470ca570696253a0a2c2550289233e20d804d01d9088e2078143054e1794226822291831d74074826587fa17043b0417382e60b5c30c415f81ba057c059826490c71fa42f6c6bb0bd9215e2bb88e08bdb215c45e85ed10c60b0632785090a160b02431cac510af17b41c983788cf727a44df89fb006a288a2f6c6bb0cf2215c069cac7157637ec185865105ca191432782ef0fa6041c01d86550bda2e6c06980110cf619f42b588c110c627a45e589e690c71a543a08563069e30f43ea823d0b82229c2d185ab17fd034e08386550d6e1d2c3b8886313d2034c4f34863955e12dc32a831d162a12ac1de8117119e23344cb88d68fa70c2c6fb81330fa517b601d865510c628044f789c5125203fc34a834f1db632e408b8741065228fc51985c1047a17b2460c0110ac6087c4608a0695ab158c7e68010958f2b1c5184acb869e1f52563cdfb0cc6199c5638abb15960c2c0938b9b14a600ec62e80110d6203945fc4acb958e3c946fd4ac791a20c744f54abb957637ea562c53315831a742744abb8c9e0bc417787e30a661a7412384e89573173c577841f17ca12cc2ad47678d1a1d9a55bc4e1137d2ac646e84bb144d2aae3f684468d8f228c36348bd8b0222f23dac6630f69225e44b84aa95532c4c5184aa39262286404289cc9543236c22c88cc941b22cc1c78a0c953730040c04a97940632f254ac409018527e64de80e91395045e08b812700591cbe176833d0e3a1cba010c19f004125ae50389fb140225ac4fc4a8b8cd60c74467870311892a16091830b06ce07541bfc04b06fd0dee4fd837b13f12a0e1a28a5b9252248c28f89208b1f163c50389f5125e290446d8345097e296a36cc31d117519a6523866914490c0636c8343060129d67dd8a1c94c7269c2758b728d4b33c44c88ccc819f033c2bb86a504991eb632a87ac939309144aa492d939205b44964a5b8cd60c7462e856b11b528f627f8501147908de11b8fcf18bd232e4f2831d1195265e1c5899692c70d144b14a598422042229cc5ad046e14e434f4a5587420162529cac914610426451810894a3158c21b801081d719d41e280ea949709543c84a0d8b7a315c4598d07049e1fb454d47838cae1e0a303c4c108e6181c24d4a05877600b2501c41b009203b24ddc67f0f721dfc4d48e31176926b606b85a287771b141dd4135864e04d40164999864e266401649a58f521bda4cdc4fd0a8522962f98457114923062e788a78a1a2302115c23d031608aa3a3c657132d0596453874702c912662da846309311d1e05e8746872f0e5c0164995847e17d2450c5c10de5034e1c588a101a5119e33a84c1078a119c252499187222a4a4c7c6c509b525e60d08481082a137a472c4e111c922c65d088b11699239657a8afa890f194447243898dba07a41c4870f090d25862898135826a25822f2c0b3016a1792131c59d04c5096612c8960877710541c2437d86fa0eec15340dd81ba0a524b5c56b0a3d245e06b89168f131a343c4496985da206c09a8968835f195c0d745498a92168a4b4c64f12c2206a4b2c45b005925862068b4e92a313041c883f7877a0fda4a6c38b00c90fb634e8c3507da0f9c223494b83321f2e1ac87ca8fa737ec18585fd09821f4a4a2c3b7041a084c03847bd86861ef454e443d881a1f120f5c43d03d625fa4a0c45911f924f606080b505c524d646b88db119623741b488c892671a34286874e8c3f16ac30f474f958210ae542802c885310a42158d5e894b1a3428684a482ef05dc46e40d58a62035428585090e9d241618e89e6901713ac4d7417791b2202c46d4167920a05dc0b38cfe8a732f9407e8b8482e31ccc0b885388a77206c64345398a76342429c8d0a82e31ccc0b88163123f35ac29e8d68923300142d14917864e168a488c6ad06cd1d365d886848a7714ec66247338e661d32486c029003e04da287c7d3061513b6287855b16b60e12140c28109d924067a88f0e862305841888d0080a31934321805091f7171415148f7822236f46d385ef1b6d23b606080b51e69239632783849163091454548af81823aa2456c92d068a2812274c36706c6394415b8c06818b13a4062412f875a04bc6604047874e011a452c77f0f363d844a2899a818b031462e430f861e3d82310c4e10c41228631684908bf31164074836f0bf20a94738489f842a215a37cc5770df1225e55184ac90af16e46fd864f05e20bbc2998397075600b2386caf10e1a0eb43f9484389c62d12409c4e1156d203e092879302511fa610a8f8b1bf60e4c1d2881a8f270bcc1288791867a1c740b2476b89121e942c84759869e202a3a9c7e300b91cae2c08c388e1716e41cb8a9a8d931b343644709903637ea381c3431f7519262bb86488d9b1c0c1cc8378823b04bc08e88a28d9738e45f28c568d93312c09889010e050db61b687088cd319a47dd46898b8a09ac4058b490be518862718b668bfb191423383bd103517c62dd852f0c9e17c2187c201070e0c3a2f8c91710ad034632880d08b3f196c53a451f8972147a2cac68f0f11)) (q (ReplayFast.packedGroup 6 0xc0c083849f13d110c6218844113ba17344eb4441800e080429b8e310efe1ea427c821c8863147c4ea44039892246a10fc66108e62544647867503e60c5c016415f8af62ae20aec3fd047a169a069c01f082d01b61c58490808317046554007800e031433c887301fe1aec0698431092a37dc0f280c5000e19e443980d301fe12540af400780820314201806d000e24141ba86bb03ca37dc466406d880601042b58729043e31e2003c06d01a619e42018041018a147c0fb80070f561eec0ae41e594b60d144b5415d8d76031478e84bf02ba37dc3e988d082bb2a0c4fd406d8a3e100c394804110f2246c4ea8345069627444db815d13be13fc03684590b8a2d7c4ec84b313ad01b64ef851f13aa1ca422c89dd0b8601b41c381e48807100c218c88b01a5100e020887912360d2c44589b68573195452d8a2308063db403140418082034c10f82b888371acc6fb8b24857301040afc67901a6222c02180c50caa199c55786e71f7612fc3d481f7000e23346fb8a0a800f37ec17882ef0d760c2c07484f50b820b1c3d8829b052a057c0248be5000d07de3598df71449010615c837500821ca42b5851f03ee0dd422c80430caa2abc78384b70b8217146498431063627a44f5841b13e510c664989d513ae277c20dc4731e3212940ae863702960bda0fbc37500861ca422c856b0caa2abc35b86e91e0e12dc3a5872d0b821714220856b0a3e07dc18d8f9113d227ac1c3838283ef11646498655123627544eb89df0eee100c23983c51e321294286838707fa0c5c640814b03ee216417b404191161abc1ba804305721954374872d0082158c0088b29083e173c22b83fd114e10c44e08085124901061ba80430572147c55784b70af6010422084f10636106a278cc93123627544eb808508e60f1478c8c2f062e09340a5890e83871ea427881c286eb274c18d89e68573010c15c8267018a19e41ba830b11162ffc2c38dfb05de191432886670cf219543738c5d1f761ea43ec84b7097e163c6fb811714a60ef42588fc507f2115c33481c31441163e35981c98fde1fac0e488d686eb010c13386550b1e174418d882913e2209437387a90fb207241ba45d18086195437387a909f313e41bac88b0e510ae606282b90cf2161c5ff86550086034c3948aaf0dce12dc3d4804109f20c6c1ba841b13cd13e64e984590386277215cc0d30086163c55784b9096e195435b874b09f20c6c4f882b9137113e62c789d50ba2277c27c838719e227622e8c6af0b56036c4ec458f8ace2eb22c6caa5068a25220e4c5c70386078c5a487ac82df05d40b781c88aab02d437a44b58ad61ca220dc91d040a021469f40d38cf21aec069405f88ae017a0d2c01b03490fa6347871484b3144c12c40ed842a17c2054c659015101be336806e812b16c463280ed12ea02541f4882f0d46193c193819d193d057612a841b119e280c00d801f1982105c327815d193d105e00b86a3082d12ce1fe84b4893b1c6c2e08b6e843f19e406284950ace15ac00885630caa2a5c021858f16da17042e7821f125632e44f84495824e222c5ff444f942a147c511415f82be2c5a003c9991802191432782f10b4212cc0038b890ac2161c1fa442396da173c4ee43e984aa032419d8b6108a2241a1d7c5c50845049e1858dfb024e1ac21ccc1df03910dde33180e486eb272c4e385c713f104762d582e10d5e0aec44e87c701ae18e408e415f8092057a192c5070b5a169c2e88b84827f0b7c6668cf106ee04fa0b0c1610b1903e607c86a684ef09dc24e8349075d073632a86670fa9047620985a0818b07340628863023a1ebc1b98816823b047452a81cd864a19e42b781cd023b218c08e844f064a1ca44f989e715aa24ea0e6c325023a03144318ad500b200940e683870aaa0fa44f289e906820dd2192c11d018a218c56a866b06361bac4ef844f064a0e6439489d313a211641a788fa864b0c6c431868110c60c6c37580c5023a113c18e866b036a2b5433f87bf0f821b043a2872913a6207c41185f8823b03144318ad50cf204744af864709460c942ab837315510c960048325092a0c7c55784e3046a23aa24ac9df092a2ad2323c95f0cf215bc062811d0012218c4af83250362191a4afc0c5023a218c56a831b12be1ebc004831b0cd6195433f87b916662df44e9495f823a218c0628009063619ac56a894f93aa23065998fba823b01641d086eb0aaa2b5443186eb036204741928aae823b2b5443180c5039a1bac0d88059070e0fa4557811d068e29a21f4cab507d23c72375c05907420c6c37588630d011bae43181cd063619ac02c838715aa1bac33f44958f5e12521ccc5bb0cbe1a441cc482789c6337a1f4c3e9154d167e2dd8282892b24ec55343ad874a0e4c42d439980ba0e641d6849504a20a543eb8804892b209c01684951695113e438859f089d1bae4f083e913a5047602c81a116221bac644405d80ba04745b247af8aae0dcc3d7459f8b022db406f844d03250fa63df86c10f721d2446040c58b3e0fa44f4859f07d2218c56a8679123a273c1a481130ade031249dc6670cfe39e453c43e98b3e218c56a866b0636246c4ea893b07d21ca44a784b913be208c40f867f0f7e1b04344494f8cd60d2c7dd493b8b3e218c18d89d512362b5443889dd039a277c49d834b136e25f41a684b9157d) (q (ReplayFast.packedGroup 6 0x1d64080403b808600ec25c8a1c8077010c35e80d10cce00dc78e87bf01de28dc4d48c5d04021aec01d85bd057224dc51c40d1808614640f281e70846076c06841e580861af43338f1d0f7203bc62e86bd124e076c4d782ed196e292c4e141db924e0d144ff415f808627b2077c0430d7a199c62e80ef06362762077c879139d03463338a748087034419080370086200c0fa80ef1bee370449c86b3096e0402077c0370086151c649404381a20c843478667006e19e40ed804302be1aec65b8201009e079452981bf08f603bc2de822d141a08342b8834d10ce32bc49c40ef84020bb4331851901de3f0446f8c57069a32bc41f8a4483cb33dc33386571e3a26a43dc8a23198624b41c381e482bf1ca445b84b9131a040678e87bf0d821ee43cd86671352171413581dd047e17ca021c0d1006e14640af82ed00861aec65b82ff038a2ebc080811682bf057c0f3c4b9116d057e01b80d103b633dc0af41db81a200dc32b85b507d2157c64c81db09723c743dc87bf03ce0c6c48d89df02da0ae44db41e78972199c4f989a91f760bf44e741db8eea2d5a0afc1c9081e0d942d786671e3a31743dc88e119861bc41c38143044608c470440d184ee00dc068815f03b612146fb81f51b8207dc49c88cb096e1d620edc15f01a209dc01b865719ee076c119803b115a079c0df84b90b8a27ec65c892283cf199c4d4827104020e1c0f3423399ee199c01b865718ba1a5436e8741046616f40df89371f76288a119c4b90cf5076e06880370cf2103c5fd8a5306de0d3c4fe415f81a20c6c333865713a2246c272834518ba1b7c195868081a300dc22d866702be076c6fb80d103ea370449c8dfb096e08ca0edc03704ee076c16983010b7a0d441b889370f7e3c7453284b912c50dc6584896c86a32c2c1a2896e85a70d44333867906e1076e0af8037081e0ddc16981db041a29721bbc3510cce19e401d83718ade31720afc667006e324c0af8fbb0a8e27a213bc88b006e0fa41b8865704ee0c6c4e8891b136e277c175834f0db509de13b851d0cce00dc33c8c5d096e37042b74371806e09be357826e86df22846e541a584b62012001ca390a1a16bc0ed840f08b60f54001801504a600b40d285d90fda110a0f3c1e508b6079c6fd830b05de045a0f3c5890b7a079c58b80990a1d0b4e0ed845b0e1100362d78ba9081e2cf41b782d300190dbe7048b3d08ca390a169c04b06110ae62de82dd08c61272137c40f0b2a18ec26c423188ca17620f2c5bd03ca08b6176845d08ca20bc683837083cb15c404941e185da06b20edc099073e2cf20e4c40f0eea03220d6c25518b61a8c165882e82bf215c2c640db89ca259a021c77518b100de28c80db02be010c2b585670022284c01b8a16808714641b7800702be080406d8417008637dc3338a0b097219fc3dc877f0ede222c2908fbb0c5a07943bc848e82bf146406d8007035a15ac2b380111426057c50b41ad8a320dbc06d8417124237dc3338a0b1f760d2c4de415f8b9e15ec0af8aef083e1abc2d58617082631b474640db81b60044346856b0cf20dbc3318007035a0834109888b17fe1434358874f145d06b61b780db0ad600440d6848506ee07da0d6c0db0cfa0dbc021856b000e080432a81ab144a0e2c63c838883570ddc00840db86de001c10081db1bee036c0d6888b0d6611640d58938835b001c109820d04ce37dc333804311161acc0e4822d063a1b643f587ef068a078429d88cb096e144c35281ac845b199c48e88291192209425f81e08393199c32a86df0dba31746e486c1097e07242338b1281b70dbc0ed8df7008608c435980db045a09ec18e86d906962312118c66704620c7436c88c50696202c62e84b703862c4c16988d6846309ec3338c5d165a12dc25f81c311de0b4c47a40db86de37dc3338043000e080435785ab01b6057c118831d0db2235c46284fd069606ba118c40318ba06bc25f84fd11e9076e52d836f0086001c10081db045a0d2c118851f1116113c5128459035508c628f89be845b001c10084910861076e1b7800704de084c0ed82ed193e095465b80f715021da43c8832714f5076e1b7826f000e0834109888b008608040f2851f0b62199c33c86550dbe1b7462e81af1b921ce43608a5309f613f40ed837b069e08b461e41db8b62198c20d8b2101d224cc2e0823103b509be2c48a5b06de010c32a849507f613ec15c82ed196e0bfc083833d0316147c1378f17137d0ae6333836f0086001c100865500761ba42208def0e5a0e2c1bd81f7137e296c65c85c105710fee003836f175e34c4077868d008619e433182010a4206bc3be870f007637243df82ed196e0bfc78e81c5009e1e4462b856d096e294c193834d06ae11ec63f88df0b82161c48c85a90d3a104c4358a9900e60fea24ac37706dd00de2e78036878717541e18894882f241446641ad85da095464f84170e3a00a40d64491863a001c10084911bee1b6436888d88923001c1008b9b106637bc1c58a22888337bc1c589e8884732dc17f82ed0f21100e18082ff0e5d0dbe1ba84030ad60dbc0038c45111608721b7c4030ace004400386790ac63904211821c83c30d2c33f87bf0f821b043a280e909ea0dbc15281e0886320cc4f94403880613ac00382010caa10c41a4831b177637bc0d786b7096e0e1c1c5862f1c2e) (ReplayFast.packedGroup 6 0x6b20a2c5bb0a0e009412a8059028a0054467437b842a218a1b2c34f02f9098e4fb89b513c5086e10d8263197d0ace10b820f0059098e131860506c50ab61b2866509762c9a131c5b30436082212ec1f10559086e2d9821b0ff6134443b421b8d1a086c12e8603066509762d986af0c2d086e346865f0c19065e30f8a7e81a307bc0cb85b508c603447e082a90b02141c1594197832e307c7e041978b0207bc1bd843700a60e4c1318c4104ba2e7c56e8197043509762c086af04b9098e2c0837b086e07bc1be83ad1d1a098c30c437d83de1f94707437b80122b4a12ec1ef04ba3a3456985d30b56185a1bbc24515e61c7c4c2437189c22c9a1b7c82f0671005e64f864f002d0a9e32d83490db908b61ce8507055203c42dc82a7045a1d82079c65901e50db632f83c886cb199447c435d959e1324729416182c211521adc47909350d5635785b3194d0d462c38bff08490cae2548d831b1617bc6be41f583ea281203ac8a300e905fe0bf88090a590c1615a87d484e304e450c810b085100be244802f0481070e2dd81c282ff242c0bf424195fe00b410b85908387016458b415f8b76142c1078532803b151c5478475003a07cc0af405d874e017204ec09d0036012c2c8418f986a09c2030c5b30b022de40308b0517ad019e15787e1031e019c1da412f8caa070a023c12f008e2af20e1caaf0dce070a0c7c18f0fc209041aa43018a0e246217ec5011db9098e6ea859b04c62a22169c387086d0ae62838142852f143430485488517182c2c342858f620a5a13bc931068a2822138cc61031109b623080d78b56035c30a426b89ca24c211fc4e1174508ce2708ba084631384513422999fa186a111c113144d07f62708ada83cf159471a8e8e83cb22c45d181dd174107462b28176812f0e7c04b8b3c839710345a041b389fa1e0a0d5c68315860d244bf419d833a29841a18ac2833b0d1c1a08a7683071a3c2fd41778b8e3c1a0afceb301b9036e3f680da825b16ac4d641258d1a1d52080c0bd017e179a07dc4790609036e2d7840d071e10fa068c0970d85030e04d8cbb03ca0742048c003001a024435780c3150a036c00681ab0121030e04886af001a000c31886630a3200fc3c4871504ae004449c864b0cce12e40fe4091801a000c28c8091018615ac00880d10d65030e28c800d012219e4001863101b6048c5358e07024a03440ea864505de084c4a280c3051612dc529835f077a225a06dc00d000618c420b851f04ad03460918a6b150a381c09281d50d3a193c4a2828519f205da061c091001a000c31880c30d66105c49c851f01a227a2061c091001a000c28c8a6b1c0e049406d84c90ca219144a283bd0955024600680030c62146401f8bdf001a1464001803f0cce1acc2b5867f01221ee43df89390efe1b042d7812d04021494290838709f6045408088cb02be030c07d415f968210344a2410192960bfc080815f169e336c62b40fb801a000c3188a8b14d203ec4d0412d9bf60c2c096896906da0e3c1db40db801a199c109820d0402198c0018123122a2a1470381d50d2e1944322864f05e20a2c0e7835f1ca623a41ad81b318de060c162819901b626ea0ccc0830ed905de2d88213041a048c48a8e07128a075417881f5039e0a2c1dd81b306bd04960918c1f17d10476206838f0a261e1208ac4651c55036e2b083d90ab100fe0918a6b024232ec5f4400d800600342b380db007e158c44586af00220d9c5d6811d1571036e25a800d9926000c00681251bd61fda006c115001a000c4458bf31976041c39488b709c2079c333817701b62dc44eb846d13b905de3338f1d18ba2dc43dc82fd0c5a386a006cc930006003411a8115916e147c1ba400d992600344a9800281b73c743df87190f721dfc33384fd1c623e6460e85c70a86150459a8e950f9d024678e88990b8a1ee43df869d0d822292006c00d070e0242061cf1d0f7e1b041b78143069a1704314835e812322dc0f384e1110d00360018229001a036c111400d9926000c1148121044600340ea81cf012206740cc832702be05dc116835c801b088c0018121045216bc08a832702ee08b4061800d081a11140e5833903ea121a061c00306ae0d640618091155508b62d78409089a10fa114c0030012088e45b8667118107de72a836283eb0efc1be41e581ee04ea021c04307510696568813b09dd066e1f283eb1f2505de7d88e6b04b600b20afc5d90201048609089a2824f102441741018b5e39ac2d08b9f152903be2d7840f028603bc2ec82a681df103c0cd84dc81b716bc3578e1101b60d642aa83590b5e20bc06b8cd881b7039431e86af06c20ce417081990b5e1abc70880d719b208a2021c02b156500ee52f882e806f1f043a287bf0d821ee43a48b3b0bf100360d2885a800700ec33e80110ad600dc33c85190086036c0fb8bff0d66049c1008003090a004467b856b0cae31e41c4838714723234328800c81b700ec00880370086159c1f486af09e628d2021c03b0ad61ca401d8567006e00fe00886af09e62eb201dc037007603bc6fb87d1162603bc06d803b1bee24e401b87d10086199c33c89a904021aec6fd88cb0c9600fc1a78715063a05da06dc0370076010c333851901de37dc3e88423119609b401fc0db123a0d1401f8c5c81df010c0af831b007600dc3e88ade81a3))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc09d85e506021afc0ba87010bca038c0dd8c13192604e2063c045018e0f441f3811507420e741f186b9015a33ec0c1870103721794088817594922f7c47b8a468223011438085e503721ae408886b317be23da088ca4f065623dc088817511fe05f2088cab1022104e615a813901131ad40be8db31ace02246a8418387a2052c7ea417d9b2e36ec29f8dae8273286409b8459149d04de6cc853d1b61045606383e30052009c022833f01be05a44338acc818f031c0a58027099201140778de917d504362e385c5148904164f189f714120d0418240ef8052009c43340c7886e00a40228cfb03761c040dc80b501c6031c56685bb088e10642ab8afd192609c2063c0b1016610dc01480271f16206c12f830706be03dc7da409b877a197c253814b005a07cc2858330812f04e409b804f0d7501d634f88f080a7195c36f403588f62c5426480ea801f08047e6400b97c6014c078899300a6002c2a585c1001e024401a400b801e024403a800b006b00d40824075801e01d4357809100a603c406385c5013501d6007809100a6264c347836d020a00d42e0854b013617140e980c680a7014c005c5e119ee002c1338993001e025c3478599063601d204bc5b90bda0de41ce81490e161424205810d070901d667b800b04ce066c0fe8813069e085c17580ef13bd014e007809107fe014c0078091020a01d401a4053801e0244082831b19ee264c005826703361a3c38a8053129d01d667b8097132500d667b89930016099c0cd825b069e003c63f80750fb2026c39d8034812f1704472819f012d0036006887280a716d43578ddb191a0042007c23117c6003c02940ef848a050a007cbb7001e264c347898717ea002c122857d13261a3c4b985b90d2617845fe8a3d05d6170c71e817c80a7014c4c98cf70016099c0d28115033603ba08accf713261a3c4b9800b04ce0aec08a89030012068431982ed06ae16b417f8fb480a7264c3478cf70016099c029865f030606943568973079216b40048114834b002c1338cf715da066c0e1418393261a3c0298599034a2bb411f81830466085c4fb41838016091402981a505d2060c0a141a585d2264c34785990cbe002c3568973079216b45b48621048a050c1a781b080a7264c67b800b04ce014c54381cb0336096c1748cf71326002c1338a870336096c5db809b048a1a3c4c380c702860d3c08241438b8a1a4c194817d0e82189c3ef8de0813713845c9405393261a3c67b800b04ce014c4b98aed0336026c0a181c3001608cc1228693034a1e8c3a08c3d06e10696005826709c207920c1c34f06e1050e0298cf713261a3c4b98aed033e060c04bc1430c9a193c31c8641012e1d9a0c1c5c119ee264c347897315da002c133819b038601d44fb409b99ee264c347805312e6002c1338aed0336070c10282f90d261abc6ed809b0ac6060c646823283070ba41028f0f048a17ac3be82c70e7231d41b0409b932633dc347897315da1abc6ed889d0016099c0cd81c3013632341198225048a060a04dc9930d1e25cc57686af1bb6323467b89930d1e25cc3578aed113a002c133819b038608cc122809b0c2e2b9c0c1c21d1929026e67b89930016099c576819b038608cc2e08c1b06ed014e1188be3001608144c9826719ee1a4c0cd85af0b6a03bc174800f09fe091404d834d0f8605f4029873c813716d42d78593013503be27089fa8137002c10284ff06ee2bcc39180538af219c4472400f89c2288a005cbe3156e33dc007822b001618ec646400b881e002c379844d01362cf40cf868f0306005412980ef00a60e3c0d240ef8b7a09bc4ba80ee8307193c32085150b3622d43bd400f99ee2f8c55b802f0306003c048898084572adc0c18693045602441b8866f04660c3c0e1834f0482158c1c6818b1d861d043ef86a91bc217045b6823e861f2adc5f1895b19ed090667b8be3156e0c3c0c1809106e21a4c120430f89fe1cf439f874b0e4a0c3c787438d99ee2f8c4c48ab6845733dc5f18ab7005e060c34981cb020a0044333822b171619fc3dc873b0482256c12dc4e1168d0906761818b131108ae0c18cf717c62adc01781cb007e16fa10bc2b90b8201d20c1cab717c6060c4c941cb89c22e5a0e1c4e1169906963628a7d0059067e0cf84831791066e1448008830f17044cc415f841e085c363411589c2210a063c4e11729030e337834f130501d63378693069e1aa43ec873b187a08ac761405d8f4a218a009c80d0026141c00a825b07561db2017c05d039614a45a0820f042e227c0178cbb131203dc063807503363dea03ac05d1312072c2948b411f260fbc22485bb0336045403a886f03ae061a03ac9891e9a0e341af405d913e00bc2dd805d1976262407b80c3024201d2061ccbb131203dc04d85bb018606940af81a10385072e2448241197603dc4c4402f8136141c44f81cb157a310c0178afc8397141c3078cbb131203dc0e5877b00b2094c1cb41cb8a52072c159432595ca255a155c58105560c9421b43d98bca378c4ab43d59bc21f743608865195e265447d43058cde0d3c18243bb82621bb200cc58100310ede4b88113164d0ed6518831b13ad0eb66b68d6f00220ad21d3c8a319210e7e0688aea871319bc4324229845233f44ae437d8b8e19bc6e4870503c60c344cd41ad8a0e183c12a843d0aea) (ReplayFast.packedGroup 6 0x2824479852081af17a434e84e902b227dc02f8a43029e1aec1008b431492035c52680971461035e0ac814f00be1aec65b804f1f82315c1a689cd13ee19bc52185891bc200243ec813b04d626ba02fc159029e1fa406b869d0b6616e42d68a4f13ee273450c8a4d0b8a138c22c805f14121aec0048e8506c623b45518bef1532352a02fc2eb0686017c79740d782b2053c06d84e501ae002a06dc159029e1fa40a88a4f01b6108422c8161139a059c09d8aa303be0d2c3748e730dfa05ba0b3c159029e1fa40a88a4f01b611640b089cd06f200ac014801f07262f9c79e8a3114921e540bb83431412322451d41618cb2056406d8421029e1fa45138631074204ec5518cd503be3a1460b40db81b6196450c8a270fa228c206dc16102b2053c3f489cd14320d2c1a1813b14120de44a5800904b2036a0b0c15102c2158c2bb89f702b2293c0a78a490b8e19b450c86dd0faa1c64518830d14761e541578c8d149905860ac814f151a08641088a190ed6122417883790a7628c451d8307150237920a8c159029e1fa42c086af048e2a341838201043229644e6811b023e04ec51386591476178c1f48a1880bf188c02f4109869e171c5a1856503c60df43ec87a70e7617d41348c3c81ff17141ea40f582d2011602289f701c7024407f40d78c6204ea04bc50d0cea229c1e285db049a15745c88dfa808f17645bf404582ea01142448379008e00663578018808f05d40228169091230e41088379119204ec0ef80e313d60e7421b80f10bba001439983ad14a2058c15a8d04808b05a40ba817d13d61e5402280ad03060ab4023824713ee27c44a089f4808f05d40b489eb007a08440718731008a02b400288c90e6605840a8816701ae24f46f1804715c22e1400889f6808f05d44f58005007a084407188c90e660c1c10c8731008e046c00485ad17cd011e0ba816913d60014022803d015a084407188c90e66054402387310f2a060c0b0816701ae24f46f180f50cbe025c28384a102e227c206bc3070e621e540c1803d04220864357833f02121f1c0fb811b08c2035c04b416786aa30220a8c36713ee27c435785690d65038e39880e3060e1e5c3cc858b06bd038e398864f05e2091c0a887e30162038c29640f58f2a060c01e8219000a17f418381070326046c07a88c902760ab4398816703360e1c0cf825704f607a20cfc2ad14e23064593419b94a227da0c9c03d042200143f183f70f49060e2608c8482fb105c58c4175829e05a667d89ea808f002c46484e309ca011c0b484cd0d1505a600584e509c604ec58c8b370776053a023c8c90cf20c7c09d809101fe1b345568047154d025e35d8cb70ebe03dc04b4143848a050c76d414f9926098a0a6c2010bc504ee48e831d126104e626280c4822b0e1c5284111849e0d5c19d410d805e066a080c3a114a103560868ef8818f160c3a64089959e146c26d4073801a26c202fc24505d60d92022c03d03da1be47e7803d9872031467d8045139a00f445e805f07be037a02fccfb1872031401e80051f9a22f443885b3074a01144e68aeb1146017c1e58c4680bf0fe41e0880100be186416b814f1bd1017e30281930529011661c80c519f6286401e84a3144e139c32c88bd074a2bac4518fcd149a21c452484fb008a0d1c1a589e3058224c2022c5cb1d763b7451d834d048a086c76a81a9141100f661c80c519f628ec61c80c519f6286401e8557144e139c32c85310a16193c3268fcd149a293c02f8a490b86140402289cd09b6062c03980d504762ccc76f8a0880e70314298864f154624c42008dfb13c500f667d8c39018a3f345268a4f00be29242e18501008a273450c83870742289c32c8a3b007a24c45378a4e807b11ec0628fcd149a136c0c581a113ee00f4504405f99f630e4062865f0cea15cc14180ad05861a647b9847b1475011667d8c39018a3f3457f8f89188616ec1c383a507421f8c2828a49008a017c06e83e11475017e03f823d149a293c50c8a270fc2139c3d0872d08b210d2022c5bb188614140628a491f9a314414c82c7047a29345278a190fc2170c3cd87a908b217da002c045000a017c29a8f890112038a02fc04500be16ec063807301c71a743d88363056e0b8a063c169011303843d8405f87ce0f440028c470a5d011600288bd15d60f441d283e71f36228c0a5833f0e01001602f80050b66031c35c80ad008a197c451810919ea07bc1f183d1067e32fc3808089029a245a044c6af02020d8c72b87d680bf00142d980c7008a228c67a83e30411001608a852b0a4e0e4c1d0839d01c6031c35c80ad19f61f8c15987a5000a07bc2d184c900e60f8c1e8808900221ae4088805f02f902262d18e5f0d72022409bc1790959022615a8a49065a02246098419127a19b4005835f03aa0d3411487d48113022450c8137084e352429e8d42800b045406387e303de14ac29386b9015a04e416280048273031c08a87e30d7214ac29380ad03de00142ee8ae506bd045607180c7008a228c1d38c0b0a5a0454039846b127a1ec208ac04501c601cc06388a3181614b434e84c907e60f041de802d03de29b4274411180160cb4524894300221b9c3d4872906ea043407440e3818e011445180e30d9e14b2071c0c7008a1c0407180b5016606e435c80ad19f60f441ce83a107261f8c1f3852b0f4a)) (q (ReplayFast.packedGroup 6 0x11cc18b8069013e0e840198007098206c46fb813f035603ec0138a63039e25f4066823d03f6243c5e18bcd056a2552066c38101b9027e26081b11bd61f44034800700660e441d0838708e60c5c31288051166304411e880f1e322a6c2258bc3056a2ffc4d58a4c80d300cc1c883a108e60c5c034880503de37dc1104069839e0e4423983170982198403481f3005a04a40a581c3030901a62608069029604647ea83d1030101a63398deb098204fc1008391074211cc18b802d041a00340d586750ce629246f587d114c60e841c381b31785010e016857518c500ce6f584c10fa200cc130804300d222bc0eb40698066010c1488119098209841c883a108e60c5c6f581cf0fa204a42ba82510f26243c06e869d00d205e434383570f620b6c1458bfb11861872034cf9b047207fa021c39108e60c5c0e78661008619d40a381f3029600b2021c043098200cc1308391074237ac3e882fb052204ac034880f0c02161a034ce3b115e394464b87cd0509010e14884c1006604dc1d0812b08e6130401981190cc2073c02186450fa20fe4066812b074211cc18b822103de0464260803304c20e446f587d1059e0ec44078fb5013e2fc2019c4c107a2056c01983d1079e0f141d087d108e60f2c22f83911bd6073c3308069004e08340f881f303de19cc1d882df067a242406f85df020a0244519406988e60c5c5e940338fa237ac1e081d303ae11cc18b80fb07820f141d087d108e60c5c1e583cf072215d40b98deb000e0e1c133825101ba1a741b58069149221a40198bff1082059c52180ff13ed075e71d8e51192e1f3414941d387a2130458041cf89821a4434683831da206c4457863f08e638cc58a82d1153e0f3c1e88b6d06a1072e2d184c30b4d070e1e883e708fd06fe2c28516832f02cc05a846905c2065a0d8c6ad1bce16140d880fc83731f543738bb283631ab40d88de719a2160c79b834d06ce0b1c51585c703cd06c63568cd10b2e28b20d2c2391fa60d820cdc19b033f21fc4eb419b962637dc56441938ad629220c1ce8d05fe0a0204fc97d041638ec04f417d8a0e1c5c18085e5064905de357810b001104fe23a8e2f027d05d61a7889a82af055c46e8057000623520b7c15702d3237402b809111a9055e71188d080af2344189805702ae155c554415780ae23743338c9302ae0404410415780ae237432a837b0d9222ec0b688c480af237402b80c5040223345ef865519260dec10888c511a21be446b81570d5e091c0b083070236178c45d415781fa2a8447e405791ba2f7c00586550cce324c1bd80f1073a231446b8a5100ae19fc07e89350f760af460e88bb069a18cc46940fd806a27d407e872902ae293a07ec0fd11b5059e52780350e51055e2658a2e81fb00d418c89e0806b00d45278e23145d00d633c82f9006a24bc0ab84e511b637dc0df80911482218c6e18211043231e4433839314a22aba01ac2f9012229044318dc3006a1aca03ac0fd00e901b6273806c82c71ca45814161843229620aec1630621055e0ac86b3149d054622c8826829b0d3c0a1406580c60574032410f87263cf2085c5ab0cbe141c1cf889d055504261d48eb7053103fe377877f0f521df46e485c703c60a7c5d585f481d7042c00188be81b72cfc06240d78842001a061c4c1099e2342025cad90a5d0126024804b197902ae32f828e813720bc19b405f85362f3c04c8251005900d670382f10c9e1914325865114d608640918cb7048e13a434e817f039e075c0ab809b06ba12aa00fc159029e02ac00f8a4f0d5e198c44e8a3a803f017c52189f702b2053c00f89cd006a030c50483430212292451880eb1475030e35d8cb7009e3f0406b4035803e017c52180ab13ee05640a7813b006a282417686bb038a08045a180c3149100d64e6834b1486195c4fb832105d60424524826b1e5e32e45188a4d0b82229c28682971781007e02f8a430156195c4fb801f027600d4504827704d632e402985c10b8a171c39c8a4d149230f42868786806b007c02f8a4313ee05640a782ed0d7632dc10082131686292401a80c38b9a28c201ac9f7121a2a0464f833d0c4a293411e834d0b8a0e2200fc05f148627dc0ac814f0cc625140158029003e00d4504869105da1aec1008b43149210ac518403582b2053c4a2801f005600d45268199147500d64fb834f00be290c2f480ab0cde17146f087dd0da62ffc51d8035146102ae02f8a4313ee19bc0ac814f0cc61a6434e80ab0b6e04942de8a4f149a286406189450c6200a400f8a270716036c504834f1bc21f64518877f0dde3d8451d8a490d62043a06dc6bb050e035e6638a3a8187056434e814f0d3202ac2db8a4f0cc6049452685c50b7a286402f8a430cae27dc337813b09d632e450482ed0d7632dc365820104260834146828716863d7c2b6833d0f2229241a6835703522a0437080ff005a26442b183bf09d902ae02f8a430cae27dc0ac814f0cc627340558a4f0b6a039450c8a4d018604ec27580d71e62282206bc5b51432273434e8a430cae053435d40c3949a27340ac814f0d92289c06180091411030e79d89f681571a742f484e902b2053c4fb805f1486273406b8563015629342d78a190bd2161c28686bb0d960bfc62b834d018617045e08a30818727dc3378459054502ae34e866f09fe171405580c30efe) (q (ReplayFast.packedGroup 6 0xcc00141058d5e042a001ca3b0cce02440018a3313da238c18e89d900ae0dec48a86cd02521c9c4e189ff0e062872077c5631f11031e2e085c70295000e01980031475008e2e38cb88007000c01140338362131c514400381de000c01981b10d5a027c26681c50c8a0bb43f384e88067000c2be81050232000c0638e2303621ab40df8035099a002c5d386570cda1594019411981de28cc2ef888b0232031c01a8657141e28d422c81d0823315f4001c0031475041651980ef8fd2000c51d80ef0b061ab43a68685042218fc3228ca7060e16b40b284e881df000c07a8a3a80c716042d9872b08c60aa4078839d0a0e1074223400380c6000c4f68a33063a04a402b406380c6051c08c86790caa000c08289ed13fe059c4e18a3305d60c7443182190422050c02b8a3701de04d2031c0070402051c08c8655018e05ac0018a33124e270c08285df141e073403185c1047a09145c28a3682d704644ff414786f6000c5194119800628cc08c82ed02f5046621189ed10c60844100837b05da195449389c3063a32dc02b8791022e08f408c8063141d031e0638a33028e000c51d414783b61a440b589270d5a05f40a38366818f05ac0c0819306f608540d58345018e269a0d5c0c716b1064e0c9893f068a29ca0c9c343069625da0c0c92702fa32a40b5417d8696270a0bdc86306f6084413a416b924e0d244ec414f97ca3282075c565032501ae67186630cba01ac05240e1817e02d4136406b8c7601ac36b8663004e19740b440b78eae056a035c0b701c219740c08a4900d60b1c32f865d0cc603f406d837d0b8e332a070c65d00d6197c5ff40b78cba060432f8a4280d705ac0a7806b0f8e030405b8faa80d719840be80e100d60b7432f865d0cc608740d5817b037600344d881d501d630da0d5c14f02d605f407086350c761d941eb84aa82d705f407082dd0c6a18ec30883f107ba12c4035865f0cc6087432e800d02d626c461b414f85ba1974331858b029e18d431d8c8a816f02dc229869a82fb19740be8663029d05f632f866305ba0874163865d099205f40c089b115ae329427b8c7c8303197c331800c82fb13242578b010f8d05ce2e2879d0fb62dd40ee415d85e61b9209fc027018503d62bf8e3f03621aac2bf85b304961b546418179027e1d340a98161005205cc1bc816f0e6603d4492815d03be247c5164179804e05ba0b9c1f907a61fd2002c577000903e632f80f88027004c344415b80261b8a0abc0131c91052e6508a48828f1aec1468972828b3a64384820d10cd04fe356874d013e3372086c10d06c104de3bb8bdb04fd04a62c085b30036058454640ff807e2a12050c1d506fe028407f835e82331034116410d8d76060c62b401b803603ba082c9ed069e27fa07fccb71c7503ee1868dca81b700344fb40cd8446278a062c16713ee15a44f840a5876a27aa03ec31b123501e603e8133023e01e423b87a50e1101f61d0870d043208441ad807b803e030a03cc3a1177201de00f81688093116402c8fcd070e158c3c082651e0d009632c87c8804301240524013906a004c06688290636208a009c07700260fa4066865500f620e4416837b10c6058440e82010042018c3fe401380ee004c066807d00f6199c01280111e3a066c01a8839105220f4431821110da031437c830d0f160abc41d402580ee033441c882910c6141c2d6821104320c740b780ef10ce1f8c0fa40138026009441c807781220332012c7b9019a195403d802500ee0dec431820100f22174455814901b632344478063103200844bc87a481b721740668655001205b440c40798d220d5203bc0250fca033443a831b110100963dc873b019a01dc1bd80790ff2009442f40799116222203bc65f0e761c8403b88890d5e16cc44e888480ef033403c8863040201dc012884a80ef01dc03d834304f901e63fc807910922a7442f4013819a02440098838804b01e403d832e80270334048801304ce1ee406288b90bd21edc6e4837b01b6170407f89df10be05d4430802501f606b40a2848b021e0aca07fc0cd063620a207dc5dd01bf09540d6817c81b703ec00987b9018a1cec06d80de81f71ee406285071079037e066837b00f201ec4ef885f0aa60cbc43040db8f721d2439d87bb019a195403e80770ff20ee406f80db0692139435b40df805e037c5ae888c81b720542a9880680271ee43cd807d00f6327400940c58f363f5a009c83d00f2033404887b90e761bec03b80fb10aa141c0098863018a036c42488510ff20f6c42687ff021a214a009c8530f721d240098b3b109d004e28382b9002a0afc745810d002503ee3dc87490e4201f403b807b01f6208c07f820104fa0d2c1a187fd10560ee44168289106903fe066809110c620e207dc7b90e4201ec03b834704fa0804066809101f60c6c43e40fb8272033206fc02f1676220a01dc5b104aa00ea066c8451c4620c204fc4d30361023e0ab808f097a286a047c08f02ad009e0138319063a007c71189d680d313340d840338b8e06e2013c0271c4627aa013c159029d00764cf8027003a053a013c027041a0e0c1c88a930c0d009e1c183a307221fcc26081330bfa37ea00ec383004e19840728027072211cc18b829102320c9c01680270b620e446f581cf0fa2198412986370b4e072c209801d0cea0f62013c7d11bd6) (ReplayFast.packedGroup 6 0x1450c406f800a2a42033c0051461018e00289cc80c300144f14057800a27da022c005133900de002897080670014513401f800a007a015c005149900a60028076804f020c0014019805205845d7401585b621bc41781a70675004e37c81ed01590046001870b073a024a006c03f150a381c53586970ca2191460f87b4800f08bc0014005802200cc00284e50026003433380070caa19fc3dd82bd138100160028013801a066a002c0110cf20014003886304320844009839314a200344f5892513820c74366816f00162abc48a834313f9004e03888670276015a008c075001b001400380910cf2195400680e3138a37dc2648a1f097200440098563012e2ffc35785ab032e03fc1b1836701c224a41a682b70f8e05b45a9826115f2090a009c00d000a02440718df7143e12e478e87b913de19ac00389c50caa3eec0b68343125224545004011801a001404880e31bee287c25c8007138a27bc32a8011147e3c7479d87b9140205b40048928801b004c008800510c6084437c8237043200546fb801b0252132443387e3114600d42ee80d5077a2bdc1fe8019004e12e4511800d1441009e07d8d9a803319e42b789f1102227ca00ac011000e001433c805712720c7425f89b913e2011478e85cb0b021ee43df8dcb006a1e6c38c80668027001443182110cce086400386790caa004c0ac831d097e26e402285630cfe1ee40b6891d033227b2009c5070b5a00144318211043205bc00d812910ce1f8c0fa8002801b211c186806e800f0034002837b000e222c2b18011012e2fe2006c00506f602440718df7143e12e4003888b006a051401589ef0cd63a6400d883704ce19fc3df86c1002628fc2d8811d1422000c0c380e8800f00141bd8074800b00141338061006e0c6c33c801902c600341ba8459014a192400e810b0d0223f2002c00d00c6006401b831b13ba00142bb801509ca018433c81630cd606d432a8375136e10cc53782d304e500162bb8015036a01840038027006e0c6c4638679096e12e445b80a51c66001410f4063802a139401b831b003206d433c81630ad210cc0974061806e0c6c025800b0cf200640b180150caa003434080f1175a303c1b48c1d1eca274418687bf0f761c6415e8003055e26dc0e4898c803300540da806100320032030c027006e0c6c463819f0992003400a81b5000e222c7428581040219544db837500c2021409b8681022a353201bc00d002a06d40bc89cf006e26e403e806100c60cfc45b8375000e028c0898085015d01f601b89b9002a273c1a4866702f219e403e88b7022630843dc80a50992035c4f380f1018a15bc33f40d7836a108406b8085031e02be14e800080fb05e45aa8002806f00544e78349111603f401b837509d601f40808b83025e2eb203ec655002a273c1a4803706ea13ac36f87070dce1ea433c888b01fa02bc3b88e17036a001c10782010b7622dc08980a512f6092418187630df22794317867d01be0ebc4f940378cf2222c07e8015139e0d240da80f100962eb40628cf7025d005600a891d002a009c33c800d02f2273c412866706e6224c2b780330cfe3eec1a389b9111600bc07e803706e90056048831b004e231c03e811f002a19ac00688b7103e1a04019867f006e1ca44458177020a3132019c563002216b400180330205047e1b989da802b00540258374802b0c6c08f8027118e00341ba81390a0e00bc0908ef5002a000a08fc31b13be003445b8375005e002461f411989b2000a085c9dd06f6271a084cb6104aa16c42d282cb024d01a62da86af00d101ee5ff86b100f501ae035812481cb01ac072410380d6227207cc06b0919030e0358daa811301ac166408780d61f5a03dc06b11bd01e60358f7280d301ac350405d80d6194a025c0690006151c02580f101c601ec6e0404b809637041f580870816030c1cd8cc1011203e408f805d00f103e609f8dc08113161c1f48026810f1c44043858680970e6c2a387d1011206ec07c804b07e903e621c82de81133704061802700d611d41cd8cc10d1e1f44099811f0cee02242de8ca7072a04244b240898736330409981310a8e370424c80891bfe0fb41b3408987363304099811f074e1f446e0854701122ffc39980c281ef28c403ac0911455012e5ea82de8067000c01985ad0a0e01d42d18fcd086e0e4c0f7804b01ee22a4746835e81ef3f342d6850700ea168c0f7804b1862263a03ac0750d5e1ecc66d810b0206136203ac0750a0e16b40258fcd01ee086c3e281ef14b903de07c80f70217104c26e40f981f2040e0358fcd0c86194424184d70292057c20240f989b2104c07bcde306bd01d628385ad00963f3400a81ef0d8a3232019c4370726141c00185ad00963f3402880ad00660f341e8807503de1b1401680f90a9e263c72980f7060e06140bc40f980d61a3c2ce854d0206137a03ac4370006014401983d10a0e0f34056839319ca30545c2855100d6000c28385ad00961a3c03a80f90ca6206c0bc40f99f9a05240bc407580d6141c2d6804b1f9a1a3c03a8651090605240af818901f20aec0aa407580d6194c0f9881b0aea0bdc12e8bdc80a316b403a814e80673f34028824d0d1e02ac60a86ad14a610dc26d8e5300660c1c40481788067002c21b83930a0e0e1c7e6810701ee302c3d2813d03422ccc0f48a1a8007)))) (q (q (ReplayFast.packedGroup 6 0x4fa02dc88b0002030202ac03701263cc403b404b8f7a062c09c4041805608f40208102808719bc01a80430fa9009632d84e7004a03cc3ea87410e2617042e387c3020608f42868b850b5200141fe838b085e21ea01ac66f0dbe1f5439c85c10b8a00d461e40478066139c0384035805608f44894031831604fa00ac0cd0279004600b80ac801f003c1ac81290676095401580bf047a1f2c03080b106de0bcc32786510346005c048813507fa1d4c00280471121003e00782d506ae093c5e8400f802e222c35d8061001e1914327804b006a005400886910ca201e408c8005005602441fe8b5b08be158407080470061012e025800f00aa2f3c1b340558ca20cd4001404b801e194443781250231011e1a480ac806b02242de82f50ca215d402f809910de0a6409983350269004632782f305ea1d4a007c6bb001e222c07e400f80c200d40158017001e167c00280ad09fe196c00b809106920a9c37387250fb20154073400f80561714445865b002e024413381030a0219b40078047000a16ec02586f70bea115c1638295047a04441a48a790022025a025c5bb0cda17142b18aff18723e241d287e301ba047c11e83390fe21f82023c1030a0219b400785c502e603ac3a882af0dee17d402d82a101b2055a01ac6910b62095462d80870f3d008612a833b004204a412a8b61019211442d880471bc604c44ab402184aa0cdc064808d024e15d2007c7a90f4e1e6c6e480e68003009c00e800f05f2033400782f9012203ec32d804b006a0074007802105f2160419f803d012a0002025c073009500d63488069004303f40318035001e016401585c50041016617c80fb0122196c04d8201040a001402c8387015a29bc00380708137196c0254065815e044c04b4035801e007417c80cc8043003c32d82f901f6024437387d90dbe1c1c02e8021006a040a02ec62f05ca18ac07340358122003c32d82f901f61adc70b8303040a00d400240558cde015a01ac675021a10b437c40218122003c32d82f901f61adc70b86df0e0e1b9c3ec87a900aa0bf400280210606080413485f50ac600f2010c66d0a020b94073400f803a0184010805d001e024401981470cb2026a007c14700c60074030805d0206008401a809d001e00cc05680ab0cb20192055c05b0cda024400e8033015a015c32c8c21057a089c3ea878b0f520c542fa82c902b61d5c055875b18e611bc1d940ab89fa00140748071026208b2007c01d00c2008402e80350206027433680910066021405680570cb230843ea86dd0f161ea41a683530646315c11e800f059201942a185450a0602dc1d940658ac62ffc21b8fcd0a0e16b41c3839d04020194038400f8bea09e42b1800f17fd027609d81028137040c01580e11d7602ec17e405d80c21a44176805d0f2a02aa02ec69100c20bb407c8675021a0174288809b022e32da04dc06105da00740e2402181ca0184015801d0d5e04ac21d8021020619b42e5809101360d3462b823d028e0bf204dc091028e1f52010c6af02560bb400e809b0042035c0e2409b8af61abc17685b50f1e02e404e86bb0502026a095c6910665040608f800281831abc0fb404b8e6a04f200ec5570b9a267c00e84c101820b640a3899f0982030416c8091000a195c09782010d2a1bfc26082d9003a012c4cf81430bae0c24083812b020205a20a1c4c105b20074025899f08e62ee46598169020e04060488101015904be26080c105b2267c002810309fa11cc0a18387177204bc0b4414381221e0a097c99f0982030416c8091000a040c27e86570096007465981070d2a06bc37f85ff020304041cc40c1933e001432b804b003a04bc03986af018201c403185e3015903064cf801d00960302097c5cd133e007426084730206155c0028bff09fa04bc16c80910286051e031834b0159050e0028747070e125a097c99f000a195c039812f005214846f5870f01221b7209ec30305ce015a097c0ff004e03ea088c1030056038417e40c1803e08d40b440438b8e040a01dc01700c5009e08e8017001200ec0ae8195004e00b201dc115024e04d200bc13d1116030401d834d023a0444238801700560ff422f8b5b108e20bc08181250006009c321864d00863e042b0403b823a0ce43288002802f047412a8017067604bc01d413f821a000a09ec11d1311030608e81368167093c06082ed0166026a000c29d0202000209dc5c701f9033606680ac827304c409b400389b6000a09bc4dd000504d626f80028267101c0014131881e000a097c413000504a60d38002824f105400141258822000a08fc1a9000504760d08002822b1204001410d88f6000a085c68f0005034e35781968173118408540a385de380a04ec6af017101460288538812b027405140158b62095463286a3012a005406980dc81cf30ec7238de081af1abc1768dfb01ce043436583c3105d0246005804b01ad01f6048834f00f9020e17482e70105042e2ea81b6800b001452140c7800a031a066c0050199041600283b6820700145244101800a2a8a07fc005033903ee002822881c700140f540e1800a0ad206fc0050561035e002886881ab00145c340c5800a2cba057c00516d502b60028930812f00144c54093800a251a048c005164d0216002884081070014586407d800a2d3203bc00512fd01d60028a0880e3) (ReplayFast.packedGroup 5 0xa4008c00d14d6048c10c80a0800301d4007800100cd001e0038060801f001c030800f0fd20012007c033001e01c41c5806700b6011c008801502d212ec2498773021a1c4c3ae83fd02310056019800f00e20e2c02d8459053e040c033800700c213240a2847d16290046019800f00e20e2c02d8459053e040c02b866f008e001c0308267020e1de403a834f003e05a41858e99060e0804358852312b237bc15181c100720a94065400f801e1964019400f8022003c0488075015a005c02b400f802a0ff400380610146003c10981370252047c016838f037a02cc3f6401580b6005401085c10b8a04240154021800e01840078215000a084c100810b00b617a401080230056240407b810d020201ea011c50d03c1008608180eb107e24041a68c590055005600a80110122015c03a801780b60d141a78042802b02b4008c00700c200bc01f8028800f005403a80070692009a003c0170122196c37387a90046016c2f48031002209542d88025020a031c33787d5000e0d34032802108b23b2c30940258046005c04880248023005c048865b0d2a1cdc36e87250dce1f64011805b00560174008800f04020c0c08980328063005c048802301aa01140898025801e080404d4023804600040374023802a01d413382f90002029200ac0670cb6005c04883410dbe1ce4190801500fa00c4767401580b6005c04880150046024c03383410642196c02a8037005619bc1a78059004a010c0324023802e024432d805b004600ac2e2803a8047016c0898067002a005c02c8062802b196c1a080170122016c36f87390dce1f6400a8045014e03141a7802302ea30f46f08040802b005c048865b0682016c34a87370dd21d0c36f87390dce1f6417c80150402012c0388459009200140568203040e03340198085015201b406d808108de3b0c0ba85c9031901261a080170cb6016c2dd8049052a0a6406e82c7009a03bc0a840498cb6005c04883410dbe1ce411e87c3069a3b44086823d06820c8400b80910cb6016c2f480490222017c33a82bf0185017e11e8341002e024432d805b0bd215cc088404b802e0244025823d0062299a025c017015a0d0417c80170122196c34a8737002a08042de829900fe196c1a0801701221ba437e82f9019a00c40e3403b9972015a013c0ad002f009c00b800b0cb60be403a83410dbe029439c805700623b0a013c0270cb6016c01d802b00ea020c02b814d00c500ee01d800b020e196c03a806300ae239c3de403b8cb600ec005807500ae012c031403b8076196c17c805b0016026c0388201009201ca01dc2f901fe0d1c01d405b81fa019c02d8b5703b2)) (q (ReplayFast.packedGroup 4 0x27c65b86bb009e0014540833d121a1ab466e816f0afa388c4888141030602d42f28583032205c45164005823a32dc08d82ed0d760cf4702800500021aec0c18910800f00040d884cd013e15f407a87e70b0a034c44586450c821d340e280d1000e0d640968008800f22bc00380bd0de9001e00085850e9a222c00c87e7115e0f1c3218ec90269001600087e30b0610dc076800880030014000801d014900160008df70051000602b805b00020c84007800d01c6002c003800500a61ce459687d908760044081866f069e05d401a8c3d1bc2170411e802b0a1a16a41fe843b000a00340078063006602b44a68070800f0044081800d00020c84003800f00b617a40098577002a005c2e085c5005601447e68b85086e156c74683cd0796023c47b40178022040c00980a7002d0056067801b1bf61e94560810e8023016c2e3801e801b001c007805b002a00a40068e070022048400989690206037c00f4013802615dc01e401f8cda005e000800b001e018c0198057068619645654015801e001c00a8017005600041908007001e258401483790019005e00b8007001e007c0068e07024616e432789b302fd007e02d85c50b12000400585e909aa022c0108343048a007c00280f10bba33bc0884021801e01ba00fc3431391005e0078007002b) (q (ReplayFast.packedGroup 1 0x4356836300021ab42be81a51c46027c0a98007000a002408588af09d2000c09b878d00d6045420c400980021ab40ec81f6800b000417681b1099a) (ReplayFast.packedGroup 0 0x2000c04f81788007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32313 : (runProg 6 (evenMask 217) (s32313,get4 s32313 0) p32313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h47 h48 h54 h63 h64 h69 h80 h84 h91 h94 h96 h100 h110 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u111 := (R u47 Z2401 47)
  have u45 := (R u63 (R u48 (R u47 Z2404 47) 48) 63)
  have u43 := (R u63 (R u48 (R u47 Z2407 47) 48) 63)
  have u39 := (R u63 (R u48 (R u47 Z2409 47) 48) 63)
  have u15 := (R u63 (R u48 (R u47 Z2411 47) 48) 63)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32313 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4058,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R (R Z5109 u20 20) u84 84),Z864,Z864⟩,⟨(R (R Z1893 u39 39) u45 45),Z6004,(R (R Z1893 u39 39) u45 45),(R (R Z1893 u39 39) u45 45)⟩,Z2911⟩,⟨⟨Z262,(R Z4359 u91 91),Z262,Z262⟩,⟨Z1103,Z5264,Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R Z6304 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3114⟩,⟨⟨(R u65 Z428 65),(R Z4859 u43 43),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1302 28),Z5413,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u57 Z2518 57),(R Z6780 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3469⟩,⟨⟨(R Z594 u80 80),Z5002,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u65 Z1703 65),(R (R Z5753 u43 43) u45 45),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u100 Z2704 100),(R Z7472 u80 80),(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4126 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z914 u84 84),(R (R Z5152 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1924,Z6056,Z1924,Z1924⟩,(R u57 Z2933 57)⟩,⟨⟨(R Z296 u69 69),(R Z4610 u43 43),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1135 7),Z5307,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2217,Z6380,Z2217,Z2217⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨Z477,(R (R Z4910 u20 20) u84 84),Z477,Z477⟩,⟨Z1447,(R Z5468 u91 91),Z1447,Z1447⟩,⟨(R Z2582 u54 54),Z6892,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3528⟩,⟨⟨Z635,(R Z5031 u45 45),Z635,Z635⟩,⟨(R u100 Z1752 100),Z5784,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2766,Z7674,Z2766,Z2766⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4181 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1027,(R (R Z5180 u20 20) u84 84),Z1027,Z1027⟩,⟨(R Z1972 u110 110),Z6138,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z332 71),Z4747,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z5337,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2270 100),Z6476,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3335⟩,⟨⟨Z493,Z4931,Z493,Z493⟩,⟨(R u62 Z1507 62),(R Z5503 u91 91),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2634,Z6967,Z2634,Z2634⟩,Z3596⟩,⟨⟨Z669,(R (R (R Z5064 u20 20) u43 43) u84 84),Z669,Z669⟩,⟨(R u100 Z1796 100),(R Z5825 u45 45),(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2825,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4259,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1073 u69 69),Z5206,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u100 Z2062 100),Z6228,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z366 71),Z4780,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1228 96),(R Z5384 u43 43),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6636,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3388⟩,⟨⟨(R u28 Z552 28),(R Z4955 u91 91),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R Z5709 u45 45),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2665,Z7147,Z2665,Z2665⟩,Z3671⟩,⟨⟨(R u48 Z773 48),(R (R Z5085 u20 20) u84 84),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u100 Z1856 100),Z5926,(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2874,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4082,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z885 u20 20),(R (R Z5113 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1900,Z6024,Z1900,Z1900⟩,Z2916⟩,⟨⟨Z269,Z4411,Z269,Z269⟩,⟨Z1112,Z5273,Z1112,Z1112⟩,⟨Z2149,(R Z6324 u80 80),Z2149,Z2149⟩,(R Z3121 u92 92)⟩,⟨⟨Z447,(R Z4877 u45 45),Z447,Z447⟩,⟨(R Z1339 u94 94),(R Z5427 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 Z2541 121),Z6811,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3491⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z5009,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1717,(R Z5762 u45 45),Z1717,Z1717⟩,⟨Z2719,(R Z7485 u80 80),Z2719,Z2719⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4131 u20 20) u84 84) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),(R (R (R (R Z5157 u20 20) u43 43) u45 45) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1931,Z6080,Z1931,Z1931⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z305 7),(R Z4638 u45 45),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R Z5317 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2235,Z6404,Z2235,Z2235⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z481,(R (R Z4915 u20 20) u84 84),Z481,Z481⟩,⟨(R Z1469 u61 61),(R (R (R Z5473 u43 43) u45 45) u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2602,Z6896,Z2602,Z2602⟩,Z3534⟩,⟨⟨Z644,Z5042,Z644,Z644⟩,⟨Z1756,(R (R Z5792 u43 43) u45 45),Z1756,Z1756⟩,⟨Z2771,Z7729,Z2771,Z2771⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4191,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1046,(R (R Z5185 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u71 Z2007 71),Z6150,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4753 u20 20) u84 84) u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1198,Z5367,Z1198,Z1198⟩,⟨(R u100 Z2277 100),Z6516,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3352⟩,⟨⟨(R (R Z519 u15 15) u43 43),(R Z4937 u91 91),(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨(R u62 Z1519 62),Z5547,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2646,Z7021,Z2646,Z2646⟩,Z3620⟩,⟨⟨Z678,(R (R Z5069 u20 20) u84 84),Z678,Z678⟩,⟨Z1817,(R Z5830 u45 45),Z1817,Z1817⟩,(R u63 Z2834 63),Z3874⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4289,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1077,(R (R Z5214 u45 45) u91 91),Z1077,Z1077⟩,⟨(R u100 Z2075 100),Z6244,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u57 Z3020 57)⟩,⟨⟨Z387,Z4797,Z387,Z387⟩,⟨(R u57 Z1242 57),(R Z5392 u45 45),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2367 62),Z6682,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3427⟩,⟨⟨Z557,(R Z4960 u91 91),Z557,Z557⟩,⟨Z1659,Z5714,Z1659,Z1659⟩,⟨Z2671,(R Z7189 u80 80),Z2671,Z2671⟩,Z3677⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5092 u20 20) u84 84) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1860 100),Z5956,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2878,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4102,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,(R (R Z5142 u20 20) u84 84),Z899,Z899⟩,⟨Z1908,Z6034,Z1908,Z1908⟩,Z2923⟩,⟨⟨Z288,Z4566,Z288,Z288⟩,⟨Z1121,(R Z5283 u43 43),Z1121,Z1121⟩,⟨Z2161,(R Z6342 u80 80),Z2161,Z2161⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z458,Z4890,Z458,Z458⟩,⟨(R u28 Z1349 28),(R (R Z5456 u45 45) u91 91),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u121 Z2548 121),Z6879,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3503⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z5016,(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨(R u100 Z1740 100),Z5774,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7612,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4155 u20 20) u43 43) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R (R (R Z5163 u20 20) u43 43) u84 84),Z943,Z943⟩,⟨(R Z1948 u54 54),Z6100,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z320 71),Z4683,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R Z5322 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2239,Z6424,Z2239,Z2239⟩,Z3318⟩,⟨⟨Z485,(R (R Z4919 u20 20) u84 84),Z485,Z485⟩,⟨Z1484,(R (R Z5482 u45 45) u91 91),Z1484,Z1484⟩,⟨Z2610,Z6919,Z2610,Z2610⟩,Z3550⟩,⟨⟨(R Z650 u69 69),Z5047,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1765,(R Z5804 u43 43),Z1765,Z1765⟩,⟨(R u126 Z2807 126),Z7826,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4215,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1054,(R Z5193 u91 91),Z1054,Z1054⟩,⟨(R u71 Z2019 71),Z6180,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4759 u20 20) u43 43) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5373 u43 43),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2284,Z6584,Z2284,Z2284⟩,Z3359⟩,⟨⟨(R Z540 u91 91),(R Z4943 u43 43),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u63 Z1568 63),(R Z5557 u43 43),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2656,Z7036,Z2656,Z2656⟩,Z3645⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5074 u20 20) u84 84),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u100 Z1848 100),Z5857,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2854,Z3878⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4299,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1084,(R Z5220 u91 91),Z1084,Z1084⟩,⟨(R u57 Z2093 57),Z6264,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u1 Z404 1),(R (R Z4805 u45 45) u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1271 121),Z5403,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 (R u47 Z2459 47) 48),Z6712,(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,Z3443⟩,⟨⟨(R u28 Z563 28),(R Z4964 u91 91),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u1 Z1677 1),(R Z5728 u45 45),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7288,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3710⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1864 100),Z5968,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2897,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4111,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z910,(R (R Z5146 u20 20) u84 84),Z910,Z910⟩,⟨(R Z1920 u69 69),(R Z6044 u80 80),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2927⟩,⟨⟨Z292,Z4582,Z292,Z292⟩,⟨(R Z1127 u94 94),Z5298,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2185 u110 110),Z6358,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u126 Z3197 126)⟩,⟨⟨Z470,(R (R Z4904 u20 20) u84 84),Z470,Z470⟩,⟨(R u28 Z1397 28),(R Z5462 u91 91),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2560,Z6887,Z2560,Z2560⟩,Z3519⟩,⟨⟨Z628,(R (R Z5021 u43 43) u45 45),Z628,Z628⟩,⟨Z1746,Z5779,Z1746,Z1746⟩,⟨Z2755,Z7626,Z2755,Z2755⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4167 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5169 u20 20) u45 45) u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1954,Z6118,Z1954,Z1954⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z328 71),Z4715,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R Z5332 u45 45),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u48 Z2254 48),Z6452,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3322⟩,⟨⟨Z489,Z4926,Z489,Z489⟩,⟨(R Z1496 u94 94),(R Z5494 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2619,Z6947,Z2619,Z2619⟩,Z3589⟩,⟨⟨Z654,(R (R (R Z5058 u20 20) u84 84) u91 91),Z654,Z654⟩,⟨(R (R Z1791 u39 39) u43 43),(R Z5811 u43 43),(R (R Z1791 u39 39) u43 43),(R (R Z1791 u39 39) u43 43)⟩,⟨(R u126 Z2815 126),Z7845,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4238,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1064,(R Z5199 u43 43),Z1064,Z1064⟩,⟨(R u48 Z2044 48),Z6200,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z344 7),(R (R Z4764 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1217 96),Z5378,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6610,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3382⟩,⟨⟨Z546,Z4948,Z546,Z546⟩,⟨(R u96 Z1582 96),(R Z5564 u45 45),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2661,Z7089,Z2661,Z2661⟩,Z3661⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5080 u20 20) u45 45) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1852 100),Z5866,(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2863,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4330 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1098 u54 54),Z5258,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u121 Z2119 121),Z6288,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3071⟩,⟨⟨(R u65 Z421 65),(R Z4811 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,Z5408,Z1288,Z1288⟩,⟨(R (R u48 Z2480 48) u64 64),Z6744,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3451⟩,⟨⟨Z574,Z4973,Z574,Z574⟩,⟨(R u65 Z1694 65),Z5741,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2697,(R Z7428 u80 80),Z2697,Z2697⟩,Z3762⟩,⟨⟨(R u65 Z853 65),(R (R Z5104 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1869 100),Z5978,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R (R Z2904 u54 54) u64 64),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4059,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,(R (R Z5110 u20 20) u84 84),Z873,Z873⟩,⟨(R (R Z1895 u39 39) u45 45),Z6008,(R (R Z1895 u39 39) u45 45),(R (R Z1895 u39 39) u45 45)⟩,Z2912⟩,⟨⟨Z265,Z4379,Z265,Z265⟩,⟨Z1105,Z5266,Z1105,Z1105⟩,⟨(R u121 Z2128 121),(R Z6308 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3118⟩,⟨⟨(R u65 Z430 65),Z4862,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1313,Z5415,Z1313,Z1313⟩,⟨(R u57 Z2521 57),(R Z6791 u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3470⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z5006,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u65 Z1704 65),(R Z5755 u43 43),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u100 Z2706 100),(R Z7481 u80 80),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4127 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z915,(R (R Z5153 u20 20) u84 84),Z915,Z915⟩,⟨Z1925,Z6066,Z1925,Z1925⟩,(R u57 Z2935 57)⟩,⟨⟨(R Z297 u69 69),(R Z4630 u45 45),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1137 7),Z5308,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2223,Z6382,Z2223,Z2223⟩,(R u63 (R u47 Z3228 47) 63)⟩,⟨⟨Z478,(R (R Z4911 u20 20) u84 84),Z478,Z478⟩,⟨Z1455,(R Z5469 u91 91),Z1455,Z1455⟩,⟨(R Z2585 u54 54),Z6893,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3530⟩,⟨⟨Z637,(R Z5032 u45 45),Z637,Z637⟩,⟨(R u100 Z1753 100),Z5786,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2767,Z7676,Z2767,Z2767⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4182 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1030,(R (R Z5181 u20 20) u84 84),Z1030,Z1030⟩,⟨(R Z1974 u110 110),Z6142,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4749,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1174 71),Z5338,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2271,Z6492,Z2271,Z2271⟩,Z3337⟩,⟨⟨(R Z514 u15 15),Z4932,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u62 Z1509 62),(R Z5504 u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2635,Z6970,Z2635,Z2635⟩,Z3609⟩,⟨⟨Z675,(R (R (R Z5065 u20 20) u45 45) u84 84),Z675,Z675⟩,⟨(R u100 Z1797 100),(R Z5826 u45 45),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2826,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4274,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u69 69),(R Z5208 u91 91),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u100 Z2068 100),Z6232,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z367 71),(R Z4790 u43 43),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1231 u84 84),(R Z5386 u43 43),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6652,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3390⟩,⟨⟨(R u28 Z554 28),(R Z4956 u91 91),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),Z5711,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96)⟩,⟨Z2666,Z7154,Z2666,Z2666⟩,Z3672⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z5086 u20 20) u84 84),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u100 Z1857 100),Z5934,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R Z2875 u127 127),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4086 u43 43),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),(R (R Z5138 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1902,Z6028,Z1902,Z1902⟩,Z2917⟩,⟨⟨Z270,Z4531,Z270,Z270⟩,⟨Z1114,Z5275,Z1114,Z1114⟩,⟨Z2151,(R Z6328 u80 80),Z2151,Z2151⟩,(R Z3123 u92 92)⟩,⟨⟨Z452,(R Z4879 u45 45),Z452,Z452⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5428 u91 91),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u121 Z2542 121),Z6817,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3498⟩,⟨⟨Z599,Z5010,Z599,Z599⟩,⟨Z1729,(R Z5764 u45 45),Z1729,Z1729⟩,⟨Z2735,(R Z7488 u80 80),Z2735,Z2735⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4135 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5159 u20 20) u43 43) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1937,Z6082,Z1937,Z1937⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z309 7),(R Z4639 u45 45),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R (R Z5318 u43 43) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2236 u111 111),Z6408,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u126 Z3301 126)⟩,⟨⟨Z482,(R (R Z4916 u20 20) u84 84),Z482,Z482⟩,⟨(R Z1470 u61 61),(R (R Z5476 u43 43) u91 91),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2605,Z6897,Z2605,Z2605⟩,Z3545⟩,⟨⟨(R Z646 u69 69),Z5043,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1757,(R (R Z5793 u43 43) u45 45),Z1757,Z1757⟩,⟨(R u126 Z2800 126),Z7821,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4195 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,(R (R Z5187 u20 20) u84 84),Z1049,Z1049⟩,⟨(R u71 Z2010 71),Z6168,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z4754 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5368,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2278,Z6532,Z2278,Z2278⟩,Z3353⟩,⟨⟨Z523,Z4938,Z523,Z523⟩,⟨(R u62 Z1520 62),Z5548,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2649,Z7030,Z2649,Z2649⟩,Z3633⟩,⟨⟨Z683,(R (R Z5070 u20 20) u84 84),Z683,Z683⟩,⟨(R u100 Z1845 100),(R Z5832 u45 45),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u63 Z2836 63),Z3875⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4290,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1078,(R Z5216 u91 91),Z1078,Z1078⟩,⟨(R Z2080 u112 112),Z6248,(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u1 Z389 1),(R Z4802 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R Z5393 u45 45),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2368 62),Z6684,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3428⟩,⟨⟨(R u28 Z558 28),(R Z4961 u91 91),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u1 Z1663 1),Z5715,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,(R Z7195 u80 80),Z2677,Z2677⟩,Z3679⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5093 u20 20) u43 43) u84 84) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1861 100),Z5958,(R u100 Z1861 100),(R u100 Z1861 100)⟩,Z2884,(R (R Z3977 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4106,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,(R (R Z5143 u20 20) u84 84),Z907,Z907⟩,⟨Z1911,Z6036,Z1911,Z1911⟩,Z2924⟩,⟨⟨Z289,Z4574,Z289,Z289⟩,⟨(R Z1123 u94 94),(R Z5287 u45 45),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2162,(R Z6348 u80 80),Z2162,Z2162⟩,(R u62 Z3193 62)⟩,⟨⟨Z459,Z4892,Z459,Z459⟩,⟨(R u28 Z1351 28),(R Z5458 u91 91),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u121 Z2550 121),Z6884,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3505⟩,⟨⟨(R (R Z623 u15 15) u45 45),Z5017,(R (R Z623 u15 15) u45 45),(R (R Z623 u15 15) u45 45)⟩,⟨(R u100 Z1741 100),Z5775,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7621,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4158 u20 20) u45 45) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5166 u20 20) u45 45) u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1949 u54 54),Z6108,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z321 71),Z4711,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z5323 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2240 u111 111),Z6428,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3319⟩,⟨⟨Z486,Z4921,Z486,Z486⟩,⟨Z1487,(R (R Z5484 u45 45) u91 91),Z1487,Z1487⟩,⟨Z2611,Z6925,Z2611,Z2611⟩,Z3564⟩,⟨⟨(R Z651 u69 69),Z5051,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R (R Z1787 u36 36) u39 39) u43 43),(R Z5805 u43 43),(R (R (R Z1787 u36 36) u39 39) u43 43),(R (R (R Z1787 u36 36) u39 39) u43 43)⟩,⟨(R u126 Z2809 126),Z7832,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4223 u45 45),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1056,Z5194,Z1056,Z1056⟩,⟨(R u71 Z2022 71),Z6184,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4760 u20 20) u45 45) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5374 u45 45),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u100 Z2288 100),Z6596,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3372⟩,⟨⟨(R Z543 u91 91),(R Z4944 u45 45),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u63 Z1571 63),(R Z5561 u45 45),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2657,(R Z7038 u80 80),Z2657,Z2657⟩,Z3647⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5077 u20 20) u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u100 Z1849 100),Z5858,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2855,Z3879⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4302,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1087,(R Z5227 u45 45),Z1087,Z1087⟩,⟨(R u121 Z2112 121),Z6268,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u1 Z405 1),(R Z4807 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1279 121),Z5404,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 (R u47 Z2461 47) 48),Z6713,(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,Z3445⟩,⟨⟨Z564,Z4969,Z564,Z564⟩,⟨(R u1 Z1678 1),(R Z5730 u45 45),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2693,(R Z7399 u80 80),Z2693,Z2693⟩,Z3712⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5098 u20 20) u84 84) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1865 100),(R Z5970 u80 80),(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R (R Z2899 u54 54) u64 64),(R Z3990 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4114,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z911 u84 84),(R (R (R Z5148 u20 20) u43 43) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1921 u69 69),Z6048,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2928⟩,⟨⟨Z293,(R (R Z4590 u43 43) u45 45),Z293,Z293⟩,⟨(R Z1128 u94 94),Z5299,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2186,Z6360,Z2186,Z2186⟩,(R u126 Z3200 126)⟩,⟨⟨Z472,(R (R Z4905 u20 20) u84 84),Z472,Z472⟩,⟨(R u28 Z1398 28),(R (R Z5464 u43 43) u91 91),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2563,Z6888,Z2563,Z2563⟩,Z3521⟩,⟨⟨Z629,(R Z5025 u43 43),Z629,Z629⟩,⟨(R u100 Z1749 100),Z5780,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2758,Z7629,Z2758,Z2758⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4171 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z969 u91 91),(R (R (R Z5170 u20 20) u45 45) u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1957,Z6124,Z1957,Z1957⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z329 71),(R (R Z4733 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),Z5334,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u48 Z2255 48),Z6460,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3325⟩,⟨⟨Z490,Z4927,Z490,Z490⟩,⟨(R Z1497 u94 94),(R Z5495 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2620,Z6953,Z2620,Z2620⟩,Z3591⟩,⟨⟨Z656,(R (R Z5059 u20 20) u84 84),Z656,Z656⟩,⟨(R u100 Z1792 100),(R Z5812 u43 43),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u126 Z2816 126),Z7848,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4239,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1067,Z5202,Z1067,Z1067⟩,⟨(R (R Z2053 u36 36) u39 39),Z6208,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z361 71),(R (R Z4765 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1222 96),Z5379,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6622,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3384⟩,⟨⟨Z548,Z4949,Z548,Z548⟩,⟨(R (R Z1605 u91 91) u127 127),Z5575,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2662,Z7103,Z2662,Z2662⟩,Z3663⟩,⟨⟨(R u71 Z748 71),(R (R Z5082 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1853 100),Z5869,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2864,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4346 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1100 u54 54),(R Z5260 u45 45),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u121 Z2121 121),Z6292,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u28 Z3080 28)⟩,⟨⟨(R u65 Z422 65),Z4815,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1291 28),Z5409,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2507,(R Z6749 u80 80),Z2507,Z2507⟩,Z3452⟩,⟨⟨Z581,Z4975,Z581,Z581⟩,⟨(R u65 Z1695 65),Z5745,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u100 Z2698 100),(R Z7439 u80 80),(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3763⟩,⟨⟨(R u65 Z854 65),(R (R Z5105 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1870 100),Z5980,(R u100 Z1870 100),(R u100 Z1870 100)⟩,Z2907,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4062 u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R (R Z5111 u20 20) u84 84),Z882,Z882⟩,⟨(R (R Z1897 u39 39) u45 45),Z6012,(R (R Z1897 u39 39) u45 45),(R (R Z1897 u39 39) u45 45)⟩,Z2913⟩,⟨⟨Z267,(R Z4391 u45 45),Z267,Z267⟩,⟨Z1108,Z5271,Z1108,Z1108⟩,⟨Z2136,(R Z6316 u80 80),Z2136,Z2136⟩,(R Z3119 u92 92)⟩,⟨⟨(R u65 Z431 65),Z4866,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5421 u91 91),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u121 Z2535 121),(R Z6792 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3471⟩,⟨⟨(R Z596 u92 92),Z5007,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1706,(R Z5757 u43 43),Z1706,Z1706⟩,⟨(R u100 Z2709 100),(R Z7482 u80 80),(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4129 u20 20) u84 84) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z916 u84 84),(R (R Z5154 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1926,Z6068,Z1926,Z1926⟩,(R u57 Z2937 57)⟩,⟨⟨(R Z298 u69 69),(R Z4633 u45 45),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1139 7),(R Z5313 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2224,Z6386,Z2224,Z2224⟩,(R u63 (R u47 Z3230 47) 63)⟩,⟨⟨Z479,(R (R (R Z4912 u20 20) u43 43) u84 84),Z479,Z479⟩,⟨Z1461,(R Z5470 u91 91),Z1461,Z1461⟩,⟨(R Z2586 u54 54),Z6894,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3531⟩,⟨⟨Z638,(R Z5033 u45 45),Z638,Z638⟩,⟨(R u100 Z1754 100),(R (R Z5790 u43 43) u45 45),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2769,Z7723,Z2769,Z2769⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4183 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,(R (R Z5183 u20 20) u84 84),Z1032,Z1032⟩,⟨(R Z1975 u110 110),Z6144,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2957 121)⟩,⟨⟨Z334,(R (R Z4751 u20 20) u84 84),Z334,Z334⟩,⟨(R u71 Z1175 71),Z5363,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2272,Z6500,Z2272,Z2272⟩,Z3341⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z4933,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨(R u62 Z1510 62),Z5532,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2638,Z6976,Z2638,Z2638⟩,Z3611⟩,⟨⟨Z676,(R (R Z5067 u20 20) u84 84),Z676,Z676⟩,⟨(R u100 Z1799 100),(R Z5828 u45 45),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u63 Z2827 63),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4278 u43 43),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1075 u69 69),(R Z5211 u91 91),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u100 Z2069 100),(R Z6236 u80 80),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3018⟩,⟨⟨(R u71 Z370 71),Z4793,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,(R Z5388 u43 43),Z1235,Z1235⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6656,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3422⟩,⟨⟨Z555,(R (R Z4957 u43 43) u91 91),Z555,Z555⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z5712,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨Z2667,Z7158,Z2667,Z2667⟩,Z3674⟩,⟨⟨Z811,(R (R (R Z5088 u20 20) u84 84) u91 91),Z811,Z811⟩,⟨(R u100 Z1858 100),Z5950,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R Z2876 u127 127),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4091 u45 45),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z895,(R (R (R Z5139 u20 20) u43 43) u84 84),Z895,Z895⟩,⟨Z1903,Z6030,Z1903,Z1903⟩,Z2920⟩,⟨⟨Z285,Z4539,Z285,Z285⟩,⟨Z1115,(R (R Z5277 u43 43) u45 45),Z1115,Z1115⟩,⟨Z2157,(R Z6332 u80 80),Z2157,Z2157⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z453,(R Z4880 u45 45),Z453,Z453⟩,⟨(R u28 Z1346 28),(R Z5429 u91 91),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u121 Z2544 121),Z6823,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3500⟩,⟨⟨Z605,(R Z5013 u45 45),Z605,Z605⟩,⟨(R Z1738 u36 36),(R Z5765 u45 45),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2738,Z7506,Z2738,Z2738⟩,Z3787⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4147 u20 20) u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z941 u20 20),(R (R (R Z5160 u20 20) u43 43) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1942,Z6084,Z1942,Z1942⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z312 7),(R Z4642 u45 45),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1146 7),(R (R Z5319 u45 45) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2237 u111 111),Z6416,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z483,(R (R Z4917 u20 20) u84 84),Z483,Z483⟩,⟨(R Z1472 u61 61),(R (R Z5477 u43 43) u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2607,Z6899,Z2607,Z2607⟩,Z3546⟩,⟨⟨(R Z647 u69 69),Z5044,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1758,(R (R Z5794 u43 43) u45 45),Z1758,Z1758⟩,⟨(R u126 Z2803 126),Z7822,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4199,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1050,(R (R Z5188 u20 20) u84 84),Z1050,Z1050⟩,⟨(R u71 Z2013 71),Z6172,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z338 7),(R (R Z4757 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u20 20),Z5369,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u100 Z2282 100),Z6576,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3355⟩,⟨⟨Z526,Z4941,Z526,Z526⟩,⟨Z1553,Z5549,Z1553,Z1553⟩,⟨Z2651,Z7032,Z2651,Z2651⟩,Z3642⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5071 u20 20) u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u100 Z1846 100),(R Z5833 u45 45),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u63 Z2840 63),Z3876⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4294,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1081,(R Z5217 u91 91),Z1081,Z1081⟩,⟨Z2083,Z6252,Z2083,Z2083⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u1 Z392 1),(R Z4803 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R Z5394 u45 45),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u48 (R u47 Z2455 47) 48),Z6688,(R u48 (R u47 Z2455 47) 48),(R u48 (R u47 Z2455 47) 48)⟩,Z3430⟩,⟨⟨(R u28 Z560 28),(R Z4962 u91 91),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u1 Z1666 1),(R (R Z5717 u43 43) u45 45),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7200 u80 80),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3689⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5094 u20 20) u45 45) u84 84) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1862 100),Z5962,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2885,(R (R Z3978 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4107,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z908,(R (R Z5144 u20 20) u84 84),Z908,Z908⟩,⟨Z1914,Z6040,Z1914,Z1914⟩,Z2925⟩,⟨⟨Z290,Z4575,Z290,Z290⟩,⟨(R Z1124 u94 94),(R Z5288 u45 45),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2177,Z6354,Z2177,Z2177⟩,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z467,Z4898,Z467,Z467⟩,⟨Z1352,(R Z5459 u91 91),Z1352,Z1352⟩,⟨(R u121 Z2551 121),Z6885,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3506⟩,⟨⟨(R (R Z625 u15 15) u45 45),Z5018,(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨Z1743,Z5776,Z1743,Z1743⟩,⟨(R (R Z2744 u54 54) u61 61),Z7622,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4159 u20 20) u45 45) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5167 u20 20) u45 45) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1950 u54 54),(R Z6112 u80 80),(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z322 71),Z4713,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R Z5324 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2241 u111 111),Z6432,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3320⟩,⟨⟨Z487,(R Z4922 u91 91),Z487,Z487⟩,⟨Z1490,(R (R Z5485 u45 45) u91 91),Z1490,Z1490⟩,⟨Z2612,Z6931,Z2612,Z2612⟩,Z3566⟩,⟨⟨Z652,Z5052,Z652,Z652⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z5807 u43 43),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u126 Z2812 126),Z7842,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3854⟩⟩,⟨⟨⟨Z88,Z4231,Z88,Z88⟩,⟨Z1058,Z5197,Z1058,Z1058⟩,⟨(R Z2024 u111 111),Z6188,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z342 7),(R (R Z4762 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1210 96),Z5376,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2291 u112 112),Z6600,(R Z2291 u112 112),(R Z2291 u112 112)⟩,Z3373⟩,⟨⟨(R Z544 u91 91),Z4946,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5562 u45 45),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2658,Z7049,Z2658,Z2658⟩,Z3649⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5078 u20 20) u84 84),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u100 Z1850 100),Z5860,(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2857,Z3880⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4303,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1088,Z5230,Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z6272,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z415 65),(R Z4808 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5405,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 (R u47 Z2463 47) 48),Z6731,(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,Z3446⟩,⟨⟨(R u28 Z565 28),(R Z4970 u43 43),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1689 65),Z5738,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2694,(R Z7405 u80 80),Z2694,Z2694⟩,Z3713⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5099 u20 20) u84 84) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1867 100),(R Z5972 u80 80),(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R (R Z2900 u54 54) u64 64),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4123 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z912 u84 84),(R (R (R Z5149 u20 20) u45 45) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1922 u69 69),Z6050,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2929⟩,⟨⟨(R Z294 u69 69),(R Z4606 u43 43),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1129,Z5301,Z1129,Z1129⟩,⟨(R Z2187 u110 110),Z6368,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u126 Z3201 126)⟩,⟨⟨Z473,(R (R (R Z4906 u20 20) u84 84) u91 91),Z473,Z473⟩,⟨(R u28 Z1404 28),(R (R Z5465 u45 45) u91 91),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2576,Z6889,Z2576,Z2576⟩,Z3524⟩,⟨⟨Z631,(R Z5027 u43 43),Z631,Z631⟩,⟨(R u100 Z1750 100),Z5781,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2761,Z7637,Z2761,Z2761⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4175 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R (R Z5178 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1963,Z6134,Z1963,Z1963⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z330 71),(R Z4736 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),Z5335,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2258,Z6468,Z2258,Z2258⟩,Z3326⟩,⟨⟨Z491,(R Z4928 u43 43),Z491,Z491⟩,⟨(R Z1498 u94 94),(R Z5497 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2623,Z6955,Z2623,Z2623⟩,Z3593⟩,⟨⟨Z657,(R (R Z5062 u20 20) u84 84),Z657,Z657⟩,⟨(R u100 Z1793 100),(R Z5823 u45 45),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u126 Z2818 126),Z7851,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4243,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u69 69),Z5203,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u100 Z2057 100),Z6212,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z363 71),(R (R Z4766 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1223 96),Z5380,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6628,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3385⟩,⟨⟨(R u28 Z549 28),Z4950,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u96 Z1641 96),Z5581,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2663,Z7141,Z2663,Z2663⟩,Z3666⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z5083 u20 20) u84 84),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u100 Z1854 100),Z5886,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R Z2872 u127 127),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4347 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1101 u54 54),Z5262,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 Z2123 121),(R Z6294 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u65 Z424 65),Z4855,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1299 28),Z5410,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u57 Z2509 57),Z6760,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3456⟩,⟨⟨Z587,Z4976,Z587,Z587⟩,⟨(R u65 Z1698 65),Z5747,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u100 Z2700 100),(R Z7442 u80 80),(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3775⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5106 u20 20) u43 43) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z5984,Z1871,Z1871⟩,Z2908,(R (R Z4051 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4067,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,(R (R Z5112 u20 20) u84 84),Z884,Z884⟩,⟨Z1899,Z6016,Z1899,Z1899⟩,Z2914⟩,⟨⟨Z268,Z4407,Z268,Z268⟩,⟨Z1109,Z5272,Z1109,Z1109⟩,⟨Z2145,(R Z6318 u80 80),Z2145,Z2145⟩,(R Z3120 u92 92)⟩,⟨⟨Z440,(R Z4874 u43 43),Z440,Z440⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5425 u91 91),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u121 Z2538 121),Z6800,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3489⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z5008,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨Z1712,(R Z5759 u43 43),Z1712,Z1712⟩,⟨(R Z2714 u84 84),(R Z7484 u80 80),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4130 u20 20) u84 84) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R (R Z5155 u20 20) u84 84),Z935,Z935⟩,⟨Z1928,Z6076,Z1928,Z1928⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z302 7),(R Z4635 u45 45),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),(R Z5316 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2230,Z6400,Z2230,Z2230⟩,(R u63 (R u47 Z3231 47) 63)⟩,⟨⟨Z480,(R (R (R Z4913 u20 20) u45 45) u84 84),Z480,Z480⟩,⟨Z1464,(R Z5471 u91 91),Z1464,Z1464⟩,⟨Z2596,Z6895,Z2596,Z2596⟩,Z3533⟩,⟨⟨Z641,(R Z5034 u45 45),Z641,Z641⟩,⟨Z1755,(R (R Z5791 u43 43) u45 45),Z1755,Z1755⟩,⟨Z2770,Z7728,Z2770,Z2770⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4190,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,(R (R Z5184 u20 20) u84 84),Z1044,Z1044⟩,⟨(R Z1976 u110 110),Z6148,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u7 Z335 7),(R (R Z4752 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R Z5364 u43 43),Z1182,Z1182⟩,⟨(R u100 Z2276 100),Z6508,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3351⟩,⟨⟨(R (R Z518 u15 15) u43 43),Z4935,(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨(R u62 Z1518 62),Z5545,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2645,Z6977,Z2645,Z2645⟩,Z3613⟩,⟨⟨Z677,(R (R Z5068 u20 20) u84 84),Z677,Z677⟩,⟨Z1805,(R Z5829 u45 45),Z1805,Z1805⟩,(R u63 Z2830 63),Z3873⟩⟩,⟨⟨⟨Z141,(R Z4282 u45 45),Z141,Z141⟩,⟨Z1076,(R Z5212 u91 91),Z1076,Z1076⟩,⟨Z2072,Z6240,Z2072,Z2072⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R Z386 u80 80),Z4795,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1239 57),(R Z5391 u45 45),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2365 62),Z6672,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3425⟩,⟨⟨(R u28 Z556 28),(R (R Z4958 u45 45) u91 91),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z5713,(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,⟨Z2668,Z7172,Z2668,Z2668⟩,Z3675⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1859 100),Z5954,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R Z2877 u127 127),(R Z3939 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4098,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,(R (R (R Z5140 u20 20) u45 45) u84 84),Z897,Z897⟩,⟨Z1905,Z6032,Z1905,Z1905⟩,Z2921⟩,⟨⟨Z287,Z4543,Z287,Z287⟩,⟨Z1118,(R Z5281 u43 43),Z1118,Z1118⟩,⟨Z2159,(R Z6334 u80 80),Z2159,Z2159⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z456,(R Z4881 u45 45),Z456,Z456⟩,⟨(R u28 Z1347 28),(R Z5454 u91 91),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u121 Z2547 121),Z6868,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3501⟩,⟨⟨(R Z620 u15 15),Z5015,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u100 Z1739 100),(R Z5766 u45 45),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7507,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3789⟩⟩,⟨⟨⟨Z35,(R (R (R Z4154 u20 20) u43 43) u84 84),Z35,Z35⟩,⟨(R Z942 u20 20),(R (R (R Z5162 u20 20) u43 43) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1945 u54 54),Z6096,(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u57 Z2946 57)⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u39 39),Z4679,(R (R (R u7 Z317 7) u15 15) u39 39),(R (R (R u7 Z317 7) u15 15) u39 39)⟩,⟨(R u7 Z1148 7),(R Z5321 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2238 u111 111),Z6420,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z484,(R (R Z4918 u20 20) u84 84),Z484,Z484⟩,⟨(R Z1473 u61 61),(R (R Z5479 u43 43) u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2608,Z6900,Z2608,Z2608⟩,Z3547⟩,⟨⟨(R Z649 u69 69),Z5045,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1763,(R Z5803 u43 43),Z1763,Z1763⟩,⟨(R u126 Z2806 126),Z7825,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4211,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,(R (R Z5190 u20 20) u84 84),Z1051,Z1051⟩,⟨(R u71 Z2016 71),(R Z6176 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z339 7),(R (R Z4758 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1206 u32 32),Z5371,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u100 Z2283 100),Z6580,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3357⟩,⟨⟨Z532,Z4942,Z532,Z532⟩,⟨(R u63 Z1566 63),(R (R Z5551 u43 43) u45 45),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2652,Z7033,Z2652,Z2652⟩,Z3644⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z5073 u20 20) u84 84) u91 91),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u100 Z1847 100),(R Z5835 u45 45),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2852,Z3877⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4298,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1082,(R Z5218 u91 91),Z1082,Z1082⟩,⟨(R u57 Z2091 57),Z6260,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u1 Z398 1),(R (R Z4804 u43 43) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R Z5395 u45 45),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 (R u47 Z2458 47) 48),Z6697,(R u48 (R u47 Z2458 47) 48),(R u48 (R u47 Z2458 47) 48)⟩,Z3441⟩,⟨⟨(R u28 Z562 28),(R Z4963 u91 91),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u1 Z1672 1),(R Z5721 u43 43),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z7201 u80 80),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3708⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1863 100),Z5964,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2888,(R (R Z3979 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4110,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,(R (R Z5145 u20 20) u84 84),Z909,Z909⟩,⟨(R Z1919 u69 69),(R Z6041 u80 80),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2926⟩,⟨⟨Z291,Z4579,Z291,Z291⟩,⟨(R Z1126 u94 94),(R Z5290 u45 45),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2183 u110 110),Z6356,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u126 Z3195 126)⟩,⟨⟨Z469,Z4899,Z469,Z469⟩,⟨Z1358,(R Z5460 u91 91),Z1358,Z1358⟩,⟨Z2556,(R Z6886 u80 80),Z2556,Z2556⟩,Z3517⟩,⟨⟨Z626,Z5019,Z626,Z626⟩,⟨Z1744,Z5777,Z1744,Z1744⟩,⟨(R Z2745 u61 61),Z7625,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4165 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5168 u20 20) u45 45) u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1951,Z6114,Z1951,Z1951⟩,(R u121 Z2950 121)⟩,⟨⟨(R u71 Z327 71),Z4714,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),Z5330,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2242,Z6448,Z2242,Z2242⟩,Z3321⟩,⟨⟨Z488,Z4923,Z488,Z488⟩,⟨(R Z1495 u94 94),(R (R Z5486 u45 45) u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2613,(R Z6934 u80 80),Z2613,Z2613⟩,Z3570⟩,⟨⟨Z653,(R (R Z5057 u20 20) u84 84),Z653,Z653⟩,⟨(R (R (R Z1790 u36 36) u39 39) u43 43),(R Z5808 u43 43),(R (R (R Z1790 u36 36) u39 39) u43 43),(R (R (R Z1790 u36 36) u39 39) u43 43)⟩,⟨(R u126 Z2813 126),Z7844,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4233,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1060,Z5198,Z1060,Z1060⟩,⟨Z2030,Z6192,Z2030,Z2030⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z343 7),(R (R Z4763 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1212,Z5377,Z1212,Z1212⟩,⟨Z2339,Z6604,Z2339,Z2339⟩,Z3375⟩,⟨⟨(R Z545 u91 91),Z4947,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u96 Z1581 96),(R Z5563 u45 45),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2660,(R Z7078 u80 80),Z2660,Z2660⟩,Z3651⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5079 u20 20) u43 43) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1851 100),Z5864,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2858,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4306,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1093,Z5233,Z1093,Z1093⟩,⟨(R u121 Z2117 121),Z6276,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3069 u91 91) u127 127)⟩,⟨⟨(R u65 Z418 65),(R Z4809 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u91 91),Z5406,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u48 Z2472 48),(R Z6733 u80 80),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3449⟩,⟨⟨(R u28 Z566 28),(R Z4971 u45 45),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1692 65),Z5739,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u100 Z2695 100),(R Z7421 u80 80),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3756⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1868 100),Z5976,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R (R Z2902 u54 54) u64 64),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4125 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R (R Z5151 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1923 u69 69),Z6052,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2930⟩,⟨⟨(R Z295 u69 69),(R Z4607 u43 43),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1132 7),Z5305,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2188 u110 110),Z6376,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u126 Z3204 126)⟩,⟨⟨Z476,(R (R Z4907 u20 20) u84 84),Z476,Z476⟩,⟨(R u28 Z1410 28),(R Z5467 u91 91),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2581 u54 54),Z6890,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3527⟩,⟨⟨Z632,(R Z5030 u45 45),Z632,Z632⟩,⟨(R u100 Z1751 100),Z5783,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2764,Z7673,Z2764,Z2764⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4179 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,(R (R Z5179 u20 20) u84 84),Z1025,Z1025⟩,⟨(R Z1971 u110 110),Z6136,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z331 71),Z4745,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z5336,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u48 Z2261 48),Z6472,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3328⟩,⟨⟨Z492,(R Z4929 u45 45),Z492,Z492⟩,⟨Z1499,(R Z5499 u91 91),Z1499,Z1499⟩,⟨Z2632,Z6957,Z2632,Z2632⟩,Z3594⟩,⟨⟨Z663,(R (R Z5063 u20 20) u84 84),Z663,Z663⟩,⟨(R u100 Z1794 100),(R Z5824 u45 45),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2821,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4255 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1072 u69 69),Z5204,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2059,Z6216,Z2059,Z2059⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z364 71),(R Z4776 u45 45),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1224,(R (R Z5382 u43 43) u45 45),Z1224,Z1224⟩,⟨(R Z2347 u111 111),Z6632,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3386⟩,⟨⟨Z551,(R Z4952 u91 91),Z551,Z551⟩,⟨(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z5582,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96)⟩,⟨Z2664,Z7146,Z2664,Z2664⟩,Z3670⟩,⟨⟨(R u48 Z771 48),(R (R Z5084 u20 20) u84 84),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u100 Z1855 100),Z5918,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R Z2873 u127 127),Z3886⟩⟩,⟨⟨⟨Z247,(R Z4354 u91 91),Z247,Z247⟩,⟨(R Z1102 u54 54),Z5263,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u121 Z2125 121),(R Z6300 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u65 Z427 65),Z4857,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1300 28),Z5412,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u57 Z2512 57),Z6762,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3458⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4977,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u65 Z1700 65),Z5748,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2703,(R Z7443 u80 80),Z2703,Z2703⟩,Z3776⟩,⟨⟨Z859,(R (R (R Z5107 u20 20) u45 45) u84 84),Z859,Z859⟩,⟨Z1877,Z5994,Z1877,Z1877⟩,Z2910,Z4055⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32313 ok32313)
