import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s42477 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260711) (lf 8560226086891635212320) (lf 90117)) (node (lf 12013854883) (lf 981901276059746388) (lf 12013854883) (lf 12013854883)) (node (lf 5436416069) (lf 8043645201829859950636) (lf 5436416069) (lf 5436416069)) (node (lf 61029808136231) (lf 1103489670912180246) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1400971) (lf 3539291) (lf 7674737344151785357360) (lf 1400971)) (node (lf 26941055131661) (lf 864785690750451736) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 1035947767908483124) (lf 16040730831) (lf 16040730831)) (node (lf 1071986469458493610) (lf 7231790286609372577804) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3422740499) (lf 9060024344) (lf 3422740499) (lf 3422740499)) (node (lf 12282388627) (lf 1144000075715117084) (lf 12282388627) (lf 12282388627)) (node (lf 1843413) (lf 9372062982216054931510) (lf 1843413) (lf 1843413)) (node (lf 2007269) (lf 8560027921910960783380) (lf 2007269) (lf 2007269))) (node (node (lf 10478164980977407000588) (lf 1105960) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197695665) (lf 100059182432296) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690051105) (lf 8412724223781565628506) (lf 53332690051105) (lf 53332690051105)) (node (lf 1157564758855778496) (lf 7305793441184017317910) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1138823) (lf 3375413) (lf 936849888569327652) (lf 1138823)) (node (lf 1026915284114751620) (lf 1117012563415990362) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175256455500754599946) (lf 8265123224305089069100) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 127008828350631) (lf 1103490771363348516) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253969) (lf 3359079) (lf 1044949475108126800) (lf 253969)) (node (lf 130303739076749) (lf 954863182198259736) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399313) (lf 1053968763756265524) (lf 14027399313) (lf 14027399313)) (node (lf 69826438324303) (lf 828750301761896460) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46731190542357) (lf 125353654517784) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639143) (lf 1144000075715215388) (lf 12416639143) (lf 12416639143)) (node (lf 104576584825608357357895706) (lf 9371972915721065496640) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781943) (lf 909828289731313684) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375612447) (lf 11543863340) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 12885426216) (lf 15235375299) (lf 15235375299)) (node (lf 17248821457) (lf 9372063002007264231514) (lf 17248821457) (lf 17248821457)) (node (lf 3211529) (lf 7453205266386399789082) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 891813892429758502) (lf 1409392645)) (node (lf 127005875298467) (lf 15704580202) (lf 127005875298467) (lf 127005875298467)) (node (lf 14832722117) (lf 9371972904725949218860) (lf 14832722117) (lf 14832722117)) (node (lf 66527500754985) (lf 1103490772168654896) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695883) (lf 3252619) (lf 8560226109981379395658) (lf 1695883)) (node (lf 16040468655) (lf 1026937269984591896) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 8043735279319965663286) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 7674737324360576057356) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1252017190694215698) (lf 954848888546885643) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1466539) (lf 116558702215196) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 125357748158536) (lf 6510321693) (lf 6510321693)) (node (lf 1007725) (lf 8560289130689348747284) (lf 1007725) (lf 1007725))) (node (node (lf 35736342732825) (lf 1138740) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369576645) (lf 1053965465221333032) (lf 15369576645) (lf 15369576645)) (node (lf 15504007331) (lf 9150639028225121796196) (lf 15504007331) (lf 15504007331)) (node (lf 3326223) (lf 7674728324857902694426) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4899151877) (lf 3211601) (lf 891813892698193962) (lf 4899151877)) (node (lf 10920940892388331929636) (lf 1026906483658555416) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1062970471896088716) (lf 981890277923356724) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 136355080077512) (lf 1103512763743715396) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 3288604689) (lf 3539325) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132547092496) (lf 1144039658134208536) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9003002017000365523092) (lf 8634085132875273601078) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023669) (lf 6272613642368306118676) (lf 2023669) (lf 2023669))) (node (node (lf 10404368998033136959498) (lf 100059182333963) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 2089143) (lf 126454307012636) (lf 2089143) (lf 2089143)) (node (lf 12913153249393756454942) (lf 123159530176596) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 1720444884832075870) (lf 7231871356900223533078) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 864779649745649808) (lf 900825487650652224) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 113812943986883) (lf 954857684640104492) (lf 113812943986883) (lf 113812943986883)) (node (lf 128108474425509) (lf 1103475376589717516) (lf 128108474425509) (lf 128108474425509)) (node (lf 3375389) (lf 7305703374689027883040) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155659) (lf 3162411) (lf 7674593222366639472676) (lf 155659)) (node (lf 8338730055520019054755) (lf 14227767307) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455614661) (lf 8043681230626878980140) (lf 114912455614661) (lf 114912455614661)) (node (lf 108203214782563297027211302) (lf 1103472079396962336) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9887580933094851559428) (lf 3342687) (lf 891820490707484740) (lf 9887580933094851559428)) (node (lf 11068262641749675245580) (lf 1026915279751708696) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972615) (lf 1144034160575987764) (lf 14966972615) (lf 14966972615)) (node (lf 7315742821) (lf 8191020978444014092300) (lf 7315742821) (lf 7315742821))) (node (node (lf 12013707411) (lf 9328558104) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461703204) (lf 8412490002516081475612) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 2040033) (lf 116561118134336) (lf 2040033) (lf 2040033)) (node (lf 8121147495) (lf 7674593213570546450452) (lf 8121147495) (lf 8121147495))) (node (node (lf 86322065875085) (lf 94561490010123) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 123151745187880) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600452128) (lf 9371954915616207143002) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227907) (lf 8560172038198548529174) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3506485) (lf 7674728330355460833316) (lf 1204363)) (node (lf 1368103) (lf 15033171979) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 119858310889516) (lf 14698537163) (lf 14698537163)) (node (lf 135805189808295) (lf 1103512761596231716) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385035) (lf 3391851) (lf 8191246189211708604484) (lf 385035)) (node (lf 1062944631225090188) (lf 1053942375476805656) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107603027) (lf 15704342580) (lf 6107603027) (lf 6107603027)) (node (lf 13503516619794991923246) (lf 7305649320498383061004) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117108525670547) (lf 1138712) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388647) (lf 100066027552796) (lf 12282388647) (lf 12282388647)) (node (lf 122610245001371) (lf 9372062987713613070400) (lf 122610245001371) (lf 122610245001371)) (node (lf 1693419988264583272) (lf 7305793440084505690132) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805829787) (lf 109960223064116) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021443) (lf 1008922871206674472) (lf 55531042021443) (lf 55531042021443)) (node (lf 9445746397716005126304) (lf 9371972933313251541088) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326217) (lf 7305658335394219212826) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 1044936279760633894) (lf 4630683653)) (node (lf 1035927981531652230) (lf 16644104312) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15906463885) (lf 9371999926323713490988) (lf 15906463885) (lf 15906463885)) (node (lf 57731139051561) (lf 1103512762401538096) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (node (lf 1433767) (lf 1117009263874179096) (lf 1433767) (lf 1433767)) (node (lf 51132995510293) (lf 8634031089679745056822) (lf 51132995510293) (lf 51132995510293)) (node (lf 9372022478413690945710) (lf 7231799298206673846292) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671546515) (lf 1008892087766876188) (lf 10671546515) (lf 10671546515)) (node (lf 11946770586) (lf 8634058096983858167836) (lf 11946770586) (lf 11946770586)) (node (lf 1810651) (lf 9150639012831959007304) (lf 1810651) (lf 1810651)) (node (lf 1711434936395595868) (lf 7453178242589612261398) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 53330676293657) (lf 900819990092513334) (lf 53330676293657) (lf 53330676293657)) (node (lf 15369674949) (lf 1053967664244621352) (lf 15369674949) (lf 15369674949)) (node (lf 1876069) (lf 128658296356966) (lf 1876069) (lf 1876069)) (node (lf 3211543) (lf 8560226083593100328986) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1188972293469110276) (lf 3342673) (lf 1044936280029069354) (lf 1188972293469110276)) (node (lf 10994736874783047434250) (lf 1116978477548142616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436465223) (lf 981894675969933364) (lf 5436465223) (lf 5436465223)) (node (lf 109412288176133265261609034) (lf 1103509465611436106) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 11879456909) (lf 3441023) (lf 11879456909) (lf 11879456909)) (node (lf 105564995961004) (lf 17046683672) (lf 105564995961004) (lf 105564995961004)) (node (lf 1827015) (lf 8486529194683838267446) (lf 1827015) (lf 1827015)) (node (lf 2023651) (lf 7305631310497920057364) (lf 2023651) (lf 2023651))) (node (node (lf 120407060603027) (lf 116557292929064) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 136349911810076) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 8634103163766457532500) (lf 123710025195727) (lf 123710025195727)) (node (lf 17249067247) (lf 8560036930209727168534) (lf 17249067247) (lf 17249067247))) (node (node (lf 1008911880453079184) (lf 12885426187) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503794375) (lf 1053936877918650412) (lf 15503794375) (lf 15503794375)) (node (lf 128108474179749) (lf 1103490769752735756) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490077) (lf 909828290536620064) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548883) (lf 3391789) (lf 7231889378995314442276) (lf 548883)) (node (lf 55528894308389) (lf 1144030862041055243) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107132035271) (lf 8043735273822407524396) (lf 128107132035271) (lf 128107132035271)) (node (lf 135805726957799) (lf 101165808181280) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 10537279629) (lf 3490145) (lf 909835988728627270) (lf 10537279629)) (node (lf 97318390292645) (lf 100059182432280) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 15033172020) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941739) (lf 7305586270103599759372) (lf 1941739) (lf 1941739))) (node (node (lf 14161207443) (lf 116557292929048) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 9371720694350722990108) (lf 1499191) (lf 1499191)) (node (lf 16711852233) (lf 119859653066816) (lf 16711852233) (lf 16711852233)) (node (lf 7986798647) (lf 7453250299084138692628) (lf 7986798647) (lf 7986798647))) (node (node (lf 720662262378037388) (lf 954857684640038923) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277955) (lf 136347495333928) (lf 13356277955) (lf 13356277955)) (node (lf 17248821471) (lf 9371972930014716657754) (lf 17248821471) (lf 17248821471)) (node (lf 3326211) (lf 8560181045397803286550) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3424567) (lf 8781695104366632828964) (lf 1597587)) (node (lf 56628540153895) (lf 15301927012) (lf 56628540153895) (lf 56628540153895)) (node (lf 15772377291) (lf 8486511174787770613804) (lf 15772377291) (lf 15772377291)) (node (lf 9076843046387410583718) (lf 1103490771497566246) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9961593105864873607178) (lf 3162479) (lf 8191291225207982391364) (lf 9961593105864873607178)) (node (lf 3288719399) (lf 1026926274868150296) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 17046683700) (lf 14698586323) (lf 14698586323)) (node (lf 140203773485287) (lf 7305676342096147333132) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 116558702747794) (lf 85771235426332) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076626847213796245654) (lf 105563585773596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999920078253801626) (lf 119860189937736) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 16712130793) (lf 7453376399873705295892) (lf 16712130793) (lf 16712130793))) (node (node (lf 10671579287) (lf 119855827861556) (lf 10671579287) (lf 10671579287)) (node (lf 11953940559313576148996) (lf 14227767336) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7181492323) (lf 9150639026026098540640) (lf 7181492323) (lf 7181492323)) (node (lf 3260685) (lf 7453250302382673575962) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 7453376409769309945894) (lf 13221601413)) (node (lf 57727112241189) (lf 17046683659) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832771213) (lf 954863182198259764) (lf 14832771213) (lf 14832771213)) (node (lf 128108608659657) (lf 134703731900490) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 26941189365801) (lf 1035947767908483096) (lf 26941189365801) (lf 26941189365801)) (node (lf 102762974726246480931749908) (lf 8265123229802647207990) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974899) (lf 6272586620770541846548) (lf 974899) (lf 974899))) (node (node (lf 18143619768341) (lf 1116978478555529244) (lf 18143619768341) (lf 18143619768341)) (node (lf 2089153) (lf 8634085118581622439964) (lf 2089153) (lf 2089153)) (node (lf 15101304989) (lf 8265123246295321624660) (lf 15101304989) (lf 15101304989)) (node (lf 2007277) (lf 7305631311597431685142) (lf 2007277) (lf 2007277))) (node (node (lf 87046201075363972919787536) (lf 981884780365135883) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412670170696942895236) (lf 15435874344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731139018789) (lf 136355146301546) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326231) (lf 828753601639006240) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1188989886728962064) (lf 3473749) (lf 7674737340853250474026) (lf 1188989886728962064)) (node (lf 129204227498147) (lf 105557411561496) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989323) (lf 1026937269984591924) (lf 6375989323) (lf 6375989323)) (node (lf 131407546245347) (lf 5534689831825006821388) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 14027202705) (lf 9059893259) (lf 14027202705) (lf 14027202705)) (node (lf 105564995944592) (lf 864776894657396764) (lf 105564995944592) (lf 105564995944592)) (node (lf 1630359) (lf 9371972910223507357750) (lf 1630359) (lf 1630359)) (node (lf 1859763) (lf 8781370836397368541204) (lf 1859763) (lf 1859763))) (node (node (lf 8043492070650799079562) (lf 119856096297000) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926222913568) (lf 864785690750451752) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967070927) (lf 8634112170965712289876) (lf 14967070927) (lf 14967070927)) (node (lf 17114718431) (lf 7674638250666331865110) (lf 17114718431) (lf 17114718431))) (node (node (lf 2885984291) (lf 1026930675263766600) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 7822239236948668891180) (lf 1646665) (lf 1646665)) (node (lf 9003074083391570215076) (lf 134702523645972) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244321) (lf 1071957877122252832) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 7305703376888051138596) (lf 1138821)) (node (lf 125905692565667) (lf 1026940571136852058) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012101) (lf 8634031084182186917932) (lf 15638012101) (lf 15638012101)) (node (lf 135805324288167) (lf 1103475378200330276) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11610988677) (lf 3391845) (lf 1071965575314260038) (lf 11610988677)) (node (lf 130303739125901) (lf 125351036878872) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396644407632502259728) (lf 1053967664244621364) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941677) (lf 828747003226963980) (lf 1941677) (lf 1941677))) (node (node (lf 1220629) (lf 119852807421963) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 1008892084880834588) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52233044189259) (lf 9150593972437638709312) (lf 52233044189259) (lf 52233044189259)) (node (lf 16712130743) (lf 7674638249566820237332) (lf 16712130743) (lf 16712130743))) (node (node (lf 990879889489035404) (lf 1008900880973791243) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624729795) (lf 12214255656) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490593) (lf 9150639022727563657306) (lf 141302345490593) (lf 141302345490593)) (node (lf 3514795) (lf 8560289131788860375062) (lf 3514795) (lf 3514795)))) (node (node (node (lf 106501) (lf 3408193) (lf 7305703377987562766374) (lf 106501)) (node (lf 10847144907794660253730) (lf 15436144742) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14027415749) (lf 9371954890327439704108) (lf 14027415749) (lf 14027415749)) (node (lf 66527500755045) (lf 1103478677137915946) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433745) (lf 3482023) (lf 8191291226307494019142) (lf 1433745)) (node (lf 7449468967) (lf 1053952271081603096) (lf 7449468967) (lf 7449468967)) (node (lf 1728707) (lf 8043681236124437119030) (lf 1728707) (lf 1728707)) (node (lf 140203773485231) (lf 936849886958714892) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1237015) (lf 85771235524636) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 8043735265026314502172) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321755) (lf 8634085142770878251080) (lf 6510321755) (lf 6510321755)) (node (lf 9445854497302812360888) (lf 7674755343157132083220) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1826975) (lf 126452897726516) (lf 1826975) (lf 1826975)) (node (lf 14295802051) (lf 1053962166686400552) (lf 14295802051) (lf 14295802051)) (node (lf 15369789635) (lf 9372063005305799114848) (lf 15369789635) (lf 15369789635)) (node (lf 3211535) (lf 909828290133966874) (lf 3211535) (lf 3211535)))) (node (node (node (lf 882795696851353733) (lf 3195211) (lf 8560226090190170095654) (lf 882795696851353733)) (node (lf 3288670245) (lf 774704900767711256) (lf 3288670245) (lf 3288670245)) (node (lf 1062970472298791108) (lf 1053942375476805684) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 136355080093924) (lf 134705745166440) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5435957261) (lf 3416479) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605713) (lf 1026943867054456856) (lf 35737416605713) (lf 35737416605713)) (node (lf 117112149942421) (lf 119858981978166) (lf 117112149942421) (lf 117112149942421)) (node (lf 811091) (lf 8191048004439824875540) (lf 811091) (lf 811091))) (node (node (lf 1261025489527685140) (lf 94567328481320) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 17114341551) (lf 8634103132980131954716) (lf 17114341551) (lf 17114341551)) (node (lf 1826911) (lf 119860995244116) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 7231862349700968775702) (lf 2089087) (lf 2089087))) (node (node (lf 106113677893777) (lf 12214255627) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027736546106405347394) (lf 17046683688) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 107598678058756990325784612) (lf 16443179131) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195163) (lf 8560036935707285307424) (lf 3195163) (lf 3195163)))) (node (node (node (lf 352267) (lf 3391835) (lf 1044936280431722544) (lf 352267)) (node (lf 15771984035) (lf 125351036780568) (lf 15771984035) (lf 15771984035)) (node (lf 7449862223) (lf 1117009263874179124) (lf 7449862223) (lf 7449862223)) (node (lf 131407411765419) (lf 6124985642184786214924) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812111379) (lf 123154362793995) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 1026906483658653724) (lf 3557187603) (lf 3557187603)) (node (lf 16577716423) (lf 9150639002936354357302) (lf 16577716423) (lf 16577716423)) (node (lf 958565) (lf 7231862348601457147924) (lf 958565) (lf 958565))) (node (node (lf 15944730714125) (lf 125351036780555) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953460897) (lf 1008900880973791272) (lf 12953460897) (lf 12953460897)) (node (lf 17114587343) (lf 9371999948313946046548) (lf 17114587343) (lf 17114587343)) (node (lf 17249067201) (lf 936849887629803542) (lf 17249067201) (lf 17249067201))) (node (node (lf 11476967587) (lf 13422362635) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874311) (lf 8633895976193365557292) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029942616103) (lf 936830094205911060) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309861) (lf 8781532972581023940640) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 6494001601647080685604) (lf 155653)) (node (lf 15235080355) (lf 981901273039798283) (lf 15235080355) (lf 15235080355)) (node (lf 7047028805) (lf 8412580083304722071596) (lf 7047028805) (lf 7047028805)) (node (lf 65427854647335) (lf 1103490770423824406) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1663115) (lf 3162463) (lf 8191246178216592326704) (lf 1663115)) (node (lf 24741897609229) (lf 954857684640038936) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 1053962166686400564) (lf 13893198023) (lf 13893198023)) (node (lf 1062978719843958954) (lf 7305577262904345001996) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5570224147) (lf 9328459800) (lf 5570224147) (lf 5570224147)) (node (lf 1466531) (lf 774704901304713244) (lf 1466531) (lf 1466531)) (node (lf 1745097) (lf 8633977051981774651456) (lf 1745097) (lf 1745097)) (node (lf 2007253) (lf 6494001592850987663380) (lf 2007253) (lf 2007253))) (node (node (lf 10478164982626875768844) (lf 1138728) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 141300197695649) (lf 105557411659816) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332689952801) (lf 8634085152666482901082) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162371) (lf 7453367393773962166294) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204359) (lf 3391797) (lf 1044936279626416164) (lf 1204359)) (node (lf 125355399856260) (lf 1144034161180262490) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175328513094792527882) (lf 8412697176895033917484) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 135805726941383) (lf 1103503965503078436) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385041) (lf 3457383) (lf 1044957171689521246) (lf 385041)) (node (lf 792728653582860428) (lf 981884780365135896) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206673) (lf 15435874356) (lf 15101206673) (lf 15101206673)) (node (lf 69826438291535) (lf 7231844329804901122060) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46732801155093) (lf 126452897726488) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639127) (lf 7822239228152575868956) (lf 12416639127) (lf 12416639127)) (node (lf 104576584816600607743361050) (lf 128655746220096) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2023607) (lf 936849887495585812) (lf 2023607) (lf 2023607))) (node (node (lf 2080595991) (lf 1144008872412823596) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 1008916274136809512) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101206689) (lf 8634103170363527299168) (lf 15101206689) (lf 15101206689)) (node (lf 3227913) (lf 7453223280784909303834) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 909828290939273254) (lf 2483134469)) (node (lf 819750800901554310) (lf 15704342539) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15906463941) (lf 126455380754476) (lf 15906463941) (lf 15906463941)) (node (lf 57731273269289) (lf 1103492971191943216) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1302663) (lf 3375481) (lf 8560289163674697580624) (lf 1302663)) (node (lf 11745452199) (lf 1035944469373550616) (lf 11745452199) (lf 11745452199)) (node (lf 51132995625029) (lf 8265096208204882935862) (lf 51132995625029) (lf 51132995625029)) (node (lf 1076488969238724782) (lf 8560181039900245147660) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1252030384833749010) (lf 954848892238331932) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 1466523) (lf 9150539909450900865052) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 9150611991234194735176) (lf 6241820701) (lf 6241820701)) (node (lf 1007709) (lf 6272586621870053474326) (lf 1007709) (lf 1007709))) (node (node (lf 53328528777241) (lf 136348502523956) (lf 53328528777241) (lf 53328528777241)) (node (lf 13490495621) (lf 15033172008) (lf 13490495621) (lf 13490495621)) (node (lf 15772442819) (lf 9371999957110039068772) (lf 15772442819) (lf 15772442819)) (node (lf 3195157) (lf 8560172040397571784730) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4899151889) (lf 3244369) (lf 909828291207708714) (lf 4899151889)) (node (lf 1400875) (lf 1035913683047514136) (lf 1400875) (lf 1400875)) (node (lf 1062970472298741900) (lf 1008911876090232884) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1925227) (lf 1103496271203270726) (lf 1925227) (lf 1925227))) (node (node (lf 5436088337) (lf 3359103) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 15435874328) (lf 106114751783085) (lf 106114751783085)) (node (lf 1827027) (lf 123157516910646) (lf 1827027) (lf 1827027)) (node (lf 2007267) (lf 6493974571253223391252) (lf 2007267) (lf 2007267))) (node (node (lf 10671595675) (lf 105562176487464) (lf 10671595675) (lf 10671595675)) (node (lf 2089135) (lf 128653330300956) (lf 2089135) (lf 2089135)) (node (lf 12913288357932668928030) (lf 9150593983432754987092) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 141304358953183) (lf 7305658333195195957270) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1008894837821505680) (lf 954868679756480523) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127007083520195) (lf 981879282806980652) (lf 127007083520195) (lf 127007083520195)) (node (lf 125909316706469) (lf 1103478675124649996) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391773) (lf 8560081971703559094304) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 286731) (lf 3195179) (lf 8560036937906308562980) (lf 286731)) (node (lf 1351717) (lf 14228217940) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 8265042159511796252716) (lf 13490512069) (lf 13490512069)) (node (lf 131407277777123) (lf 1103473178908606496) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 9887652990688889487364) (lf 3375457) (lf 936856486981271620) (lf 9887652990688889487364)) (node (lf 11068532859376786292772) (lf 1053936877918584856) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714439) (lf 1026943867054456884) (lf 16040714439) (lf 16040714439)) (node (lf 7315742765) (lf 8559955859918876213260) (lf 7315742765) (lf 7315742765))) (node (node (lf 14161191059) (lf 100064618266648) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461703188) (lf 8633850931400998748188) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 2040009) (lf 9150539929242110165056) (lf 2040009) (lf 2040009)) (node (lf 8121147447) (lf 8191102047635353419796) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521223348365) (lf 819749693805658123) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 125351036878888) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401323032608) (lf 8486529214475047567450) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3252619) (lf 7453376400973216923670) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 3522869) (lf 7674737337554715590692) (lf 1335435)) (node (lf 25841275035683) (lf 1117015860944044043) (lf 25841275035683) (lf 25841275035683)) (node (lf 15772278987) (lf 9150566939844758159404) (lf 15772278987) (lf 15772278987)) (node (lf 9076870068535266394310) (lf 1103478676869480486) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 385055) (lf 3441003) (lf 8560181070686570725444) (lf 385055)) (node (lf 1062946280693858444) (lf 12214255640) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5704933443) (lf 1117021358502264884) (lf 5704933443) (lf 5704933443)) (node (lf 13503584176538449985582) (lf 828753600296828940) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 117108525670533) (lf 136348502523928) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388631) (lf 9371765730346996776988) (lf 12282388631) (lf 12282388631)) (node (lf 120410684874907) (lf 8486457146985404858440) (lf 120410684874907) (lf 120410684874907)) (node (lf 206716307161204) (lf 7674728321559367811092) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10805829783) (lf 116557292929076) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 1026937269984591912) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 8634112177562782056544) (lf 1859683) (lf 1859683)) (node (lf 3178765) (lf 7453232287984164061210) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 1071957877524906022) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 16643981323) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832771269) (lf 136350985551916) (lf 14832771269) (lf 14832771269)) (node (lf 66527500509225) (lf 134703329247300) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1695903) (lf 3473785) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 1144030862041055256) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262509879364) (lf 116560447045686) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007735) (lf 7305586274501646270484) (lf 1007735) (lf 1007735))) (node (node (lf 12282159251) (lf 1026906483658555403) (lf 12282159251) (lf 12282159251)) (node (lf 1581239) (lf 119857237147676) (lf 1581239) (lf 1581239)) (node (lf 14832853149) (lf 9371999941716876279880) (lf 14832853149) (lf 14832853149)) (node (lf 2105589) (lf 7674539171474529533974) (lf 2105589) (lf 2105589))) (node (node (lf 53330676293649) (lf 954863185621057590) (lf 53330676293649) (lf 53330676293649)) (node (lf 14295801989) (lf 15301640232) (lf 14295801989) (lf 14295801989)) (node (lf 59930162520133) (lf 9371999958209550696550) (lf 59930162520133) (lf 59930162520133)) (node (lf 3227927) (lf 828752502127362080) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1188989885655154692) (lf 3375445) (lf 1071957877793341482) (lf 1188989885655154692)) (node (lf 11745468587) (lf 1144000075715018776) (lf 11745468587) (lf 11745468587)) (node (lf 6376005711) (lf 13422362676) (lf 6376005711) (lf 6376005711)) (node (lf 109412288176133265261609002) (lf 1103509466014089296) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 14026940557) (lf 3473791) (lf 14026940557) (lf 14026940557)) (node (lf 97318457409680) (lf 1144050653250650136) (lf 97318457409680) (lf 97318457409680)) (node (lf 2023647) (lf 8634103147273783115830) (lf 2023647) (lf 2023647)) (node (lf 2023635) (lf 7674566191972782178324) (lf 2023635) (lf 2023635))) (node (node (lf 14698127515) (lf 116553870016523) (lf 14698127515) (lf 14698127515)) (node (lf 21475369008) (lf 139648446742556) (lf 21475369008) (lf 21475369008)) (node (lf 140202833862875) (lf 125358553464916) (lf 140202833862875) (lf 140202833862875)) (node (lf 17249067231) (lf 828759098526138390) (lf 17249067231) (lf 17249067231))) (node (node (lf 1008911880453062800) (lf 1144019866924613643) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15503777987) (lf 11543150636) (lf 15503777987) (lf 15503777987)) (node (lf 9003074085041039229124) (lf 1103509461450686476) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522845) (lf 936849888300892192) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548899) (lf 3440941) (lf 7305676355290286866468) (lf 548899)) (node (lf 55528894341157) (lf 1008926169741606923) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012103) (lf 8265096202707324796972) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777095) (lf 1103490771094913056) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11611021453) (lf 3514795) (lf 936857586492899398) (lf 11611021453)) (node (lf 97318390292621) (lf 116553870114840) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502259728) (lf 1117015860944044084) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15906726061) (lf 7674521151578461880332) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013756563) (lf 116553869885451) (lf 12013756563) (lf 12013756563)) (node (lf 1396146124410372118) (lf 819740897712701468) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 16711950537) (lf 9150566950839874437184) (lf 16711950537) (lf 16711950537)) (node (lf 17114800375) (lf 828759098391920660) (lf 17114800375) (lf 17114800375))) (node (node (lf 990879889489084564) (lf 981879285827190828) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13624713411) (lf 139646432870440) (lf 13624713411) (lf 13624713411)) (node (lf 15101321377) (lf 126458467762266) (lf 15101321377) (lf 15101321377)) (node (lf 3350935) (lf 7674755344256643710998) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3522871) (lf 828755801064947750) (lf 1597603)) (node (lf 56628540137507) (lf 15301640203) (lf 56628540137507) (lf 56628540137507)) (node (lf 129207314800843) (lf 8634085127377715462188) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870068535266164902) (lf 1103492970520854566) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187979) (lf 3285391) (lf 8560226106682844512324) (lf 1187979)) (node (lf 7449485359) (lf 1053947873035026456) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 1144050653250650164) (lf 14295916739) (lf 14295916739)) (node (lf 131407411994831) (lf 7453250294686092181516) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 116558232961156) (lf 774704900767711243) (lf 116558232961156) (lf 116558232961156)) (node (lf 136902151184567) (lf 8265042150715703230492) (lf 136902151184567) (lf 136902151184567)) (node (lf 990912328639266970) (lf 9150566955237920948296) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249018089) (lf 7674737328758622568468) (lf 17249018089) (lf 17249018089))) (node (node (lf 1302683) (lf 119852807651339) (lf 1302683) (lf 1302683)) (node (lf 11953940565910847266820) (lf 1117009263874179112) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 6913024067) (lf 9371999954911015813216) (lf 6913024067) (lf 6913024067)) (node (lf 3293453) (lf 7305703371390492999706) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 7674737338654227218470) (lf 11074183301)) (node (lf 3288670247) (lf 17046790270) (lf 3288670247) (lf 3288670247)) (node (lf 15906513037) (lf 981884780365135924) (lf 15906513037) (lf 15906513037)) (node (lf 136904835915977) (lf 134704134553680) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 139277) (lf 3219847) (lf 139277) (lf 139277)) (node (lf 35737416622125) (lf 14630469656) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308438262509764628) (lf 8412697182392592056374) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007715) (lf 828747003763834900) (lf 1007715) (lf 1007715))) (node (node (lf 1677910037) (lf 1116978478823964700) (lf 1677910037) (lf 1677910037)) (node (lf 12953510063) (lf 123155772080156) (lf 12953510063) (lf 12953510063)) (node (lf 1810645) (lf 8412697198885266473044) (lf 1810645) (lf 1810645)) (node (lf 2007261) (lf 7674566193072293806102) (lf 2007261) (lf 2007261))) (node (node (lf 106113677910173) (lf 1008906378532012043) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 15704342568) (lf 1630279) (lf 1630279)) (node (lf 59930162274341) (lf 139653681234026) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408153) (lf 7231871362397781671968) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1138699) (lf 3490133) (lf 882806693846089776) (lf 1138699)) (node (lf 15772000427) (lf 109955994943512) (lf 15772000427) (lf 15772000427)) (node (lf 7449731147) (lf 1035944469373550644) (lf 7449731147) (lf 7449731147)) (node (lf 130307900137643) (lf 5682263784414951669772) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 936845490254913676) (lf 9060024331) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1466419) (lf 954848888546983964) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 126456051843126) (lf 2023575) (lf 2023575)) (node (lf 1728691) (lf 6125057704176870785044) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 123154362794024) (lf 1286173) (lf 1286173)) (node (lf 12953526449) (lf 900814488306286632) (lf 12953526449) (lf 12953526449)) (node (lf 17114587355) (lf 126458065109076) (lf 17114587355) (lf 17114587355)) (node (lf 1153061708850118878) (lf 8560081966206000955414) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 2886000675) (lf 1035937874518523976) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 8043600165833586163756) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041038983332) (lf 101165002874900) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277089) (lf 7305793446681575456800) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 8560081973902582349860) (lf 1204357)) (node (lf 125905692565637) (lf 14630838362) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638077641) (lf 116559775957036) (lf 15638077641) (lf 15638077641)) (node (lf 128108608413863) (lf 1103478676735262756) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11611119757) (lf 3424613) (lf 936859785516154954) (lf 11611119757)) (node (lf 97318390243469) (lf 426008) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448521) (lf 15301640244) (lf 14027448521) (lf 14027448521)) (node (lf 1957999) (lf 7305604284502109274124) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465171) (lf 123154362794008) (lf 29139004465171) (lf 29139004465171)) (node (lf 1396180759362191382) (lf 1026906483658752028) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 52232909840411) (lf 8486529200181396406336) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114783975) (lf 8560081965106489327636) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302559) (lf 1026915279751708683) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 1116992771199516712) (lf 14161600707) (lf 14161600707)) (node (lf 15101305041) (lf 9371999951612480929882) (lf 15101305041) (lf 15101305041)) (node (lf 3547567) (lf 6272613645666841002010) (lf 3547567) (lf 3547567)))) (node (node (node (lf 172037) (lf 3440961) (lf 7674638259462424887334) (lf 172037)) (node (lf 10847144912193109426215) (lf 15435874315) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 14832771275) (lf 8634103141776224976940) (lf 14832771275) (lf 14832771275)) (node (lf 57731273498697) (lf 1103509463463952426) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695889) (lf 3359091) (lf 8560226107782356140102) (lf 1695889)) (node (lf 11879702699) (lf 13422362648) (lf 11879702699) (lf 11879702699)) (node (lf 1728659) (lf 8265042165009354391606) (lf 1728659) (lf 1728659)) (node (lf 140203773452495) (lf 1044936278015803404) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 30238247673875) (lf 864776894657298443) (lf 30238247673875) (lf 30238247673875)) (node (lf 16644513974) (lf 8265096193911231774748) (lf 16644513974) (lf 16644513974)) (node (lf 6241869909) (lf 123158724870216) (lf 6241869909) (lf 6241869909)) (node (lf 1040507) (lf 8191264177221939052564) (lf 1040507) (lf 1040507))) (node (node (lf 1318945) (lf 128651921014836) (lf 1318945) (lf 1318945)) (node (lf 15369543875) (lf 14630469672) (lf 15369543875) (lf 15369543875)) (node (lf 15369789603) (lf 126459138850916) (lf 15369789603) (lf 15369789603)) (node (lf 3244303) (lf 936849887898239002) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1237127) (lf 3244363) (lf 8781695105466144456742) (lf 1237127)) (node (lf 57727649128485) (lf 85765396856856) (lf 57727649128485) (lf 57727649128485)) (node (lf 990906280788394124) (lf 12214255668) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 128108541542600) (lf 127555697860712) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 270353) (lf 3441021) (lf 270353) (lf 270353)) (node (lf 91880723694654925561987088) (lf 15033171992) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832804037) (lf 9150566945342316298294) (lf 14832804037) (lf 14832804037)) (node (lf 811059) (lf 8781343814799604269076) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 9060122664) (lf 1269787) (lf 1269787)) (node (lf 17114341535) (lf 125354795368476) (lf 17114341535) (lf 17114341535)) (node (lf 69825498701915) (lf 9150566961834990714964) (lf 69825498701915) (lf 69825498701915)) (node (lf 14093884496544902529118) (lf 7305649325995941199894) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123705863938193) (lf 12214951990) (lf 123705863938193) (lf 123705863938193)) (node (lf 1468229558448218178) (lf 1144050653250650152) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 107598678076771388835266596) (lf 1103463281961631756) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244315) (lf 828755800662294560) (lf 3244315) (lf 3244315)))) (node (node (node (lf 614411) (lf 3440987) (lf 1071957878195994672) (lf 614411)) (node (lf 8633859947400709554314) (lf 128649974317080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 1144030862041055284) (lf 14027448523) (lf 14027448523)) (node (lf 129207851638955) (lf 6272559594774731063308) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3422724115) (lf 85770966892568) (lf 3422724115) (lf 3422724115)) (node (lf 3691405331) (lf 1053928081825529884) (lf 3691405331) (lf 3691405331)) (node (lf 14966907031) (lf 9371999931821271629878) (lf 14966907031) (lf 14966907031)) (node (lf 958549) (lf 7305649324896429572116) (lf 958549) (lf 958549))) (node (node (lf 18143888187405) (lf 126452897726504) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248559281) (lf 11543085096) (lf 17248559281) (lf 17248559281)) (node (lf 9371954918371161129118) (lf 136353669906516) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17249018081) (lf 999900282413105174) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013838499) (lf 13422911560) (lf 12013838499) (lf 12013838499)) (node (lf 5436416071) (lf 100067101294636) (lf 5436416071) (lf 5436416071)) (node (lf 57731273252903) (lf 936830094608564244) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162407) (lf 7453376406470775062560) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286725) (lf 3326247) (lf 828753601907441700) (lf 286725)) (node (lf 12013887651) (lf 1026937269984591883) (lf 12013887651) (lf 12013887651)) (node (lf 7047094345) (lf 8633941012189639344172) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798918) (lf 1103509462121775126) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 3277151) (lf 8560181059691454447664) (lf 1155085)) (node (lf 26941055082509) (lf 981879282806915096) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 14630469684) (lf 14966972619) (lf 14966972619)) (node (lf 1071985919098699946) (lf 7453151215494289850380) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10134659219) (lf 94567328481304) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 7822194192156302082076) (lf 1466515) (lf 1466515)) (node (lf 2040021) (lf 109964048269376) (lf 2040021) (lf 2040021)) (node (lf 2023543) (lf 828753600833699860) (lf 2023543) (lf 2023543))) (node (node (lf 88521223397525) (lf 136348502523944) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197630113) (lf 116553870114856) (lf 141300197630113) (lf 141300197630113)) (node (lf 1585320401457348688) (lf 123159932829786) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3187075) (lf 7674728322658879438870) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 3424565) (lf 1071957877390688292) (lf 1335431)) (node (lf 1026915284114751620) (lf 1144034160575987723) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 8486484153190006341676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805726941351) (lf 1103509463061299236) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647185) (lf 3309929) (lf 1071984267011932264) (lf 647185)) (node (lf 1062946280693907620) (lf 1008906378532012056) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1008921229322158224) (lf 1117019159478976564) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 69826438291503) (lf 7305631306099873546252) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801187861) (lf 1105944) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 8043600157037493141532) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350171) (lf 136352327729216) (lf 122610379350171) (lf 122610379350171)) (node (lf 2039929) (lf 999900282278887444) (lf 2039929) (lf 2039929))) (node (node (lf 6375596059) (lf 100064618266676) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 13422362664) (lf 1613893) (lf 1613893)) (node (lf 17248821409) (lf 125359358771296) (lf 17248821409) (lf 17248821409)) (node (lf 3260681) (lf 6272640667264605274138) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 936849888703545382) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1117021359509012586) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13624713357) (lf 128654404042796) (lf 13624713357) (lf 13624713357)) (node (lf 66527500738633) (lf 1103496269726875696) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433735) (lf 3408249) (lf 1433735) (lf 1433735)) (node (lf 1433771) (lf 1053958868151468056) (lf 1433771) (lf 1433771)) (node (lf 51132995624981) (lf 8412670160794827784246) (lf 51132995624981) (lf 51132995624981)) (node (lf 1144045712696787118) (lf 6124994653782087483412) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1252030385236410391) (lf 981870486713761803) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1400987) (lf 9371900838335818137628) (lf 1400987) (lf 1400987)) (node (lf 15101305051) (lf 126457259802696) (lf 15101305051) (lf 15101305051)) (node (lf 958573) (lf 7231817313704694988822) (lf 958573) (lf 958573))) (node (node (lf 35736342732817) (lf 139647037456436) (lf 35736342732817) (lf 35736342732817)) (node (lf 125908377215173) (lf 1117015860944044072) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772442787) (lf 136354743648356) (lf 15772442787) (lf 15772442787)) (node (lf 3227925) (lf 7453376403172240179226) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4899282961) (lf 3260753) (lf 936849888971980842) (lf 4899282961)) (node (lf 10994466657705893576714) (lf 1053928081825431576) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 1026926274868150324) (lf 1695823) (lf 1695823)) (node (lf 61030076801099) (lf 1103509465343000646) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 5436219409) (lf 3383707) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 15704342552) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728711) (lf 9150593966940080570422) (lf 1728711) (lf 1728711)) (node (lf 2007251) (lf 828750302298767380) (lf 2007251) (lf 2007251))) (node (node (lf 120407194837147) (lf 109960223064104) (lf 120407194837147) (lf 120407194837147)) (node (lf 2089119) (lf 9150638988642703196188) (lf 2089119) (lf 2089119)) (node (lf 12913288357382577569822) (lf 9371954912317672259668) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 17249067255) (lf 7674593214670058078230) (lf 17249067255) (lf 17249067255))) (node (node (lf 1008911880453079196) (lf 981890277923356683) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13893181639) (lf 1008900880973856812) (lf 13893181639) (lf 13893181639)) (node (lf 130307766132933) (lf 134702523580428) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440925) (lf 882806692772347936) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548875) (lf 3244331) (lf 8781397866791225835556) (lf 548875)) (node (lf 29140078370853) (lf 1117009264881107028) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147973) (lf 109962706092076) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608643271) (lf 101165808132128) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 9731940485) (lf 3408225) (lf 1044942878038360132) (lf 9731940485)) (node (lf 11068532857727317475340) (lf 11543085080) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040845519) (lf 1035951066443415604) (lf 16040845519) (lf 16040845519)) (node (lf 7315693613) (lf 8781316788803793485836) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403111059) (lf 105562176487448) (lf 10403111059) (lf 10403111059)) (node (lf 11363716796102272647188) (lf 94568469331996) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101239497) (lf 8265123235300205346880) (lf 15101239497) (lf 15101239497)) (node (lf 8523800679) (lf 8560036929110215540756) (lf 8523800679) (lf 8523800679))) (node (node (lf 121506840682645) (lf 900814488306286603) (lf 121506840682645) (lf 121506840682645)) (node (lf 5033730115) (lf 128649974415400) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212113) (lf 8634103167064992415834) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260675) (lf 7674737329858134196246) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3359031) (lf 8560181053094384680996) (lf 1597579)) (node (lf 30239321546787) (lf 1144037459110920203) (lf 30239321546787) (lf 30239321546787)) (node (lf 14698504387) (lf 9371927868729675431980) (lf 14698504387) (lf 14698504387)) (node (lf 9076870068535266394278) (lf 134702523793446) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647199) (lf 3457387) (lf 7674755369545411149892) (lf 647199)) (node (lf 1433647) (lf 1144014369366392856) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 1144042956669141044) (lf 5704933395) (lf 5704933395)) (node (lf 13503584176538181550126) (lf 7305658327697637818380) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 85771907383428) (lf 139647037456408) (lf 85771907383428) (lf 85771907383428)) (node (lf 12282290327) (lf 7379562406379015110684) (lf 12282290327) (lf 12282290327)) (node (lf 999920078253867210) (lf 116561655005256) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 206716307144808) (lf 8191237155624174780436) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1319071) (lf 116553870114827) (lf 1319071) (lf 1319071)) (node (lf 55531042021381) (lf 1035944469373550632) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913040483) (lf 126458870415456) (lf 6913040483) (lf 6913040483)) (node (lf 3195149) (lf 6494019610548032061466) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3227975) (lf 7305793449980110340134) (lf 10000375941)) (node (lf 26940786663461) (lf 16644137080) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906513093) (lf 139649520484396) (lf 15906513093) (lf 15906513093)) (node (lf 13282196222757367775272) (lf 134703463465030) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1695919) (lf 3506553) (lf 1695919) (lf 1695919)) (node (lf 1958063) (lf 1008926169741606936) (lf 1958063) (lf 1958063)) (node (lf 12544308438262509879316) (lf 9150539923744552026166) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 974947) (lf 7674521155976508391444) (lf 974947) (lf 974947))) (node (node (lf 12282224791) (lf 10469212171) (lf 12282224791) (lf 12282224791)) (node (lf 1581231) (lf 9150566931048665137180) (lf 1581231) (lf 1581231)) (node (lf 15101305045) (lf 136352864600136) (lf 15101305045) (lf 15101305045)) (node (lf 2105581) (lf 828750302432985110) (lf 2105581) (lf 2105581))) (node (node (lf 87045020344130017658339344) (lf 954863182198259723) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15369543813) (lf 1117018059967332392) (lf 15369543813) (lf 15369543813)) (node (lf 59930162520101) (lf 136354877866086) (lf 59930162520101) (lf 59930162520101)) (node (lf 3277079) (lf 7305649331493499338784) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1188989886728896516) (lf 3391829) (lf 7305793452179133595690) (lf 1188989886728896516)) (node (lf 129204361732267) (lf 94560953106456) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449747535) (lf 1144024264971190324) (lf 7449747535) (lf 7449747535)) (node (lf 109412288167125515646877738) (lf 1103509466953613406) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 11879587985) (lf 3506559) (lf 11879587985) (lf 11879587985)) (node (lf 864788446912544912) (lf 774704900767809564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1826967) (lf 125356540198966) (lf 1826967) (lf 1826967)) (node (lf 2023603) (lf 8191075026037589147668) (lf 2023603) (lf 2023603))) (node (node (lf 14698143899) (lf 116557561364520) (lf 14698143899) (lf 14698143899)) (node (lf 21475368992) (lf 9372062967922403770396) (lf 21475368992) (lf 21475368992)) (node (lf 17114603743) (lf 9150611997831264501844) (lf 17114603743) (lf 17114603743)) (node (lf 140204310388959) (lf 7231916392896497319958) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1335331) (lf 954873081225707592) (lf 1335331) (lf 1335331)) (node (lf 15503843527) (lf 1116987273641361452) (lf 15503843527) (lf 15503843527)) (node (lf 9003074085041039229092) (lf 720657312494387220) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178785) (lf 999900283084193824) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 9518817198302440800260) (lf 3457325) (lf 7453250307880231714852) (lf 9518817198302440800260)) (node (lf 55528894275589) (lf 1026940570868416602) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027399365) (lf 8412670155297269645356) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777063) (lf 1103509462792863776) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95118293049477) (lf 3539297) (lf 999907981276201030) (lf 95118293049477)) (node (lf 95119232770189) (lf 119852807651352) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513254010252492816) (lf 1144037459110920244) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1941733) (lf 6051225687487578062860) (lf 1941733) (lf 1941733))) (node (node (lf 14161240211) (lf 116557561364504) (lf 14161240211) (lf 14161240211)) (node (lf 1396180759362289702) (lf 954848888547082268) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 136354475966664) (lf 8412724209487914467392) (lf 136354475966664) (lf 136354475966664)) (node (lf 16712130791) (lf 7305703368091958116372) (lf 16712130791) (lf 16712130791))) (node (node (lf 990879889489084556) (lf 981879282806915083) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161584323) (lf 954863182198259752) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490641) (lf 9150621008329054142554) (lf 141302345490641) (lf 141302345490641)) (node (lf 3416479) (lf 8191291199919214952470) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7305676356389798494246) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 15301959780) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314768067) (lf 123156845821996) (lf 129207314768067) (lf 129207314768067)) (node (lf 9076870067985174806694) (lf 1103496269055787046) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187975) (lf 3309935) (lf 8560289157077627813956) (lf 1187975)) (node (lf 3154468903) (lf 12885426200) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 8412580088802280210486) (lf 14295916691) (lf 14295916691)) (node (lf 131407411994799) (lf 7305703363693911605260) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 954848892909928580) (lf 85770967089180) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12886417590) (lf 8633977032190565351452) (lf 12886417590) (lf 12886417590)) (node (lf 999919527894007962) (lf 9371927884122838220872) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17249018041) (lf 8191246162823429537812) (lf 17249018041) (lf 17249018041))) (node (node (lf 14966579355) (lf 125353386082356) (lf 14966579355) (lf 14966579355)) (node (lf 13490495683) (lf 1144030862041055272) (lf 13490495683) (lf 13490495683)) (node (lf 15504023779) (lf 136354475212896) (lf 15504023779) (lf 15504023779)) (node (lf 3326221) (lf 7453277323980437848090) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 8191246172719034187814) (lf 13221666949)) (node (lf 57727649128487) (lf 1144050653854679160) (lf 57727649128487) (lf 57727649128487)) (node (lf 14832672909) (lf 1008906378532012084) (lf 14832672909) (lf 14832672909)) (node (lf 136904835899593) (lf 114361558327376) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2214731789) (lf 3375485) (lf 2214731789) (lf 2214731789)) (node (lf 35737416622121) (lf 1117012562409111576) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916741) (lf 8486484158687564480566) (lf 14295916741) (lf 14295916741)) (node (lf 1007699) (lf 7453178241490100633620) (lf 1007699) (lf 1007699))) (node (node (lf 2214797335) (lf 1144000075715018763) (lf 2214797335) (lf 2214797335)) (node (lf 12953510047) (lf 9150593952646429409308) (lf 12953510047) (lf 12953510047)) (node (lf 14832803997) (lf 8486484175180238897236) (lf 14832803997) (lf 14832803997)) (node (lf 1941725) (lf 8560009908611962896406) (lf 1941725) (lf 1941725))) (node (node (lf 123705863954589) (lf 1026920777309929483) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630151028807) (lf 1117021358502264872) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076773038304280644) (lf 9372063010803357253738) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490073) (lf 7305658338692754096160) (lf 3490073) (lf 3490073)))) (node (node (node (lf 106507) (lf 3539285) (lf 891813893100847152) (lf 106507)) (node (lf 11745452195) (lf 116553870016536) (lf 11745452195) (lf 11745452195)) (node (lf 6375989319) (lf 1053958868151468084) (lf 6375989319) (lf 6375989319)) (node (lf 131407411962059) (lf 5903624713299868942348) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1204243) (lf 9060122635) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 981870486713860124) (lf 3691421747) (lf 3691421747)) (node (lf 14967005383) (lf 9371981917422762115126) (lf 14967005383) (lf 14967005383)) (node (lf 1108019663920054450) (lf 6493992585651732906004) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143888236565) (lf 123151745089547) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526433) (lf 954857684640038952) (lf 12953526433) (lf 12953526433)) (node (lf 14967070879) (lf 9371981933915436531796) (lf 14967070879) (lf 14967070879)) (node (lf 17249067257) (lf 882806692101259286) (lf 17249067257) (lf 17249067257))) (node (node (lf 3422871587) (lf 1053952273028038728) (lf 3422871587) (lf 3422871587)) (node (lf 57729259987013) (lf 8264961094718503436332) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 1103489670777962516) (lf 1892455) (lf 1892455)) (node (lf 3326241) (lf 7674728328156437577760) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 882806693040783396) (lf 1335429)) (node (lf 94569074278532) (lf 14630469643) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044949476249747652) (lf 9150539918246993887276) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407143526599) (lf 134702523777060) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 6346382602072256233604) (lf 3457381) (lf 1044946176573243466) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 136347495333912) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101206735) (lf 1117018059967332404) (lf 15101206735) (lf 15101206735)) (node (lf 69826438324327) (lf 7453178237092054122508) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 46732801122323) (lf 123151744958475) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107957927) (lf 10469408796) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961290) (lf 8634103152771341254720) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2089207) (lf 882806691967041556) (lf 2089207) (lf 2089207))) (node (node (lf 2214846491) (lf 1053936877918584843) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 1008911876090232872) (lf 15235342531) (lf 15235342531)) (node (lf 15101304993) (lf 136354072559706) (lf 15101304993) (lf 15101304993)) (node (lf 3383707) (lf 828750302701420570) (lf 3383707) (lf 3383707)))) (node (node (node (lf 303109) (lf 3506497) (lf 8560081975002093977638) (lf 303109)) (node (lf 10847144912193109418018) (lf 15436177510) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15906513099) (lf 125355869110316) (lf 15906513099) (lf 15906513099)) (node (lf 57731273498665) (lf 134702523875376) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1302667) (lf 3391859) (lf 8560289158177139441734) (lf 1302667)) (node (lf 11879702695) (lf 1144024264971190296) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 109963377180726) (lf 14698569923) (lf 14698569923)) (node (lf 140203773452463) (lf 7305793435686459179020) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 30238650343447) (lf 864776899690758172) (lf 30238650343447) (lf 30238650343447)) (node (lf 136352328261814) (lf 8412670146501176623132) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869853) (lf 9371954905720602493000) (lf 6241869853) (lf 6241869853)) (node (lf 1007723) (lf 8191291198819703324692) (lf 1007723) (lf 1007723))) (node (node (lf 35736342749213) (lf 128652189450292) (lf 35736342749213) (lf 35736342749213)) (node (lf 125908377182403) (lf 1117012562409111592) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772475619) (lf 9371981942711529554020) (lf 15772475619) (lf 15772475619)) (node (lf 3260687) (lf 1044936278955327514) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1368199) (lf 3342667) (lf 828759099868315690) (lf 1368199)) (node (lf 7046766629) (lf 819740897712504856) (lf 7046766629) (lf 7046766629)) (node (lf 1062963874826322060) (lf 1116992771199516724) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1117020816129425608) (lf 1103490773510832196) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 401425) (lf 3473789) (lf 401425) (lf 401425)) (node (lf 11215841098488869093392) (lf 1053967664244621336) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832803989) (lf 9371927874227233570870) (lf 14832803989) (lf 14832803989)) (node (lf 679987) (lf 6051252713483388846100) (lf 679987) (lf 679987))) (node (node (lf 10404098780955983101962) (lf 3489988619) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1499311) (lf 9150611967044938924060) (lf 1499311) (lf 1499311)) (node (lf 69825498701903) (lf 9371927890719907987540) (lf 69825498701903) (lf 69825498701903)) (node (lf 1720444884832141422) (lf 7674584207470803320854) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 123708011454621) (lf 1116992772206690358) (lf 123708011454621) (lf 123708011454621)) (node (lf 1468229558850879559) (lf 819749693805723692) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 107598678076773038304034852) (lf 1103472078054785036) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3277083) (lf 7305676353091263610912) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1155211) (lf 3473755) (lf 7305793455477668479024) (lf 1155211)) (node (lf 1417261) (lf 327704) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 1008926169741606964) (lf 14027448519) (lf 14027448519)) (node (lf 1071986469458690250) (lf 6493920523659648335884) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5570207763) (lf 85763786211339) (lf 5570207763) (lf 5570207763)) (node (lf 1499315) (lf 10469310492) (lf 1499315) (lf 1499315)) (node (lf 16577716375) (lf 136351656640566) (lf 16577716375) (lf 16577716375)) (node (lf 958517) (lf 7674584206371291693076) (lf 958517) (lf 958517))) (node (node (lf 10478164982626875818004) (lf 126453166161960) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 17248559265) (lf 1116987273641295912) (lf 17248559265) (lf 17248559265)) (node (lf 1843297) (lf 139652204838996) (lf 1843297) (lf 1843297)) (node (lf 17249018049) (lf 1044936278686892054) (lf 17249018049) (lf 17249018049))) (node (node (lf 15235063971) (lf 1117002667811340360) (lf 15235063971) (lf 15235063971)) (node (lf 7047028807) (lf 9150404810258172526636) (lf 7047028807) (lf 7047028807)) (node (lf 61029808365639) (lf 1103509461987557396) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211559) (lf 7674737335355692335136) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548869) (lf 3457321) (lf 7305658340891777351716) (lf 548869)) (node (lf 15235113123) (lf 14228185172) (lf 15235113123) (lf 15235113123)) (node (lf 12101532530700077023300) (lf 105564659515436) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 108203214782563847118798886) (lf 1103490770692259866) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 80999653353768227677749252) (lf 3318163) (lf 8560226095687728234544) (lf 80999653353768227677749252)) (node (lf 59926672416805) (lf 1008900880973791256) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714443) (lf 1117012562409111604) (lf 16040714443) (lf 16040714443)) (node (lf 1941613) (lf 7674512144379207122956) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 9060122648) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 8043555121041219354652) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843401) (lf 8043735284817523802176) (lf 1843401) (lf 1843401)) (node (lf 8523817079) (lf 7305658332095684329492) (lf 8523817079) (lf 8523817079))) (node (node (lf 88521223397517) (lf 139647305891880) (lf 88521223397517) (lf 88521223397517)) (node (lf 1153027619828400288) (lf 119852807651368) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1585320401457348640) (lf 9150593986731289870426) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195139) (lf 8191237156723686408214) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3473717) (lf 7305793448880598712356) (lf 1597575)) (node (lf 125355869642884) (lf 15033491552) (lf 125355869642884) (lf 125355869642884)) (node (lf 13893198019) (lf 8634058105779951190060) (lf 13893198019) (lf 13893198019)) (node (lf 131407143297191) (lf 1044925281758674980) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253963) (lf 3359083) (lf 7674737355146901635140) (lf 253963)) (node (lf 1062946280693907596) (lf 1026920777309929496) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 1144040757645852724) (lf 1728595) (lf 1728595)) (node (lf 13503584176538450182190) (lf 6272631652368769122316) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 83418980732527781374738436) (lf 196619) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802102669479) (lf 8412535038512355262492) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066907) (lf 139650862661696) (lf 122610245066907) (lf 122610245066907)) (node (lf 1693419988264583272) (lf 1044936278552674324) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6375596055) (lf 105557411659787) (lf 6375596055) (lf 6375596055)) (node (lf 46734143692867) (lf 981901273039798312) (lf 46734143692867) (lf 46734143692867)) (node (lf 141302345375905) (lf 9150612004428334268512) (lf 141302345375905) (lf 141302345375905)) (node (lf 3293449) (lf 828753601236353050) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 999900283486847014) (lf 2483200005)) (node (lf 1035927981061849222) (lf 1117021359777448042) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832722061) (lf 9150638997438796218412) (lf 14832722061) (lf 14832722061)) (node (lf 66527500738601) (lf 1103509463866605616) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1695879) (lf 3424633) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 14227767320) (lf 16040452267) (lf 16040452267)) (node (lf 46734814781461) (lf 8486457137089800208438) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144045712428351662) (lf 828744804740546580) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1252030385236402194) (lf 1008892084880637963) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 12013887643) (lf 8265123215508996046876) (lf 12013887643) (lf 12013887643)) (node (lf 14832853205) (lf 128656283091016) (lf 14832853205) (lf 14832853205)) (node (lf 893021) (lf 7305604289999667413014) (lf 893021) (lf 893021))) (node (node (lf 53330676293661) (lf 139646432870411) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571875973) (lf 1035953265466703912) (lf 125907571875973) (lf 125907571875973)) (node (lf 8634112179769926238370) (lf 139653278580836) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162391) (lf 7674737332057157451802) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4899282969) (lf 3293521) (lf 999900283755282474) (lf 4899282969)) (node (lf 90068884478223274941366282) (lf 10469212184) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 12885426228) (lf 5436465227) (lf 5436465227)) (node (lf 61030076604459) (lf 1103512763877933126) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715085) (lf 3408255) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 16643981336) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728663) (lf 9371954895824997842998) (lf 1728663) (lf 1728663)) (node (lf 2007219) (lf 7231844334202947633172) (lf 2007219) (lf 2007219))) (node (node (lf 10537361555) (lf 109960491499560) (lf 10537361555) (lf 10537361555)) (node (lf 1144019870683611294) (lf 9371999917527620468764) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 15101321435) (lf 8486529211176512684116) (lf 15101321435) (lf 15101321435)) (node (lf 141304358887647) (lf 8191102048734865047574) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8265006124671624773776) (lf 12886007872) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127007486189767) (lf 1026915279751774252) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307766132901) (lf 101164466003980) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473693) (lf 891813892027105312) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 286739) (lf 3309867) (lf 828755800930730020) (lf 286739)) (node (lf 55528357437477) (lf 1144030862645379156) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027399367) (lf 9371846803936382615596) (lf 14027399367) (lf 14027399367)) (node (lf 128108608643239) (lf 134702523744288) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 95118293082253) (lf 3440993) (lf 1071964475802632260) (lf 95118293082253)) (node (lf 11068532859376786243596) (lf 1116987273641295896) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1712209) (lf 1053965465221333044) (lf 1712209) (lf 1712209)) (node (lf 15906726117) (lf 7231799293808627335180) (lf 15906726117) (lf 15906726117))) (node (node (lf 12013723795) (lf 109960223064088) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460461588500) (lf 9150359765465805717532) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711950549) (lf 8412697187890150195264) (lf 16711950549) (lf 16711950549)) (node (lf 8523800631) (lf 828755799856988180) (lf 8523800631) (lf 8523800631))) (node (node (lf 121506840682637) (lf 900814492802809900) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033746499) (lf 426024) (lf 5033746499) (lf 5033746499)) (node (lf 15101321425) (lf 125358956118106) (lf 15101321425) (lf 15101321425)) (node (lf 3318163) (lf 8191246163922941165590) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3408183) (lf 8560226089090658467876) (lf 1335443)) (node (lf 30239724216359) (lf 1053967664244621323) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772246211) (lf 8412724198492798189612) (lf 15772246211) (lf 15772246211)) (node (lf 8781695141208057757862) (lf 1103489671985922086) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647215) (lf 3539307) (lf 8560199085085080240196) (lf 647215)) (node (lf 3288719403) (lf 1008911876090232856) (lf 3288719403) (lf 3288719403)) (node (lf 1745107) (lf 16643981364) (lf 1745107) (lf 1745107)) (node (lf 110621361574202983892762670) (lf 828755799320117260) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 954848892909928580) (lf 139646432641035) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16577388695) (lf 8412580074508629049372) (lf 16577388695) (lf 16577388695)) (node (lf 999920078253867162) (lf 8265123239698251857992) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 141303956300009) (lf 8560172037099036901396) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14966595743) (lf 116557561364532) (lf 14966595743) (lf 14966595743)) (node (lf 11953868501719538221060) (lf 1053958868151468072) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7181475939) (lf 128657893703776) (lf 7181475939) (lf 7181475939)) (node (lf 3244301) (lf 828755800259641370) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3260743) (lf 7674728331454972461094) (lf 11074117765)) (node (lf 2751782949) (lf 17046757502) (lf 2751782949) (lf 2751782949)) (node (lf 14027366541) (lf 9372062976718496792620) (lf 14027366541) (lf 14027366541)) (node (lf 136904835916005) (lf 108864000188486) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7600842271574581133446) (lf 3539321) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 1026940568519524376) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 9371900852629469298742) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974931) (lf 8191029990041315360788) (lf 974931) (lf 974931))) (node (node (lf 819742003734659206) (lf 10470121500) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581215) (lf 8412724189696705167388) (lf 1581215) (lf 1581215)) (node (lf 1843421) (lf 139651399532616) (lf 1843421) (lf 1843421)) (node (lf 2105565) (lf 7231844335302459260950) (lf 2105565) (lf 2105565))) (node (node (lf 87046200935750735069642768) (lf 981884783385329718) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182341) (lf 1144039658134208552) (lf 125908377182341) (lf 125908377182341)) (node (lf 55531981545509) (lf 139653412798566) (lf 55531981545509) (lf 55531981545509)) (node (lf 3293463) (lf 6494001599448057430048) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1188989886728962052) (lf 3424597) (lf 7453376411968333201450) (lf 1188989886728962052)) (node (lf 11611234467) (lf 3489988632) (lf 11611234467) (lf 11611234467)) (node (lf 5302214727) (lf 981901273039798324) (lf 5302214727) (lf 5302214727)) (node (lf 109412288176132714901618730) (lf 1103512766159634536) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 14027071633) (lf 3539327) (lf 14027071633) (lf 14027071633)) (node (lf 105564995960976) (lf 85765396955164) (lf 105564995960976) (lf 105564995960976)) (node (lf 2023623) (lf 9150611981338590085174) (lf 2023623) (lf 2023623)) (node (lf 1859795) (lf 8560009907512451268628) (lf 1859795) (lf 1859795))) (node (node (lf 14698111123) (lf 119852807553035) (lf 14698111123) (lf 14698111123)) (node (lf 175926222913568) (lf 819749693805658152) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202833862863) (lf 9371972926716181774420) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114783983) (lf 7305703369191469744150) (lf 17114783983) (lf 17114783983))) (node (node (lf 2617548835) (lf 1008916276754251848) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 1144008871808237612) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003056068993060733092) (lf 1103473178103300116) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211553) (lf 1044936279357980704) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1106053) (lf 3522861) (lf 828759099465662500) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 1026940568519524363) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035269) (lf 8486457131592242069548) (lf 128107132035269) (lf 128107132035269)) (node (lf 135805324288199) (lf 1103473179177041956) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10537246853) (lf 3375461) (lf 1044943977549987910) (lf 10537246853)) (node (lf 130303739125925) (lf 123151745187864) (lf 130303739125925) (lf 130303739125925)) (node (lf 1513262256791076880) (lf 1035953265466703924) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 15906676909) (lf 6272586616372495335436) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 119855827861528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1396180759362289686) (lf 981870486713958428) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1794139) (lf 123158187999296) (lf 1794139) (lf 1794139)) (node (lf 2040055) (lf 7453277320681902964756) (lf 2040055) (lf 2040055))) (node (node (lf 990878240020267148) (lf 1008900883591462956) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235326147) (lf 1026920777309929512) (lf 15235326147) (lf 15235326147)) (node (lf 123710025113761) (lf 128657491050586) (lf 123710025113761) (lf 123710025113761)) (node (lf 3449251) (lf 8560226081394077073430) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3375425) (lf 828759099599880230) (lf 1089541)) (node (lf 10846928735012546469922) (lf 1053968765970890854) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 8634058124478159274122) (lf 9150593961442522431532) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908841) (lf 1103509463195516966) (lf 1908841) (lf 1908841))) (node (node (lf 1302673) (lf 3342703) (lf 8191264204709729747014) (lf 1302673)) (node (lf 7449468971) (lf 1008916274136809496) (lf 7449468971) (lf 7449468971)) (node (lf 1794259) (lf 105565330604086) (lf 1794259) (lf 1794259)) (node (lf 140203773485263) (lf 891813890684928012) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 116558702747780) (lf 85765396856843) (lf 116558702747780) (lf 116558702747780)) (node (lf 136352328261814) (lf 109961632350236) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810525) (lf 8486511190180933402696) (lf 1810525) (lf 1810525)) (node (lf 16712016057) (lf 8560181044298291658772) (lf 16712016057) (lf 16712016057))) (node (node (lf 1302679) (lf 125351036878859) (lf 1302679) (lf 1302679)) (node (lf 125907571876035) (lf 1008926169741606952) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772459235) (lf 139653010145376) (lf 15772459235) (lf 15772459235)) (node (lf 3162383) (lf 891813891624452122) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3162443) (lf 8560181054193896308774) (lf 13221798021)) (node (lf 7046766631) (lf 85764591550488) (lf 7046766631) (lf 7046766631)) (node (lf 15906414733) (lf 1026920777309929524) (lf 15906414733) (lf 15906414733)) (node (lf 1117020816129425608) (lf 134705074077790) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3288473613) (lf 3391869) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605737) (lf 1144034160575987736) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916693) (lf 8634058111277509328950) (lf 14295916693) (lf 14295916693)) (node (lf 1007667) (lf 7674539170375017906196) (lf 1007667) (lf 1007667))) (node (node (lf 2214797333) (lf 94560953106443) (lf 2214797333) (lf 2214797333)) (node (lf 17114341559) (lf 8486529180390187106332) (lf 17114341559) (lf 17114341559)) (node (lf 1810589) (lf 8634058127770183745620) (lf 1810589) (lf 1810589)) (node (lf 140753864851676) (lf 828752501456273430) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 123708011454623) (lf 12214919222) (lf 123708011454623) (lf 123708011454623)) (node (lf 1468216364308684866) (lf 16643981352) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 107598678076773038304280612) (lf 139654620758136) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162395) (lf 7674593220167616217120) (lf 3162395) (lf 3162395)))) (node (node (node (lf 221195) (lf 3359067) (lf 936849889374634032) (lf 221195)) (node (lf 15772016811) (lf 123151745089560) (lf 15772016811) (lf 15772016811)) (node (lf 7449731143) (lf 14227767348) (lf 7449731143) (lf 7449731143)) (node (lf 131407411962027) (lf 6051198665889813790732) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1543675923) (lf 109960223064075) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 1008892084880736284) (lf 3557187619) (lf 3557187619)) (node (lf 14161600663) (lf 128655075131446) (lf 14161600663) (lf 14161600663)) (node (lf 991349) (lf 828752501322055700) (lf 991349) (lf 991349))) (node (node (lf 18143888236557) (lf 125353386082344) (lf 18143888236557) (lf 18143888236557)) (node (lf 17248559289) (lf 981879282806915112) (lf 17248559289) (lf 17248559289)) (node (lf 140202699612367) (lf 128657088397396) (lf 140202699612367) (lf 140202699612367)) (node (lf 17249067233) (lf 891813891356016662) (lf 17249067233) (lf 17249067233))) (node (node (lf 11208532131) (lf 13422878792) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 8412535047308448284716) (lf 4899528773) (lf 4899528773)) (node (lf 61029942616135) (lf 1103490770289606676) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195173) (lf 8560172043696106668064) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 891813892295540772) (lf 1597573)) (node (lf 125355869642914) (lf 14630871130) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 9371900847131911159852) (lf 1663051) (lf 1663051)) (node (lf 131407143526567) (lf 1103489671851704356) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 139275) (lf 3506533) (lf 999913478834339920) (lf 139275)) (node (lf 130304007577741) (lf 139646432870424) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206729) (lf 1144039658134208564) (lf 15101206729) (lf 15101206729)) (node (lf 61030076833839) (lf 6272613637970259607564) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 29139004497941) (lf 125353386082328) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957911) (lf 1116978477548339228) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 125357211287616) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023655) (lf 891813891221798932) (lf 2023655) (lf 2023655))) (node (node (lf 2214846487) (lf 11543085067) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 1026926274868150312) (lf 14161633475) (lf 14161633475)) (node (lf 123709890896033) (lf 139652607492186) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178761) (lf 7305631313796454940698) (lf 3178761) (lf 3178761)))) (node (node (node (lf 565253) (lf 3522881) (lf 882806693175001126) (lf 565253)) (node (lf 100617059360931) (lf 1117019160485757030) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027415693) (lf 9150611975841031946284) (lf 14027415693) (lf 14027415693)) (node (lf 66527500755017) (lf 1103489672657010736) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433739) (lf 3424627) (lf 8191291228506517274698) (lf 1433739)) (node (lf 1450159) (lf 981901273039798296) (lf 1450159) (lf 1450159)) (node (lf 14698569875) (lf 9371846809433940754486) (lf 14698569875) (lf 14698569875)) (node (lf 1144045712696983758) (lf 7674728317161321299980) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10256632915856673923090) (lf 954848891969896476) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 16644571321) (lf 8634031075386093895708) (lf 16644571321) (lf 16644571321)) (node (lf 6510321749) (lf 8486529204579442917448) (lf 6510321749) (lf 6510321749)) (node (lf 1007707) (lf 8560226080294565445652) (lf 1007707) (lf 1007707))) (node (node (lf 53330676293663) (lf 425995) (lf 53330676293663) (lf 53330676293663)) (node (lf 14295834821) (lf 1026943867054456872) (lf 14295834821) (lf 14295834821)) (node (lf 15504007363) (lf 128658162139236) (lf 15504007363) (lf 15504007363)) (node (lf 3293455) (lf 7305793443383040573466) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1630343) (lf 3178833) (lf 7305703380186586021930) (lf 1630343)) (node (lf 7046832169) (lf 900805692213133336) (lf 7046832169) (lf 7046832169)) (node (lf 1062970472298791052) (lf 1144014369366392884) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 136355080093896) (lf 1103509465208782916) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 663569) (lf 3506557) (lf 663569) (lf 663569)) (node (lf 11215908654132681310224) (lf 15301640216) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14295802005) (lf 8412724203990356328502) (lf 14295802005) (lf 14295802005)) (node (lf 111830139851395718072385586) (lf 6125039689778361270292) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590831888008332066826) (lf 9328558120) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1499295) (lf 9371972895929856196636) (lf 1499295) (lf 1499295)) (node (lf 69825498701855) (lf 8412724220483030745172) (lf 69825498701855) (lf 69825498701855)) (node (lf 1720444884832141406) (lf 828753600967917590) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 123708011454609) (lf 1144014369970962486) (lf 123708011454609) (lf 123708011454609)) (node (lf 1468229558850871362) (lf 864785690750517292) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 128108474425541) (lf 1103473177566429196) (lf 128108474425541) (lf 128108474425541)) (node (lf 3326235) (lf 7231916398394055458848) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1269899) (lf 3490139) (lf 7674728336952530599984) (lf 1269899)) (node (lf 26941055131685) (lf 94561490010136) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 1026940568519524404) (lf 14966989007) (lf 14966989007)) (node (lf 1071986469458690218) (lf 828743704692031500) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1812127763) (lf 85771235328024) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 1116978477548240924) (lf 12282388643) (lf 12282388643)) (node (lf 1108007568218308758) (lf 139650191573046) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2040053) (lf 8191093040436098662420) (lf 2040053) (lf 2040053))) (node (node (lf 10478164982626875817996) (lf 128652189450280) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115288670369) (lf 1144008871808172072) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690051153) (lf 9372062998708729348180) (lf 53332690051153) (lf 53332690051153)) (node (lf 17248821441) (lf 1071957876451164182) (lf 17248821441) (lf 17248821441))) (node (node (lf 11476983971) (lf 1144024265575612488) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 9371765739143089799212) (lf 57729796874309) (lf 57729796874309)) (node (lf 56631493189671) (lf 134702523662358) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227943) (lf 8560181050895361425440) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p42477 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x217c24c525197a22f4c34e8bd8a49f1004249524d81760334175524b891a0b2c36252498072022a923c0bb05dd49168ec880ca45303742379228a487119c1c7924187f60f6291bd237016148fe42f8494a47b0fec1ee523b890e1b1291cc2cd0d8948de3dd9235a3b201b2919c5a309491f063e080b0a46305540a0522f816e0324175522d8b06169a915d1d910c548a612f83fd0f15489e3c983dca44b1edc058522384fa0b72113c2270471488606486c4a3f71cdc19c48bd91b222f436f4803a3f6200a90fc24f007a01a290ed1d9103946460aa80db04a60ac48c8521b807e100c03551c38b0612628c8d1c3110e200c11b800f000a46428e1c7a70f9e470a8dcd1b90475486605b80c905dd485e13e82e6a42b1f2c3ed47b9802a02c43dc8786901f221c4075213819a1292422c8c1108948460fc82a6a3bf04148ef4853906a214a3fdc7fb0161483e0278295241b07e410e45a7816212642d387b6a4172b141b8520981d20b9a8d4c1f72351481e8ec87aea2f301748bc426580f20992902c261100e232a8f6c6f723d9480e16b8370a40303b417751ff90d220d43da51fd901e47ee44387b2a3f303a414d82e6a3ef03b415e82eea3a701f4074829b23a52b16463883a8f1f1e3c4344a6594ca047c0918b3e94cb2b140928a64a3eb0af412147298e5247ce3a488c511b2235a403c8b9100d1cae37b84a90a761caa3ccc79910e545e615e9178a3e344b42c351ef8a120cea8f6c7070e5147ae473887991b221e2463c8c9118d1efe3df80b090db236443647958f2a1d228d8c0e7236147a624086c491c723944719164a3cf120406751e5891a15ea8f1c1f7043945f605b80bd22f9478605d86c4a3bf016c0db8323029d20264688808a3bb0da416f47ff91821ffa8edc7f123b323043d151d584a647528ebc0ef0b4607a240dc6fd0612458c394480b9016206c16e51d5807601a23d6c8d30f5943968c082dc8f3b1b7c3a490e511751d7e3ce875ea3a7013c04e51d191a6202a8dcd1b90ffd46ce0ce8177016202243fdc7b711a21eaa3c9c8530f1f02c43c987c08f0b1fec40187850f1e1e7c42891b2a39f1eec058478b81621edc3dd87850f161e7c42691b3a36601b28e6c8c11099472e401888710a147260f98238a38f18048e2c38f07bd470e0348003027d470604382db0f5a206e469881aa37f020c8dec47b019d46ee8dd80b0a36f46dc05847cb91821f2a8ddc7cb237323043dd51b78f7a1f3409f51b581621eec3c587cb028d207e3c7881ea367001c1ec51b180fa062c8be47c791a21f1a8d7c21117d546b601e80db02aa46ae034917f816245fc3cf51a98592017419082428fbb22cc3ee518da31a1fea8d3c1a3027d46961648330a34723443fd47d991a61f62424c8d11091468605887bb233f1e2c42683d68f73234c3dc519d8f7202c28cdc7ed039d466607f919781621eec8cac78b0f9605028c9c105029d464609f8069231f1f1c8c6c8d10f3d1f0e46987c2a20f020c883518b8f1e200a8c4d11f09fd461e47388a991b222a2113c80301621e3c3df421f843e0074113518583e608da8c1c2db230302c440c917f91a21eda8bec04d013945ee02e82c922f307dc121517789be04ca8bac05d059207dc12251738e0e1d748b8d0d30e4d45be00f803304392356386875d0f3b238c3ce883391aa1d223cdc79b106545b610082030de944e62ab91388e571334439872b0f331e64466516b8a82070c2c351698122118a8b3c7090c7e1c9a8b2c707229d458e462882391b2208a3cbc8c70f2e20ec1b55161859e0daa8a8c7490b12454446b515f91221e648aec83d06d9456e8848034a2b31c3c3af515783920db28aac837105b2394416515390da454646c888ca29f1cec3af4825904a0db43cb883aa29b238c4728820a2970c2c885c749221620928a4c6f70e55451e17a8231062922fe45f86dea28b1f94437c8c910dd21de43b88e50fc11f563cc87d4a28721ac8a0c8e510ed44fe3f2913d9192209289dc5570122076c0ca513983b202440ca51378dc643a289ac2c304f544ce2a9869507921162898c6910a9210c422c512f8b0a44b646388c9111d44ae3ba8738a2531c3c18a512783f607e41a451258692448e04081f9058a09ea890c1090259447e0418483073210da88ec12d005e088a88dc7790ead446605d80cb03c5445e02f871f07dd445642787cd91661f32889c3ef0c1a185c37a51118182031c01a510f8df21774886c7491136442e46488daa21307ec0fe86f4a20f121421b51058e6e1452881c48d019d44062a7845ea1ff119c24b50fd8ab61622441c8d1110543ee082812ea1f3153c23141eb816a030c0f341e583d602dc0f250f78b2e43d623f84a4a1e70bbc06481e6a1e303b41bf82eea1df124c42485a791a2217a2cfc2c10d8d16562d3859f0ead16362ca858d0ead43b623e805f08120e441f750c78e920dac46b88d910711e5646d8797104a235c3ca88c5218d43ae37290e98aae1d5a873c74910ee439647288d4a1c71bdc39485d721c3231444cc8d91131437e37290dd8d32436e2a78756a1b3189c86250d78a72147a86ac6f70e0e1cec31886350c6e1a6c394875d21a7230c868c8e511c5433e08a8170a19b1bdc385872aa19712cc25a8034a1931bdc863c72b0da20c22862c1ff0586092a393c6f70e4d) (q (ReplayFast.packedGroup 6 0xfdc1ec9345a4b601aa9a1c10d24fd4d062b884b70a594cfe34c84608a4f149c867533d817602e496085bd0d894cee15f82eaa673021c3f781cea66f12dc2a285670a5947f615a81f323f94cd606c804501154b6634792d8901709fc40553338f3e01b2998c1ab06f207a2994d3292362062c026829f03ca04dc3818594a65f106c8e0532d81e20baa40ec5c510394cae30e86230de94ca68d8818b009a0a7c09b85530e064c7a993c5550ead4c961ce839b0de94c8e42983d6a6430afc1b99310a63b063c98e931f870a1d5a98ec09b05e14c6e23e83eea63304cc98bc55503294c5615f80ed06f20b9a989c4df07a1057607c815ca31b07bc90f918d046d4c4607882eea61f10341f7530d8f3e4c2e2358892a613016c0db80cea60f165c0f45305917e00bc096530380721004980c06b25ff481c04452fd8f5221a424c52fb8d221a0a8cdc7c723354be62db85eaa5ef14e43c852f585820baa979c379057e4802978c2b7239d4bbe2a98756a5db0d9c975c2fd06914ba615f82eea5cf0d3c06751038372440a972c6c70d8a4b8e2de8682a5c30e2c1eb5289836e016c94452df839e4b7604487ef8f5a1fba96ac39707a10cbe24692d486570cbc19586f4a5b70ac42fc86a8a2070b3488152d98b6e1a0a96bc5bd0c61476e8ed81cea5ab1dc496052d386d24aaa968c03304454b3e184882310720daa3c6c1410f9a1e32150c2a10ead4b361bb833ea59717d432f52c986ee1d5a949d2930f3d4b1e44987c10f3e214c92a806ca58b224c8cd52c3912648fa960c2cd0d8d4afe2c784a4a57b449c10e52bb910e1aaa95cd10904494ade03692b5a31a4612959c48b25630e441f752af8b4a1d5a956c6df10414aae1888334a5530e2c1ec52a786ea0cd2952c69305494a8e0db9192a543068c07f8140a53f0b3424580cea53b0e4420683d0a5371a443ab52998ee20b341b35297805e089294ac5e907a1469e3e391a6a5271f1c469529187220f42947c693054d47f604391fd04cd4a3607781e290170abc0f8880b04cd49be3a4883f06d90e5e1cb83950de9498e0d28892a4bb01a48c791a6a49f0b343b48366a4931ddc38e856d0ee549063cf92318f8e0502914c82d10414896158824d2323035c02182852321471640087cd028d470639b865ea3671ff48e88268a35b03fc0a3519180ea47023fdc0750ff51d7e39d875ea2e703548d9511380be444a8acc0e524b9447603d92288f2711bc3c950f3833e46b286bc0df249d239623591c291c311c48e248df80a6447246ec0ed21e523660cf926e91af017c93148d3833e48c2468c19f232123262349240918301d492448bf80a6087245cc73b22e522de39d91588cdf1cf4337466d8e7a19b2335c73d0cd519a639e86688a431cfc290451d8e7e14722ecc6f90bb1176e37c85da82bb01dc0ae408b80ea022a133c07904cd057e03b815e82c301dc0b0408780ea021a211c07b0845108603d8420811301d4044430d8dfa0c32185c6fd06150c3e37e830e899f1bec26744d38df6134a268c6fb09a1133637d84cc86131bf4184426980f209a2212c07b08491d6e39d875a8a471cfc291451f8e7e147a45ac73f21ad1cb637b872c89971bec265475d8e761d723b0c73b0ec1177637c85dc8bab1be42ea45d78df2175a459c8c9117d20c646488309137232444d48b191b2235a408c8d910211f8e46c87e28f1323043c447c591821f12449c8d124491e0e468878290af2344458484191a2215a41fc841107d20ae420882a902f210440b47eb90821faa448c893112121fe449887e90e7224c43947e991261fa2456c8b91159228e45c88a290ab22e442a489d9172227236fc8e50dbd229e47288a6914323944504835906a22da444c835111121a641a8868908f20d44234887910e22d2452c88711491fe644387f8910b22cc44247f391661fca3c3c8d30f0d210e46988428fef234c3fb474991c21d2246dc8df0e91235e46b8748917723743a4479191b61d2236fc8bb0dbd00563c880148f1b1e3400a47898f1200523c3c78700291e0e3c18014a34f03fc8d35283833a4a0a8fac05d23e944d60409134a2571bfc895512180a6448287bc0ef21ed17b638085eca1b3017486c424380ba090a125c05d0495091e02e8246848b0174122424980ba092213dc08104f50fbe02f83ee829f016c0a7409d80fa02722f5c7010bd517ce38085f28bdf1c042f745f18e0217c2270c70309c11ce637f8738a19f01fc867417180fe05c2862c05d21894a2e3bb8756a5130b348f352878d2a1d5a942c1ab2327016c8c9528380ee03e40ba815c903b170c01a47a38f46230440e82dea503209c40ac8b91029475606e91d4a4ff016c0d5814ea4fb1a64152527b8d32116293cc1af0b26078a93bc4dd026d49d62bd9273896e14ca42ec83510b91f5e46887d6a4e301d406b82850086021a937c0f702a204fa936c2a924d703a4177526980fe06d493052678422438a3dec1f7044502c605887bd116622142b0522181964882932c7bd0161498e078847d019d4986078925f88fe033a3fdc7fb011549761fd8494a4b721243cf479380f61e4c92151b9a37202c28c2c2b523094966078884ca44f212c42cc8d310b1213604082bb019d1eee30092268f6f02c43db87bb11a223043cf884d24af01ac92ac00707ad10de0418436a4a7) (ReplayFast.packedGroup 6 0x33c2b6854f0eee537c59481d529b9537e3858709249215b41a8854f0a020d846658777059a276c1b289d719e61aec0678cb70d9e150c25185a903762aac090836d099a21bc41d41df83be537625185a8a9b70754a61487d915a21f2a6cd4d929b629840918b3ca9b7047c0928ac0a9b32a6458d812118e1535e47d8911024a241aa6ad4d5126a048c49f54d58242047c4d554d380ba091401580cea9a3231444c85d482ff21dc0bf54cf8e361dcaa66c7090e4d532e25793e18e461bd2438c3ab10e2133c36c86dd0bb6521c185487190e221d444e882b27c153261d594c78b5e1752a62c6cf0da251f2a61c5510b51530625b852d237613faa5fc1ad281d52f61d593d2898f1b6426385daa97710c4230549d8b6a5272a5cc74f0e9a10ac22f54b78a72156c28e54b58d32026c15354b3876e0f1c01a54b18d1a083c16b828ea5c7020c04092e2a95f40fc1fb9040a95b40cc8218667209552ae1189048a95316d4a53c3e90c61529638a94a38efa1ce2a50c791293f44f4184549d8ca217aaa4dc02b04855266a098586a91b020c04092d900fa00b400c86912919525e03e8029003201fca4ac133032d524e2ab845ea9231b1c342548f9dca3b4c0bb8e7e935f15144d7548d88c2117c24f83d0a9170c2c41588cf2291519e03e8081054e0a8c34b9466a913175ca43c89d104d521617a811f0615520e17a830a927301f403f89389da304640cb4e9f8b5e175a4d7c08300fe15ac298494381023b444a1817702f23b824a1ced100fa020473d81751d3d24e62a881dd03292456041807f0a8e51da484c9391286242409289149287048408f89ae927323fc49c81231285520676f825306e63b8aa3fc4a9099951f6266947b861651e64158874a63301f4014801900fe4c640c85477896214caa3ac01900560872a39c03900d151c630586f4a8df01f400c80810056446c9a882a8a8db22ec44e85d49da301f4040807f1d2e3e6c0bd8ed0a8d70a9c05f80b305dd4d76237935ca8d316d437a5467803200ac1115465810601fc25b85730a690c5e3858316a8c70a741754317862e45243cd88cea8c3129422f545f8ab6147aa2ec08300fe49ca9d5d3ab0f21516e9ed84caa8b31cfc45854578dee1c9c4629455913222c436985d6a8a70b0c0ff8244a8a30af4a2348d58e761a2c34e88d4a89f1d2c102c205040e1bd2a26c74b0606512e37a82070691512603c82af0f7d511e0fb82448f0707bc3c1530f87224c3a8e3c473238d511630083dca88710dca20c549271d50fe03d8471112550f612f9048a8771c343ae543981da50de0d680cea86b153ca19c4430ead50c6076942f835e033aa16c6451a8950ae31f86391a81238e47188c2a853438439354278b5e176aa12d40f019e01fc1a4541fa83e0cf2a11c6f7284347cc866541f835a507a9a2d34507ad507e28481e8802b217400a535981de039c743431b88d20fec9ac83dc86270c4c368831aa83b0dd4955480b8cce202aa0dc0390111506628d8420a82f014c0995415817207a2915d22b0929504e44888daa823037c2339196a81f020416280cea81b1a4433f540b88723a12a04c0f701fe39ca922d24504c9501e140940583e60992a01c5e90445500602b8034a7ff1ddc3b953fd8b7e1c8437a53fb817602e43b886c4a7f30b9434c8093054d4fde15781f104fe099a9f1c4770bee0f628ddc48327c5223e76784e91d950fd60cf91bb02890bc629f8585111a223c43688c709a613341fa86cf0e4d0ba617880b905d14fd689e883aa7e7155c04d8198a7e332bc9f7cb8f0c8e326a9f6d0d10eb54fae2d685d6a7d3161c44888eca7cf1df43ab41378e0e1caa098c137003604c29f2c2c506cd4f8e1cc83eea7c30c349efc6db0bb54f7617a882b06114f6e43988daa7b3156c29c8586a7af23149d453d58d124e0a9e9c86d1132175436c84caa7a312c427053cf8a92026c9e6c16b032d4f1e2a487070b6e10c429693c70cf94f2e1e484e0a7931c8c27f53c78d3615643ad53c585ea0c5a9e1c8bb115a19b29e0c3c90be14efe2189336a77b09cc1a453bb8ab214ba9dcc5b70cf94ede2a484310a594ed62a5816b0a5d4ece2dd80348a43156c29053b190e623348a453af80ee01ec9c693ad895221ec9d5c86f09994ea63839148a74f12541d8884310c14e964629148a74715249d0c701250d4e7e446888f10da231c26686cf22914e669cc830aa73b04ac270539b8b7616e401a537f8a824dfa9ccc6d122914e5e2478584a72b13342658119074a066423181bb091e162a9c9c4b10a594e460b5938f896e14ba9c6c53b26e1076e562836c83ab076c0ea80ce830304940c0538b902e0a329c4c2730cfd4e1e3a486cb22914e160fc827aa70701ec03c9376a70347cc8a45379a6f21f929bfc07700ea4df60e3817ea6f721ec9bcc8c722914dde2d7866ca6eb1dfc3ab5373890e1b0a9b8c4a90a454dbe42891cd2316473c0058238a6db01ec2398892a6d701f407380cea6d3006c10e53678aae44e4067807d03294d962a485328fdf07343f78086a6c710dc1c990f8a6c3014c111535f8f5a212a9aec38f07fa4d6e1ec9359a4b601b292fc1af01de497a9abc8e1222a051a9aac7c70f554d4e0bd8086a6a31c04111534f807e037412f840300d94d362de867ca697035c02287faa69315440cc5347807e))) (q (ReplayFast.packedGroup 6 0x422a74dc3f12a1126160138017252925a6a8c951a85e326141788968911f0fc43dc805f07f6223ca988e9b2a763c7a74dc3fb00be223c02d895b1eed28e62f4950a946328c47cf81791d4928c60bd81751d35223e200840507f60fc43dc805f00b624944478a312a763e040aa8ff294631ee406180b503c607a40c68383274214543818a30911f2494200840507f60fc43dc80c3016a017c02d888f2a92078c0f483831472054c7018f912a6e3e0251cc3fb124a016c4479549018602d40f4838303c6100420283f10f72017c51c8f371bee54de28a95370aaa17943ab488f82ae0554447554980be016caa3cf5102a63ba2a9bc7030f72030c05a81e303d215541c18a318eae1a1ca9b8a49146216bca68872caa8b23cc44953cb895e154c9e555438e0e1d6aaa0c4310cf954fe34c809b08c554ee26f8514aa730e3c210519983464662a9ac0c3004643a40b84f4d918a2436411830891ef22642eec2130d1a17723ddc0c3016a07a44b147b9921a1ee4a9c87370f76031405a805f00ba0fec820898105de54323ddd5352a721cc439b805d00b61eec17e83308f77142c06187b9016a07a4a9c8737121a017c02e805b11ee27844e48fe71fa23d347f6846901be04f494c8ff105721eeaa9cc7b9121a24942858505018602d40f495390046005c09980c3016a07a44f089ed135254ec4b2553d8a7e161a9adc013000a4d6aa9dc1232a4154e602f805b080a0fec7c881551ffd54de3488a40a2571c4c89555358a16243aa99c3b110861e82a97c4011f011ee6492834b0f7128e602f83fb08023ca24b1c05b1d8d1ee6282890d12c654bc51c8737004e005c28583d12a6627da09dc13d02761ee2a99c05f2a630fec2009088947328e44c0552f92c61cdc02e805b0046005c7af815302663c12a96c79f10920f5a9afd35f0111520601380170bca0f424b1c9f10a16258a4f8c7190666528a4b1c77d121a27c4a4083fb00be016c202806712c63e42a40c7170e7127c64f889c8a68f088c762c6970ead27c69a3805d00b6008c00b87170a0a27b44d48133024627c4762534780ba008c00b87170a0a528c4f68965135204cc09189f11e1a097c0aa8f0306fe52024f8c9a912ca005c012823113e6544c4f882230422095c78052cf8246134a8e2d21f0f3e08d4449500785ea4b3a51cc64f14713f3e1c593469f33017c02e900704b240e251cc9d7046228e27b3d4870611256e0a98924921b2434492850b12b63d9a763cf9902aa055c7634f999dca054c7a6423da38a08f24bbc023002e04ca4adc0c7018615ec28284eb0dfe54b47cc87370e6a54244ad85490eae031c062805f00ba1a443628633018a02d434c82ed0d2a016c0118017026625dc7e98fceaa5b030c28284eb016a008c00b81e92a12256ca9681331e4554b602d8fd782a63de24adc73706663f5c4ad89649ecf14147b3551582aa3fb27b3c50b1ece542484f4f99818e02d425295149ecf142c49287372a523d9c011801702663e64a95c15302aa3bb2a94c0c3016a549e1ba81e89f33017c02d8f991f1e0ff412b89649ecf017402d8023002e3d9c0a981331e154fb69f6888aaa4b08943ab54d7916e421e1b588ef907e23ba112c017004a1a5434c8224a077152c0b58192a013208c18549e193de243c0e489e09fa705540ab8ecc921b3f4c39b850b121a2594804850512b7256c480805f0046005c4b4813302463ccc1fe8f3ea013142ca84496392021cdc011801702aa054c282813306ea3bba486cfd30e6e142c48683330e26031c05a8963094a3f5a800c55703c53f5e00b80252012088ca89805d00b6019c4e489f3046241647b2825f02aa40ec1bf8fd692c71c4c02e8017004a243c48595092012088ca92951320b208c4491490d8eea1bfc06380b512c6400448694d71236071c47d84a5121e031405a805d2012549482c8253210e0b9c14e90e8aa4b017c02e83fd04ae414aa6bc1c900ce27ba486c9e100ce2432800c0c3016a07a406384a51fad258e06180b503d2017c480897312ca258c0e495091ffa0ff48004fd9818a02d41774fcf80ba3f6402e825704be3f3aa6ad4d529ad548e2a58756aa43017477782571dbd547e78d82571e053f5e02e8fd704ae4002804c05d2a3e097412b9008aa3f017482c824f205d3f4e2858fd2aa3b05547f3551b80ba40dc12c900492ef030c05a81e912ee2402a8cc253049e405a7e9c0c7016a12941a88fd2aa2f089c7fcc01307bd3f4e02e9045018a030c05a81e905de545483b897b84a624024bbc027002e0f4402f805d12e625944b4897712f6258c1d581c91ff23f4c3008ff2aa2b016c7bc81551fd5544e02f805d2a2316d4318550f80be093c80f550d80be094c83a550b802e00941115509818e02d425252578f4a213c1fd9256aa0f463c0a255058562089a3c2c7850471540e37786f30411540615c8238a46b124c91a8862a9ff44441f754fd89160fba342c5bd0d093f8e30d94469fb33f8c1298fd8a9f7032c05d81e8a9f302ec05c87710d9153de07c817902bd53d615980d7239d53ce8b68242a9e343a404e54ef8a3605828d6c1a3235953b60d387bea9d712e41d086f4a9d302d4059839300aa00d2a73c2b5047953962a484292681538e1e780530be153860e494df83b61cb2a6ed249059a1c2c1b089db06ca275c3848cf30d76) (q (ReplayFast.packedGroup 6 0x30c05a95091d7e3fd4814818d03d20e0ca9243d587e2017ca8d410187fa0fec1fb82f100c20fc406380b500be0f540809295094a11d425648e19e763caa444d5091e55040617883f100c20fdc1fd83fd07aa11d406380b5095a1294795806107ee0fec1fe80c7016a0fc4178847507aa12b425290b30ab2238408044ad834e15f428485011256244439688c510da133c25684a90282158444487d091c3017c02d871f09fe135c4bb43d5818e02d402e805b0046005c7008f851d923d84252857d0a9e168c2d08f4f01b606840968173039e1fc48ec8757243e08947ac41018e6e3bfa030c023002e45dc76583f12a563c54080854f00c20ff4ab08f3e80c33b3c39b82f11d963c540808ecd034e153c23a83f12a56017479883d511c2113c2228f091bf637e478c8f3900f60e3c03048e180ba3a1c73c8e7d0872168c7428e7500f60554aab43d587e254ac23a854f1d9a069c39b8f311e6e10e42d180d3007201d40d3847507e20174330865f0bd217d44708f1700ce055476f83d51db93c5e02e95571de6096448048e180ba3c0c7718f171dea0554470925b243d3cde79b8f189e63180caa64ecd8a9e0fc4a95805b2ac23b32080cf1505e23b2c23a8ecf07e254ac02e805b07fa3cc439b95091d9a3c246fd8df9034e3cf47438455088a115c79c838f2a9a3c6403d80618562094c06e83fd2aae473c03091cd02020f7c007823323693cf61f8952b2a121cdc79b8f190c063cf4aa6cfd9220b0e043ab4f3d89b6441279bc0d3007201747848017004a094c15883d50ff63bf413e85e904413cc606380b52a993c561fd8eca8f1f1e3c24b4efb919e1cb2765cecf05e2017cab18f3d1e66017c2028f371e2a1cdc02d8ecb034e11ac06f805d1e0e0fc479891cf0ffe19842f48efb049e07bc87982371dd20c44ab6c375067155ae44485609e2b017402f8f0705623c54ab4c3731fb13cc602f807500f63a0c2228f308f331e64396556780be016c37786e909fd558e1f88e9b0b3654acab0c44d1e4316843ab4ed390560c3a767cecf2ac625da767d56107e210e417880c7016a3c8425285a312c64cdc76789170a363b4aab1d56107e2558aab2c5a32a11558e06380b50a021292ab0d5611e7a3c8aab0c3fb00be3cf478f555f8de61bb427f555d8f32132a0c6c0c3016a06340f1555b8e4e458e8b1830aaab30314061877f0eee0d9aaabc0dd04a60ac4aaac893232e1e7c00180689cc7398c2008e5caaa707cc11351c9856a47228c6c24f2319554616782531f31553e47191ec87ab0ac40f782850ff6022c1ea87af0ffe08e2a9dc24d2a0954ae01380170e061c041e854818046005ca40550b818a02d417554818e0604ca4b9c53b28fd0bc64b98f3b05e13d067f983fb1fe93cf626f89769e7714044bb4f2d8d2a198277fc3f10cbd3bb61f886609db31b441854df5918a208ca4149739bea0bc617889729beb37d402f8ed91e661014200805f00b63b2c79a85931dd2055479b8f1f0e6e24ac28089110ada159c496891723da14ec462886d09a53b6602f8df51e6a3b5e2c78e9a9beb0fc406380b507f60ff46fa8f3f257e3d026fac2f107e237d4a8483f707f63b5c79549739236019c4b94ed79dae28e477e4ed780ba3c2412789729beb0fc41fb83fb1be93b3e061802302e2113c9a44df59bea017402d85011dae3cf47858ecf1e5a168c2d0898529023bb4a9584391dfe036c90f88f1266e3cec01e81ef0f4254d41c78ed901fe1e1a76bc5011bea017402d85670b1e3b347848f2b130a52042c985911dfa54d47758ed701b63f4c07f9293243d464639386df11850bc62be82f0a0ff16bc34485d6a09f16d42f646338cc2197c2da85f08c07031405a86610d2e0baa080c2b1233a1efca8287872316180c2ff8101020608dc36f813b11861c9c49542f1911e0fc43dc805d00b6542c178953b0c6655441fb907f2a12413caa78f84a0ff1ee4a9d907e9d7f030c05a805d1fea413ca9b81e306fe3afa83fc0c7018a030c05a805d094a3fd482790f12a6e078c75fc18b049e41fc1b4817323223afaaa8c0c7018a030c05a805f00ba554425290531ffa093c878953703c6062c840836902e63b048c8c2b12321554606380b500be017402d84a520a63e34aa7c24f02aa2402319c2f107e21ee4a85851509ba1c0c319888f018e02d402f805d00b60094aa783f72aa24d8419d833f0bce0c443ab8381070612948298f8d1ffa23448405551818e02d402f84a52055553e17883f10f7254ec44780c7016a553c17883f10f72542c28a87030c6600949b085e106760bf4a65554f894a40a2319c2f1111e0fc4319954f08061ee406380b500be54ec25290a6aa9f0fc406380b500be129485d4633911e0fc406380b507ee0ff431984a5216518ce17883f10f7254ea178c88f07e2031c05a82f10c660ff4aa6c4a51e7d552e411830e8c67223c1f880c7016a017caa5462f8c661ba431742f1911e0fc406380b500be0bc4aa5c4a51e650bc644783f107ee542479582f107921ee43305537818602d40f442f187e20fdca848f2b00ba3c243dc89851dfa093c1784df5804e005c381870107a237d2a85c88f07e2031c05a950b094a3c8aa8dd5092529542e44783f10f72031c05a805f0a2a137c2529294a7434e8420183f7212d4e8684483fd21194a568498f9f87ee) (ReplayFast.packedGroup 6 0x1eca248c05f00763a9406984910f8a1ebc04447c58922017c75280d300b63d4407b805d1faa0464aa4803b07e247643e28069243e049c12b8fcd09823ffc4c293210f673fcc2008ffc8923017c7528a31018a02d402f8373068a3f7490b805d00be3f540f982b501a6099440787b311810e9e030805f037a01747ea81192a924754158879f10120e9c2488ea514620d14a038fdc892301840de805f074e05cc08c954900ba3f548ea87a7103e0ac412980dd016a005c911809c874f017c02d8f5101ee0464aa4805d1faa47543cf87a10fee1f0c3d680dd0076049c26084911ffa22247f983a701123b247528fdd241e3f343c1807b087e3fea444c05f089e0224752449180ba017c7ea825301ba0fc405a8027002e123c20084051e823ffc4c283d11f9a17240f78089042e3a9413e827f08aa02747ee8345032506f6030805f00ba016c06d8157111206f424888f9015a067c7b18f8d1ede381c8ea87a910d2125a47cc06102ae017c02e805b1236414c7c6908101ee23e248dc06102ae036c01d83f100be017402d8401080a381c0e787f123b21f140348ebd1bd247547b1904d1236415a6f4c05f00b641f48428f6f1237261407b84c1024d238602f805d2a1a4102248c1bd01b6018401d805f0232031402e805b092237a47038e031c9a41047bb891b2a62067c47085512692543c22b937523f1380e6f48e07080a12440de806102ae036c1f88e03033e0dcc0e787f10f964aac46c4e078afa3b3a701c05f00b6380c7c887370aae3cc26f4c88900be55a48494491837a01840ab88fa837b2224030815701b602d402f805d002e05cc0bd8175037a414c7608fc7013a09f424891d3052640ac838921f03de0ad4922449180be017482990811e2e47543cf8809068a501483841bd80c205ec0b9815701b6017c1f880b500ba016c00b8401080a381c2488e031eee3d8c7488f811f22027422a8737088a09f47988f8b1ede3c5c03d846723aa094c3cf87a71126207c0de82da8923008c0b980c300c210042028e0702e205ec0ab805f07e2017407b819f09224104756904d20ae11141a2805f00ba414403d85491c621cdc7989039206a0abca08449180c203dc0618173004610042028e0702e205ec0ab805f07e2124475b8ec31bd21cdc2a48f311d6a23e694991d48923030c01181711112017c03080b5002e02742a48699092223e4726891b2a621d5ca6a8591088a135429648f98a920fc447c952b2a9923e602f8e632a9912462488f17016a005c04e86990186008c0b885490802017c22285291cc641f4854875711a2160c23583111dae556447c44919e2e02d400b809d0d32030c01181710a92017c1f884592a561d5c7908ed708d6124423390b70b22289a790c07900f60d148374f1780be0ac415a834520bd3b5e05a8017013a09f40cf80f702ae036c01d805f112646748db879f23a201a48ea8ebd045a3b34132905e9c0f05d40ab80db00be017402d8e0714623ea47db8f471f7e067c22a844508ae3f14aa6807b08ce3ecc8ea82b122fd246e444806102ae017c8498ecf12352226444819f00b6017c0d08ed71f1d22261f880c7016a22242524f158f9603dc46c822d0f113bfe90391d49d7b554402f8f99049e4062444c0611d7a1fc444491d902ae017c02e805b1dfe3d8c783c0f723293bfe0ab80db243e3bfc178c59b05e13bfe02f8017004a4d44710488980c2055c08c9349111223ea75ec57d00c2055c06d81cf1113030c0b9802300be018477f8a3102e215140bd8eb707e23c1c2268ebd080622247614f0780be37a47904eff82ea05cc06180230a9e10fc77f933702e13bfe02f8e0705e13b3e2c1888e9d7f05ec75f4ecd816a005c765c29501393b2603c81f30f0d3afe06a80889bf705ec96f4df98bd637de37784e092ef14543fdc553080f12bc27042f18b42114c3ab410186220512030c2f10ab20fc402f805d0202101c201806120823c1c3fd905680c3040403089771bf216842cd805f1bf637dc3ab4dfba9021d5a6fcce9b12ef101c201840102020bc42ac83f100be424c79987fb217523860aa91db00d11fee39b805f00b6008c00b813309ae197c38f84fe80c32384203803f0802040403082f107e2031405a805f00b6009494a8f77087a55940d390911fce1a64348845308e2036c13d8eb720c20ad43fd828105d641d2470c4070806100408083f100be016c4708f91217655947ff8155018a02d402f890104a6093c8429463205923861f888898e6e3cb2256c2850115101e080806105e20fc402f805b21123ca472e8f81034e101c85380df08d610148558737111212b47f9859d0b4a1d5c4bb805f00ba4134301907d04a60ac447092cb047125de02f805d209a00940f981ef20da409c14b88be91c3017c02e904d05621ffc8c591cf289201d48368ebd053246c2256c05f214e11ac02d8f8102aa12b2444c05f214e016c7c095291e82160c0aa891a880f0fc406380b5094a017c030810100ba413402d8f810b463fcc0aa840704ae240242ac5b50bd5101e030810100be016c7c085a31fe6055424790892156101c39b885512560636465872c820306341fd83f700c223840c6810107ee018402d85a311123b240aa8ee691133cec0c643d5856245ca0c6c10107f60fdc03083f100b60f54444818d02aa54247c2418da902)))) (q (q (ReplayFast.packedGroup 6 0x2c0c1088b0891e308341078b1a90072bb457c821315dd1b0638f862a8d7f1afc06686c08fdf09cc152459ba42a058221dc05101390f561c58469266a467c3d7438383c64dd40f0422d8e1216b4a688726824f0bd43ce40638c025402030c8f1024e018c2cd806107e2031c05a84a507e20fdc1fd83d5045a200c02d891b1ea6115c1c1875687ab030c05a805b0aae0f540f18f5287ab016cab2844b1e9d08b61f880c7016a12941f883f710060ff41fd805b018602d402e891b1eca3d4c7cb8e93147254dc0f187371e623d741b48173244a3dc2030c59b00b623c4093806300c20fc402e803b07ee0fec1fe81571006256c11695091eca3e5c74987371e623afc77f8f70845b0fc4401805b00ba1d543a785492a6a1fbc225843b1ec23e247478f451f0608b403a846f07aa3db23f7c55307e2017402d891b1eca3e5c7498f4b0882261403a8ebf01f23e4c3f78f5c92b7256c22a84511235256e1f880c7016a12941f883f71006055c06d83fb00b6031c061805d12363d9422b84452a9a1d5c7c98f7100f611bc1c782b123aa1e7c42088930842068428b8f950ed615ea3d9c5570331166e478806300c20fc43d983f7100600ec2cd858f0b42168c2be805b0eae0bc42268f4f1f0e3a3c06d8157034237ea401c05b2a5638023d9c3f100c623c448d854f00b6049c030811900760fec1fe8f970e6e1ecc7a98fd311e2018c1fe805b07f63e5c1f8891b2a56049c4018f311ee1200e478805b00c60fec02e897b1ec91ece39b805b00ba3d942a7952b147216947ae824f03de1ecc7b880dd05621d5c2f2865708ae17d47498239100612b248dc05b07ee0fec7c241eb83d61cb2480c0c7018a1b1247cc55309c123c64ad806091c314ec25484ca83d7231429d84a903d5236606d9196911f434c8a447f783de54ea1c1c3832a6d1fbe3d5838f0f051f0ea09858a8f0f14a40b841bd833e06f2301c21d0be10a7627186f4845f03543f7422d818e031405a87372622180c25286610b3608ae380937483d721b426541bd81c2465a093c0610232049c4b1806307e2016c1fd95651fad049e09380651201049e03183fd07f6017c02e8127037a4a5482290a1243e28e481041bd80c2049c03183f707e2031c06280b500ba06f4725903f243e475480e907305d64c4414e84a50b364dd20dec0610076049c03483f1037a07ac51c896883d71134a9580c7018a02d498884a508964dd20dec06307fa06f421c909c837b018c1fe812700c2017482491d520f2487c811805b1efa03dc01d806907e201ec237838f037a1f24ab28fef11b2067c78a822f239d06f602d8f7d00ba412406280b50f0e3b24116822b20d246dc148819f05ce0de47f7412780c60ff41fd80610076031402f805d00b600943cf87a110821eb409393a120923df485080f70872113c84e8ebb08de0e3c211808b1d92198c13e827b20d1049e3cf87c70f42018c1fd806100b606f444787f71ef203dc09381eb0b260bb484f41eb80c2018c1fd83f12a561eb401d84430882111475c808902e607ac112c37d0ead049e030806307f6016c7bc80f700ba41143d087c30f3e00ec1f8909b00f60e3c3c18ec9204241944c284c109b6049c0b98ecd044a117a3fbc1bd0fee223eab1806100b61e7c3e3806307f63fac7bc8889833e1ff607b8140892316842cd875685db069c0a041bd8f3e1f1c03183fb07ee018402d908b1eea03dc0de85a311a63f920dec06307ee0fec74d908a80c70fc406380b500be06f403182ed2a621242176c05f00c606f41f880c7016a0bb484b8405092348cc84942ed80c2016c02f80631eee054c02e9041037a0fc400b80252aca424c06f82ed0f3e487ca01901e85db018c02d805f1eee0fc40de95652126037c2488593212a069c23585a50b3a39343fe907506f20bb43ab47fd80be0174820825305625512248c06300be0fc403081bd00b63ddc0a995652126037c02e9041092242540d3846b0ffa41d447082b123aa55143cf47fd80c6018402d805f1eee054c07b81bd092242540d380c3016a0de40f381730282018c02f83f100c200ec0de805b1eee054cab2909301be03dc02e90410f921f343e187a5024e487c2608985203d124602f806307e206f4ab290930ab2223a031c3f1111201840de87b30076017c02d956511e228e475e88f902a6018c7b7805b00be01747b18a391eb607bc15887372a56030c05a83752ada07841888173046e1ff43d6891b1d22115c248491b850a021a47cc061037a1ecc1f8805f111255944788a391d7a1cdc01d805b11f2037c034879f0f8e246c4bd8f6f01ee0dd4a9b956d0b260c4484181a7027d246e1f8805f2aca23c451c87370f6600ec02e805b1ec603dc06f8ebd00d21e7c3e3805b00be01747b183752ada54dc1888593027e069c82a48f9837a0fc402f95650f660174829897b210123c63d9805f00ba23e40a980f711e20dd4a9b8593123610148299081217247540d392409237054c02f805d20ae42ec84290bd0562037c8ea81a7261923e602f805b1f1a10147c844078aaa101a444c1bd00c21fdc4ad805f00b654bc7c647f787e255923e2c7c50802100c85d47c5a14e101485542ed818a02d434c82ec8f670dfc7ec4491aa6e167495743a7880639720dec06100be06f47f383a71fc21244a85829f00be384caa6845108aa) (q (ReplayFast.packedGroup 6 0x51a63919468a8b71beca2d558b99ca55ec61b55898b5e1cf437d82f50e1e55e44138821113a1b7c2618f46ab0f084ca95d52b21993d3610982f51e9a4522264d149118a22644118f4709920c3aab9c16b2ae552560489494ab0b4e441865583861e0c2c36e86d109a21744393558183760dc2abfc64520a53296659869d19493dc63228f70952f071c0e08a96aafb1c4c3b9554d8e125532abdc2132af30bd41844f318a963cc2769ced30e9155de109830eaaeb16c434e8668aae714bcab8c6e50ead4f769ee8748aadf121c0675173a2e618d2ab6c125274155a602d84feaacb071c93753a1a98a4e829bec20b0be50dbe3f5883f038e0d240ad937d06de021416782a6aac70e842e34edb9db63bc40bb8e8caac3056c9c75559897e05bc2975551810a0aaaaa6c6390e4d3f367e684d0aa931bf49c0554585fa4ff25c6cc990c8e2e32a9fcf4d23d954ee0b892ecaa6f06cc0b849ef80c227baa9ac73d0b5e1a24a97d10d0bad54ae17a8f4caa4b16d4a8dc71f0de9543e23d84a4978f192c31f8bc695b3071c0e08ad8aa1b4a4c8a4550b825200d294cd299117154263228c6aaa0310dc23d8462a9eb070c3e1502ba0562cbaa73c0cb06cd533638e86f4a73b154c1e5939ca9971bdc37c8c9c93ff01844ff49fd80c227f24fac06113e9532631985f2a9771bdc37e89c2a95700c400f8132a91b4e543964ca7a99a329aa40c1190615518e17a830ca88b433467b54398942033a9f5c1230615009e01393eaa85b06ec1b6542b8dfe1dec3ab5427897200d2a0fc2cf06e1482e9059148a827048c39553778d124ddaa03c6dd06115016387875ca807058c0ca53eb818e10da9f3c3a1086d4e562ab88c5119a21b44489394a7b71ddca6753d38e3e18d28c8c73d0b621c248c853c78e3616d431a489f90e6227a873d0e727194f0e38d8634a773081c0fc85eca6f71c1c9bd9266a55b0bd49569482a75f0f04a4e53ad836204340b853a1a2923f4e462882310da3f4a9c8c6dd09994e2e07784a4a7073d343965379a6f23f829adc82529054c0e39d93029e2f1c1c78b88aaa6af23143964ed991621e44462913d1db21c9a9a9c1c703054ce67fe84cca6634eb493348558c9e2152986d3db09a14c0e8739266a5bf44f418752cb90420c22961c69d1a894abe34e8daca5571a746b94a6b824a048c53552998d3a328a94ac14f09fd4a4eaa588c4a4cf12a4a5b5257806a0c14922c4bb0de9450e254914327194906a5b9143a286132a91ac4bb02964f22912d3d31189485e0a592158976045a8fcc0e52585476e2d791d58c8e499a6d5cdab19c236c47c38bc099432e346508c591f0e32aa8cad13d10f545fe090872aa2ef007c11151738dc21d5a8b8c2e50555458e37f93e6a2b303240f4512da25a1cb28a2d12d0b1544d64719148a1fb16c434e866ea17b07e42f850b9878217c285bc05708c542ae25090a98786118a6facdf52199425643a90919056520a844d1632199420e0ed90cca1030f3410d85f0a0fb2da40928d7aa0e344f4185506f8352033a836d13d290541561e68462a0a71cec45888c523d926a603089a8a0a31c1c871504d85760bba81ac71f0cbd40ae0e18ab0a04f070c5594f259e463b942c18f24a043049480ec4d31ffb51e418749ed80c227b27fdc6f91f8d3fd60928fe1228a134a7f0c1c702f93f760e48a5a9fb3071c6924fd783f2088a7eac6891ad53f1e39e86891f8d3f4e2668fcd8dba0c2a7e3c5af27853f1639d8fbf8e0e4e027dbd1f30e593ece383870b18bd3ea68f68f99a19a317a7cbc73b0e7a32b27cac73d27013e4e64d868919513e4606f92349f1f035499c4f8d8d224f1a4b4c48712d108b631c822c9f17037c92b4f8980ea53d27c3c64129553e1607282de8637037c18d4f83834e4d5a7c0c46d22b11e4e06f87929a87123c6a147ef8d261fba7bcc0ed266112b602184ac9eeb0694a774f718d1253227b7c54929753db638194ca9ecb11dca224f638c7250b27b0c0d901113d7615f94389eb701049a945218a7214827acc0d92605239607188e49ea714e487e4f378a963cda77fc5471dfd26162338984923706d448d4787836a1e1a75fc0411d7d3d462ab953e9e97153ca464f478d12509a7a2c1b925313d062a593909e7b14ec9d748c181a6230279dc68f2771149e0da8526915f22bc4df4f398c021e1279bc16b0a613cc60b58f2d8a5e1bcc1a44f29891a3c8616380ce945f084c146499d945e266c347899c945f1a5c3498a2e9e2f231c3934f1583ba530a77fc16b15f13b5e8a085229d9f07dc12148af8d2a28cc343807500f21a643488a43133e4e0c109938b115d3b3631e820f0d1a4faa761c2bd04913b06017801b04451ede3db8001001a4d1275ec1f7048d3ab600683d69d4b1bc43184e9b8b6e1a3c2f64e9381ba1e12748c6f306613a3e8c7806a9cc70dd4a0f4e5d87160f6a709c487058e19e43614785a6b61e12703c48d03721dc42bd4e0383e6539a700c573271d37ee02981349bd34274852866720d1350e1fd87c49a7f0d2414891249637350ca158d3e961307e41104af9896214ba576c6f5072e28e62e0803494631c1c8b8875a930b0e34210497b8c2653f24b4c6792885256e0ff9134852f17a402b82210cc20a5c399844b0ead246e24285290af523c634885c3085e19f2401c80311e2) (ReplayFast.packedGroup 6 0x107c6d78d771ba62d2453293311b2d110e116844311da152c0b5852f0dde1bcc89286950be123b634a88ed23e62d646e84b6786c233da5acc3511a4631141b08cf7288a23143cb8823050e55e2476c69523e636bc47b86fd1ba2365c39f93810f221b44384913d118e0c246e4872d041616d431b85ee88873d04116844311d9290637e8a4091db36bc38086950aae1d5c6bb88ed0efa3742476cdd30f02215420f8d971b92156c933870d10fe23b48a74a4191ee35dc6cb93031ba5110e11684431b5d23de29f85391aad110e20f8d771b2e4dec6e9422d8e06110c25885471dfe14bc47b8daf16b22d9c1168dd10eea50ca116c4b10a8e3bfc2978b672ab20e4c1d2962309621c0c0418dbf148208b46e4871b07962bb601a830315d92d9eb11835102b6138408c8b630a8258dc2a08fe1204e05f25acc44311ee36bc1e4854709620d4477f852f02b61a548f98b631ba2138408c90711a4523dea2684431dfe151c25891451b5e58541d29623077e590c47b854116b2370c6248213221e1b2ca2b4b598a821bf482948f796162d9c47b8b58ac2b588c270963f02321c94b0a8b66a28b110c77f85472ab236bcb2287470a8e12c41e484e10d2a374c5b18707025a57a402685f308c62b9431b848f0386451439356458a8e12c41e48b632c7f1504b20444388865132abec1c3293147ce42a91f2a89b14146e853738eea55f28f9c7750e261dcc1b19372888736bca2684432c460d448f983bf1b2e1cfc29c963f0e52590e6df86451a8d58fe1a58d1c91ef23dc8f651f39b5e5134b1f4d1d8e0e1c2c67d44438dfa58fc2218d970e7e14e468e836123e5347639287030f0243a468e8dd2ac83138408c95fcac7f154c25784e10232365c29c95fd2c4736fc3468c44a3e736fc62294450d1a47caaffc5530792138434a80270de216ec1d09621086e041c065847b2c4605c2afed5ff0d961b5ca4554f18be253c42f5544d8d2a154c1e4944d086e0e7c1d084e10be217ac08c94f1841618dc9ef544d87921a542a9847b08c6109c05d80270e06020c25784e102320134afe94f1013a04a40c4944d006958f68f6963ba1c6231436d890c9ecf1b447b3553f85ea0f2434a93c10bd6082c31b953ea7bf4a4c39653dd84264f7268ecb490e0e1bf4acc85031a3a452446688912c761a3461393df161558ee5a48d8d16b24f7e2ad81c70b0d2d262a085391691323e6198da30d1a154c6198da30426323c8a48119118a138444c8823074a4f7a47bc8f7118958e60e1817ca6f331243468dc2a0e315047f0937920e21f92b1bc6fd0fca1fac89e87490dae0c2a7f0c5411fc155fe346962e991f36c4a868c8e9a3b34746028d030d1a55fab0acb59161658545b2560d842658325bcc21304222de2b1ac11f03824d6ab19cc2b2af6336ab18c55b2b813b5e39e88331dae461ab17c2132bc5461e6ca91871b4158b639085c10de958ae109821116f958a602680e90139589eb138d870a7a2d52b13c5390a822d32646c1c92c2132063a38c95230e323429c8c8098ff1bdc63f8c9f1916156c383875e992b322429c8c94ac4b0f2c23156238aa6020c9ce80350726118c0c484e0ac430d24162827aac3f31fc29c8c8aabff1bdcaff561d8dee5084678561b85ea522ab0cccdf0a72334ab0bc6f72701585638382132a192dde1098b76ac27452427088c502324022394c6f70e5158468f89148ac1f0bf47b6560d8f22582e89e889b061a57d42ed5609841e2e4ab03d1d516dd58165ff870b23aa2dfa78bc63f1e2e55d2b01c1192905580632290e2abff55243c890718da241c2afec6e90e0a4f048a4820b252557ee1068bbeab37566c7a355f98da24e0aafbc71f15d956b634495ac981f5664864872d0426191460755f5874a046427055f3a9120c3aaf8c2f5270557be07087f68b03433484188c30b0257b686888b6abd71c8457655e98a8e12c4af3c05700a61382af2c55b11d24592af1c6fd27b9461e34e9575230e50eaaf0c6ff05fa1c6437a55dfa27a55e285ed0bd04f5577666085391985576e608853918252cee37e8cc52b622fc259ccb390a7214f459d4b399aa2150459c55d98f2e1c9aaebc6892852531aac0c2cf2b01575616b9006aba71a344584b71842608445b84b478a862d1a8b4c55722d1443688694c6aba314ecacc55cf8246133285ec5bb21794f7e9ef83088f2b573437d8d9b195a31246ea873f0d1a084c3ca55cd8a7614fc6c14b478a7614fc5a355cb913620eaae4c05707a1571e34588daab8b098c1a455c391da570634e870d0eb556fe254945aa74b0bd445e93a4ab7b083c87144c7898e1e72addc6d1061131f629d853f18f956e63238b86ab6f14ec29f8d88ab6b048c9d055b3838e4d6aad8c2132a6956be073809cab5b1a2c60155ab8a8655b254fc121153d56a637086e30c55569e1068baaab4b51ec26948a5914a2142abbc791227a55daad1c21116fd56861068bae91432284461559f85ea1c4436f559d8d121a2c5f353b38be617b41e693b296eb08445ba559ba90e0c3aaccc73b2b2f1c1caa455958c8e2ed2ac9c1c90f8552fe2a49559085205ac798852f0dde1bcc89285f1058a11141e6827b032a525401294beab231bc4892558f85fa1c84198558d907e480a9bec73b0df61d2446d9053105621cc31b84cd09a61b741d2937d0619))) (q (ReplayFast.packedGroup 6 0x7c2dc8602878b0f241e24d4b995a156c6414cdd8dee22c21e2c3c519ba352a6dfc73f0e7a320a6a5c3c506c240d46df8d4aa06b4f2c09485030e3a12bc34a85552266118404884a5019615e423e92949a971a549e084af078a1c7428c939d04390f161e28555206a12c448a8eff02d613842ac85330256141427585192c4210b4a0889c51a96270a81ac5050aaa12bc27086952a1617ac9e0812b206a0c0c10e550b8aaa12bc270812b2c920084a855035895e140c38090350de9542e2aa84af09c204ac09485bb0b72542c88880c32cb315ecab35657818a09eab2ad53f035a064ab29cb8f0c9631aab28c64119453ede37b8fb6994f47b465343c587920f12b27c4af2999593605980bd03d24c62b25d411006a57fe0b39620a8230c0c1828034a31301eca0847638b7608221e2c3c519ba1d8a4ffc1e903291d8e8c483c513fe3b443b18775095e57fab24c6950aaa16e4a85807d26f957fe2aa84e10232146434a95ff0312592aaffc4e102321a54380846126fa57fca7593c10bd60bccb24514b8dfa452a8c4c555095e13840948119078a0d844ff86951da21dd438e85192312592eb1082f30de24f042f59649841618dc37e9383061a5904a80882b0e92591e29c8d9ca313058c0c4814f23121182a9fc193032e039c0f455018e7e1cf46cc5387919e4e1aa78c72d118e4e0c36b8790a6fb540423052df81d61292920c2bb04f527fe4ff83c51da21dd46da49ff878a27fc66ec5731dfd27fe257850313de1554270812b02321a54a7895ff2a1601f423043c58aaa0f142588eff02d614cc1e484e109d6140c094812b0a32337448a89ff1b9533761e284b10aaa05ac2998eff07921384095891509d6146409481190a06141466e916793fa372e216803499bb58841798cdc9a97588437886950bd618dcaa74cdd8e0e522a28cc701060616ec37a43c5aa7e0f14220cdd30d1631321e2d53f0a320f142828dd6878b0f2434a84410aaa11843928ed10f0233741e2873d0dfa1e4446387251da21e04392834b2481337604b807d0d2a14e4511950b06964f042f58cdd041618dcaf843c58dfa2d446cd85390f22231c9be83c51a96459c6e592df1a3a45229becd9b0a724df2a9fc3c92a7d591634e943aac7f14e4acc553faa7e58fc2829640ac87365c3458c28ac8337443458c4aac7f58fca9f85051b3958fe28c84410ab614e439d86fd11b622449cb9132ac2b1a2c5fd537d8aaa4df2a9fc4410a321c942aa86951da211843c095bf012e01f450d834b2a1654fc66c55bf8ab656463839134a123129c36e90908a3314646db55858416449417983088a3314646c25087a10e1d72a85c5550dde16ec2dc950b09c155de1068308a88b16ec2da94fe8a3336bc28c9444a90317acac885f2a89b120435f91f3094951162828db48a331464a19c68b18691466a19870722921cec37e88c5118622a445890d10a3216d4a9f834b19c514669578dad2a861464aba54338e4a4ebe3c08ed0a6fb12bcb20535b860a1bd2998c63f23da414c46190d10a32570296fc5b52c1d11062209287890a06e42bd422d88823d0460d84411afa08b42208d610d161bf420f8ff51ab147ce34a93ae9da31c04520c69521d111062828a41189a29042208eff045a30a477f85550e02107c62591f306963b445fd51f38dfa1e043ab86871fe929062828a409feb14e49434a41845a1104520868b1dfe1cf437e91f31fea1e44463924199fe43346eb4ff58a7236847fa8cdca3e71a2c37e841f248247cc943c73d106645042ad94b70d9e1d7a920c53923e733647688d9c948314141a5855514814246a4084e09feb1c2c34a83c91b7e0bd42f585f10c6e082c40d44419dfe3fd42205027a21208727fac5551b6e1a548b18db50696338c768d53f1b7f1bbcaff4c0582b6148a520c7010f024a1a221d2df10251106380869521d214143c0422d845a11042218a4106a236bc6bb8dbf1616301409281c706c24d6c5fc4dbf9b7e084c5b18d23038e0d8467b8b67904a55e25a4c6fd16912906622822d0882110c6bb8a410a7e588c37e8dbf14ca374c109873b0f2244f4437958496a31cec39f8d9a9483588c37e8c331b662d446d1873b0a860494abb4443888208b42218daf1aee3d0452048158dfa1e4445d913d102a0c3414680851da1290629f8a4096b304640dd81929483588c37e8dbf188a365c109873f0f2244f4abc8b668887107c11684412c4636bc7a08a40888308b42219241088236bc1d28d770a7e2994269836110ea424467b4441a482110c1d2822d083e1a542208daf1aee47cc5b190271ba22d6429f95611fe9409e3929026a483110c1169241266236ba9bdc20d2af14cc63808695088a43a4a5f877511ee0d846bb8d971ba251142549394a6071c2caa4524188860e94116841f0d2a52fc6d791f391ee35dc6e98d97095249028a2c73f2b7d2d26458883906e1110e1168443169245146d7515d838e58dc0c151458d2a47cc6bb90278a7e2d8cab68dd0969336bc4768443045a152434a8b49204e4512778c1e51de145166e8916316c6299469181c7271e056c7f090718fd24572813cd770e8e29949d04b4991da152434a8daf088608b45a48d770a7e1bf45328dd11ba62d8c39d88db0fd24e3c0ad8fe116b3458c6914b498d2a35dc29f8a6526fa374a476c443045a) (q (ReplayFast.packedGroup 6 0x16ec2dc964a818f031c11684cf8ae63d02116c695045a0f043018ed1018e1de42ab83c52cd64df403e809106c2206c2f8820b257a08740ad8163004a0d8c067849b08b2107c26796412a0232bc60e8d871b55133e34a822d0782155c76880c70c0659ac9be807d103617c42f5821d004a024495e816306c6033c24d8459083e056c1b091f30c6e082c1e286f7099e2edc6df8c7d0e5a231443c938d2c8622c25dbc41f27061cb417a88c510f24e3466c44cf9b1231dc2f58637099d206e2dd964b0ed6559a267c5f10416415440d422d976e32bc5db9653176e34ac2ab80c7045a3804b3596670d2a518476887790e0232841d283bb2286133a650c557018e08b4700966b2cce1a548644bb79a56155c063822d1c02343431b8bb72c8254048c383a51941461e2ab96410df63804a808d870f2244f4b3386952b0a17c2686c557018e08b4700966b2cce1a5495e85ec976f34ac2ab80c7045a3804b3583612cce1a547688779230e0e9495e85ed26b6133c36a8bb6899f1cb42678b591a19461eb3390c9a57a17c2695c557018e08b470083612cce34aa4fad6670d2a17ac2f683bb224e592a116c0c71da205acb35822d077643244fa5143894e12a4a6689b1282143566bb868b1835432638e86ef0b6a1dacab449f5818e05ac1168361074a34ac4fa96412a02361c6509145190d32866c386fb0f2244f4a2d91450dba2ef4abb8c2a93eb05ac0638ed10ef21a542ab94612cd608b41dd83611a560cdc1d2815b0e3a1c044fa85ed2a16082c10e81f722121da4253862d2192328463e9653228637a2864d187099621d4439882b119a43224fac0c70d2a155ca30816b2cd608b41dd81670e3a1c0431b865f13ea31f41d289a921a927d62ab80c70cbe18dc34a946102d659ac11683bb06c20e940b3871d0e0227d439e935b176f18dc37d83a50e5a2314463882310da2384b218bb70a7e1e425dbcbb72aee30829adc6dd0da20bd439388c510da2384265853f19a127d61d289f52b9a4356576872d094e5572695d66b1da2031c3bc871d0d2a0f1438090d50c6e17b4105821d03ee44243b484a70c5a34ac60e8c789a57435498686f71b12594c82a830910421b7c6bb85b11a56192c5d650d59af64c3486a8c76a61b1cfc39e8d56a1ab415437b93830e5a5994462944d1161415617a8cca845b05ac34a8557018e009c1164dab8df61e44419913d22824e34abc8cda9b131c2c3848cc6845b05acb358695045a18ce2f585f30b760872116c16b2cd6058c2ab8ed10d2a197c319821d00660c0c0fb83630ed24df49e3809107da5092063c0c72cce155c34a822d078217c44f6d2bd111f025c0298196845b4ebc06391392cce155c34a8ed1045a12dca728533094a1e6495e85f106fa11140ca47998aae1a5404b9054845b1a542ab93af28c2031cb338ed1078a59ac95e85f10bda0e941dd865f0e3e0df40c98119111e129c11696412a0235ec37d8798845b155c34a80c72cce5184b3592bd0be20eec2f6865f0e3e223c2538637074a4c3434a80c72cce59ac95e85f1275e0eec2f6822d0cbd223e380935b2c9108b6768966b06fa0d3c1a6871f0d2a155ca309667078a27b49b3941107da0d244ad90d4818f4ebc34a816b2cd6031c64085eb06960f041d283c5045a32bcb29966918ed08b634a93af02d659ac64080c700fe17ac1dd950b069617b48bd834d1aea0e941e2822d2c8254046bd8d8726e212a4ad0422d8d2a4ebc0b5966b1902031c03f85eb0776542c1a585ed22f60d346ba8ed106ee0f041d2888f045935d638f86310c5a447c6ba488f8dfa33d4447853f2292231443688e10996590c36a9380911f36ac4478bc30c9634ea447c6bf214a4c3495784a91b1108b61e2822d111e1c7c318862d1aeb0fb4972488f99ea35d4447966c9aeb333c5da8f871ae959b66bb92ab0eb959ae2ab8695003e025c1e6937cacd33ea4462886d2cb3238464255a19b0e516aa26d5a11835435686a8d7ca6e31bf46d08d99185623546ca530d8e5a231443684cb230f14fc76bc53b1b091e666c3930c899f1e6426740c7818e0f141e08514994f0bd43858314845b246c11640c7818e32060b3816302d601fc2dd85b922225964b2540c7a75e0d2c1a6816302d601fc2ab86950be2082c10e917b004a00cc9be8091019e513406388ed87da4f4a063c6370cbe126c34a855708b2107c0b5815b078a031c6548c77195e32046539299118a322443c9370818f246c20f93af069605ac0ad86fd11da08b406396411b0e461c2548ed6818f33d439688c5104621e49c68cd905ea0c3409180c6a89b1a54a26923b08b1599e37885bb2c41361e29f853b1b0d343646288cf10da20fc265853f0a760db468655a18d165682b32d5db041a2e9c29c8ba8acc704ccb2a56618da21d72b2fc2d706d5597629f901c983b33346858bb32baa30727a9c36d107220f441188912af2336c6808f5319c955a60b3807f0a3253fcab4964aa97f1a54a5f8f36a8c301f404180b3018251828a1c3a5083e450c642490f80c2243ab2dc53f09a5542e9dc950aacaf00941048275019d5926380851915da444402e805f018a1b1431a4d5b8a72356aa85d6572c954a5603f802b2c4140d60779168804f02d40134cf58e0e1c2c3848cf4818f1c9c4628879271a2b4a013c0c7004e129422c46038066) (ReplayFast.packedGroup 6 0x588c89588b11fea1d8443f88e70cce206c45b815b29e20bcc17e967318b55a16b408a8cad07156c29c86f90a0a2b1cb40c1c9293159fe29c86f9156a319c3c8886f0a0a4e0c6845679985232141098ad30df21414b3496791ab159f637c8b511b3e31346e985391176227465882131e8e14146be83ab0a16353a9c8c1230f22452c43793908ec3156c29c88b111ce1d82b3dc53f2cf3048c7695623ac461a2c3448c3cacef2264b3ac3a50bb54fb69f68586ace7084c40a55dd8a7e5772b38c53f2bb5598645b914da29a55e2475c8eb2ad316bc33548eb915622b489e88eb2cc20c2a690cd2115c231046c89569179d110e1098443051959be2828132a82b152c0b587130dfe1c5ca2e8f41096e15d42ac93650f7210b4a2582fd2822025c1b394150329512ea259620a21b1cf4886566d885a5042389c3510e2559a629f9648accf14fc29c8d52accb14fc29c8c6eab8f083c53755c384222deaad0cc772b270eac47047138a161dd437f90e90d0e0d8401395c30dfa571c389955d2cca564c6c795a115bd599637e8c292b422a32ac9d55d2b26598e29f85390a0a3562ac9c2130dfa1e4489e889b2af233dc5558cbd2b623d1c1ff9592ab9b55e4a438e9eaa271cfc39e8c268e271dd437f90e90aae1c4c0b585770de60bcc9b28449032a065c0dd81192a260db2ae3d5c30dfa1dd437f90e90d0e0d840138d1f1a46301c65b873d04260bd4184882b0e9214fc2828d08ab871dd437f90e90d0e009c2678dbf18ce326c54d8c850df256860e4853924dd56366ba8ba4ab0b1cfc39e8d8caad314e46ba555d8e7e1cf46cb5535a2ae544e9fa830aaa1708c430345778aae15dc94a962106920074012802f058a08141b280cf096252522bbc577085214c2a78d5692c4150e624d943890fb4e3443e8668a9af084ca504bc9841a2f22554ca8b2af62aa2a3bc55502d651daa5fc3ab228952060919186a8f71be4a9a5331832606544fac04d02650f1616594f2818f17ac02b821c804f009c0b583c5018e3b44a5f85590f721ccc4fa512b8e7a571a46ad14921a61d72013c8d5004d415603089f69e2f1bdc7e24027804e0f04b358695018e1954b3494809aeb0724ac68748804f009c0634d5589721bd2116d3311e2d009eac2822d192208b41e28c770d2a155ca308027074a08b4642853f0952132c43591411aaa156c40d87b902b627d26aac441228908b606394f1045934ae00e802f0265335643d886f11c1328602881969903048ca3d8972845b08b446ad055018d199619a912a845b031cad0822d02d63d042ac87b913e908b6ad0822d1aea542a319d4b30bd508b6a8995a10cca1a54b3586332aba01fc0b188d5078217aca6b822c91ab0f14aae815b2b8601fc5a88027074a32046cf83c516a255740ad95c300fe009c1d28c810776059c0b186fd2cca35545a886fd11b621fc34a8367018a4ecc10596632bc6235466a4c818dfa14e445888db11ce21fcae685390ab6206cae092ab280a331a319d66b0d2a544cad08665018e0f1417e8ca102b6570c64083c10c65320617e9295004e0e94b35869516a20f1464096671aba288c29f822d1a55599e29c95cda28a35f2013d66b0aae1a54013822d0bd5320634a82fd1942056cb358b510dfa0f14ae696651aaa3204695c5eb2bc20e946955665878a14fc6ac55cd85fa4a5429c855b11b61ee443f822d0a3e129caf04d55982223546aa5513ab421994ae680c696b313345ac9498aa17031c38a95130b6a1a542ab8ed12cd647cc4fa85ed0bd651840b183bb2c9607dc927862c9aeb031c38a82fd252a544c2da86952cd617b42f583bb2a16592c0fb835d1ae9573637e9667078a55740ad966511ee435422096430ab6206c8f595ccaabb55744fa56678dfa599ab34cc810bd5599e17e86951942056cb359295078a23dcb3290d50882590c2ad881b0f7221ec116886f0bd60e94470566591ee2d4446d887f1aee365c40d8dd2a7cb4f941a455c38e8e435422096430d16206c2ad8c4310fe570ab31c53f103630a2b24c5391ab155a600e9568ab9b22dc67b55a1818e56163998ed0aad300bcb314665818e199482ac7751da1199606394f11b6e1a543329055194227d417e955d8186535e0628366a0ab031c37e90551b5e1cf4a1988b111ce193c957943b1b5941560638665078a415476b94bf0ab236dca6b8ed693eb155c34a948107820f34a3089f4a9af557468b8c3519c62f0c16b94d6aabb599c25b95e0a9e31df476853b982460c3a332c16b018e1a54b3594f120aa36bc37e816b1a1a50cc46d887f1162239c0ad8d851b6e12a49c693b919c61c3ca028665024d4ee638b807f144e08b461a8db702d6578446a84b91b5a592c3278241277218b41668d74a9e305ac76b9054a94f1cec39e8dd4a8d31cf4458545f8ab23cdaa2dcfc519115136a108c5aa78f123c2ac8584a76316d489753af95ce4e0e0918972a6e31c7ca5353678d824d6e1658242a30f0bd48a54bd5988e453c3688309041a2f528a1c1f10f1220341324aa382462a8a2f7c5b50bdd44be1f486c0a1931bf49818fc519cd41561e28d609b571cf49814d898e164ec44704d83a25e4522695c4a728b5343639f873d1b053286b3391250bd93076380946896a31cf45a84bb7a70e20ac18486d70da24e0240dc4a928bd180e37e94f0845b))))) (q (q (q (ReplayFast.packedGroup 6 0xea41d58833114e45043a4882b102e16bc7e3866b145e0a2c35080d701121eac3da87d7108221a421084950ab6206c8a89283061d20562ed8cae8f3b14fc37c94a7196636843c8886f27062baa3b0c53f15461be4a53816b0a960d2c1a482630ec21e746558cf9042620523cec16b0692098c2a5853f15461be465788b12ce63f1c47386d1083e517c8a74761996659f4680475fa25614fc2ed8aa30df22a1ca538ed70ebe2fb49ee8c2a8ebf3b5c2ed8a87225614fc55186f9294e1d24415875f05e60bf447693b90a7e4e9437c88332282206c0ad84a90b5e1e742ab8ff50ec21c3c333967318b923b6659957b1a011d7e2ed8aa30df22a1ca53912b0a7e1d2441588b111ce3b5c3af8dd5195636642ad8bd48ebf176c8958aa3150e3b5c6eb86f9294e14fc41988b1228220e43af815b1036344c8ab8ad48ebf176c543912b1dae375c55692951546529c1a491252c42256c2d786f90a7e20cc453834904c619ac34d88b111ce081c00e96450aae525456b835f2cae23b42ad875f0e0a1b44b398f2d194923b64768d949e5b0fb431a4ad78692098c37c853f0e92205c9f293a5035a156c0ca8ad7010a28bc62e4ed79b4621fe2a5816b150e1bcc17e8305276a15d41b380b910fd368e0b5854b29e12b7625c85bf2a352a8e3468689188d20562a5816b0e1e0bd440a875f04c615647964a87950e009c56e8ed71abe322c2678d8115460d8466f4aa3804e368c39e86f7185e1a2c29d8aa295bb3b5c5438027221614fc56e8be72742048c5444add9dae009c543910b0a7e133c9d78c992742048c56e53afab0a0d8437b853f0d16508462b8bb7041a2e5a885d10b099e599a885cc7122160d84662510b8dee35a439e8c150d161e4489e95a72af13b5e5438d0d804e2cee2ed8dc4950f4ebc88584cf1676343437c8ed718662f9461086890a76236c458879110e6231489e958302462a1a76bcb3b275e442c2678ed7192256de37c868d1ab9562e8ff8492a75f2cec6b0510b9676176c6d886891ac6133c6c38d0d0df20d84649910b2b152cee267802716764ebcadb95130a7e2fac9d08123150a588c9abc53f0df22edc45891450ba24d5aaffc4a91b6d577e0728494ab6f1a3459d93af0a7e133c37c836127d6357437c873f0d1a14fca26549f8df25132a40c6f10d814fae34686f91aba36fca108c52a75f2cec29f84cf0df2176ca8093af17da311c615868927bb1e444379383151d4ebe2ed84cf2a022cec29f86f90d1a4f743c8886f275e32ba9eec5db099e36729dcccab2af633e29d2c68d0df2321c8859632a61b21043d5418d913a063259dc4cf004e2cec8954d5d84262eda59dd30d1aba0d8459d8cc9183223dc9d24b3b9676576c5f0930317e12ceeb2493a518a22cec5cac64717294e9637c8791227a55ec63b4bbf977e1cb2957c0e505664392895c5db1af5438639f93029b6f1c2c9d24d658a7252826aec68d0d1230626a9c727177f438474f489f913e3d1a2bbc55502d612c42bb8533273a59b2551c2f50f2244f4abb8bbe8bb7176c0138da50bb636bc2ed8aa30a0a30d46c28c911ac2084c29d86f90e7a1a2445d889d1e8e0eac2858d3a98d356dc6b24aad805e57fa554c0970f652a8e0b5854b28ba3d042ac85710aea1ee4b418f410dfe12dc0b5871728960c1417e84cf0a9615d41b380b90a0a21fe0f493308e274abc6db45db804e1c4c43f834b0bb62a8c6e18c9919d62b7439d82f5155214146c68c811ad12aa61a58ceb19320bd437f877d2d0205ac2a584b70eae14cc2248505032e35a408c853f22952a8e2ed802710fe0d2c3be86ff2d022a8c282966719361cf437e879110de2aa46b5938315bd2aa66698acf2902354a551c0270dfe21fc3be96810e7a176c38b816b0a9612dca2587570a660bcc2248505032e046464d914b0a7e35aa2edc87f06961df438986ff2d0a2d4455685db15465a04554850511ed2aa637c834b0f2244f4437967f155214146344aa9a7062aa2634ccc92af63062551d6630d121be4282879110de2a8c2ad8c6927062b5c5554c698df21a243c8913d199655ec60d4aa3a27a31a4551821317e62a14636c2f527d52a8e89e949f061e0bd45514c699822577c66045db955a1c4cb4286f910fe0d2c3be86ff18d2176c6a58c592d021c3c3af4c698a0a59922edc689155a1c4cb428b510df221fc1a58505117622742ed855b18b62b5e45888e7116d176e5f18c6f0bb6083c5c345db8b5e1a242ed83ab0a1631a2556c7132d0a2d4437c802710fe0d2c6368aad26f2366c6248cfb0a724f72556c5050d121be4b3c8791227a21bc56b8aad05ea527c64ac21322552ab65569383199d2b5e6168ad71aba084c9dc4c6d995a322464a86890a0a31ec8a283ab0a1631b2b42c87f02d6152ca2e8f410ab215c42ba87b92d0744e41a680ce96ef08445bb56818d0e43a2b3fccd72af6309ab3ec21305ea2052aefc2132bbd59e629f85391ab9568e0ad8192a82b15649f4d3e9229d4a5e0299296a257568c5f748b58ab614e41a4815b0ebe1b3c45a487f8e2650545a880272c4621fc6e38d1f1b1e156c29c8c9b15be1bf4b4047618df61d8243fc713282a009cb11967d16a259e42ad85390df259fc43f968115c921fe389941516a2155c01396232cfa59e4b3f855b0a721be4b4196850982156c29c86f9004e) (q (ReplayFast.packedGroup 6 0x14cc26785752caa0d9c09580c51b9515fe2aa84e1088a065a116c57f1b5e08b42bf88eb16f20c445d48bc10b5e009cb1189970da21c1c1848c251056191477d4997a3aa438c3228503174508b65d4822d06a22f042d7857f004e1554b1188eb132e2fd438582f518a5265e109958719ce303c3839600845b2ea4475857f0bb6009c1168db1095e323c383870b1b660d84670422d97821a245d48ad711d615fc2aa8703252a1be42578b590e0e27bc610899718a60bd45fa8503273a302c11688ed1861314e2578c5293df1a245e085af11d62d643838ba90afe084cac390e30c72191460784af0e064a54281939d13de23b469b4b59975212bc5e088eb0afe15545ac8c3906c22fd438582f518a730cc2818c0a98671914aeb95f529152d665d48bc10b5e1a24475857f0426561c5ac8c2498573d9c2eb4c25981e0d842818d3c981f140c65d4c018e3e1bd451cc5bf14712f062bf85db1b692b5e77f857315ad2ea6475857f175230cc109868d05162a1c6d987072c7a191c5e04ba9980216bc344828b11d615fc607870723aa2ea4344873d0df24e0429d8c24981f30041458a8711d615fc6074c01875a3002607cc3918d256da600c57f11d60a2c54386891b46303c6004c259aa2308410984c8981f1a242d7870723aa2de45d484c92b31300637c8c3918d2357256bc703096205aca25872315ad2bae5568ad691d715fc648475f877213822bfc8eb0afe56fc3af48f78a721be4600475f95d623dc47585390e7e15fc013875f095e15545dc8c492c460d845fcd30317f12ee6346889a95d723dc475857f15d61a24b1f4aeb8ebe1a2447b88eb0a721cfc2bf86f915d61e4489e88c70a06303a575c75f095e155434488f711d614e439f857f06c2226c5fd85390d12438254acb8d23d91d862d786890ec1264e2d78689171e4fc4ade48f791d614e439f857f0df223dc5f4868d284231641b08fbf195923de34488eb0a721cfc2bf86f91f7e23ac2bf88f706c232c247bc6890df214e439f944c91d72a544758351004e588c1d6857f11ee309c6cd82130e0e58f43238bb891ef23ac1a588f6831b06342eb48f7952a23ac1d688f70e0612bc1a8857f252a2bac56a8bf31326433446190d12c8a309438f86f50b8216fc9ce964a95d72b546164a9591d6009cb1183ad0afe2f8c5758c8291ef15fc475875f075a1be454a88f7184e30063468fc4952b15fc475875f152a1c1c1d686f90d1216bc8ea8ba70a7e3f12575cb87041e191c5df4a95875a320c2d78be30d1a1c1cadc95bd170d23ae2bf88eb0e462bac3818555095e512c0b58a9518561c1c6298c01150a4524467883f22ad314e383868d1eda16ac10984af2a1a452408c88c52cee1382615caeb095e23ac3918703289605ac1b0857f152a3db42d59643185a084c2818d3516b3580432295f8952b12bc3918703289605ac6308a9503920d84644870703b64522575c8eb0afe2a1c3af8aad16b22bac34687070df23f1447b853f0b5e47545d34b598df22f8cb32868d28b52ab6556816b1e82152cb1085750ae20d7400e8025292a5092476d3fd2c5a592a475c57f11da1d644758ad7116630ac383868d042658f432295870a0632e2459c8b315d7309c60886890a7e5662459d3eb0a7e22ca475c8ed0eb215fc56b8c6118a616044754ad782d62bac7a048ed8afe1d7c4768b5915ae30ae6008bf3150a2f560e4908295af2d6456ad58719b123b63af8b59190923ae9f58be291371be4109889b0f2115fe14584af0afe14e439f85550bb632bc55186f90f2258ac44dc89b227a0c3c18481190db659d4270457f8bb615fc1d68d9c8aff0a2c2aa87030bb62a8c556929511da15fc2578723289605ac6438c2b1b32288410988eb023213841d28f47112e4344b228d95273a57aa475d59b061e209c44e85031d3e100c699457f91da1d6439d85db11d605ac6438c2b1a26336c56a93a5042659840e4857f1ea523ae14584af0eb2155438185db15460d249f296552896098c0dc81190e3e3bfc6ca8c871b321a7447548ed91da0a2c2aa85db2caa140c0b58d33177a019c56a48ed91da0a2c38185db095e1c8ca25816b06c23682476c28b0bb623b456b8b599dfe05ac2b98aeb8aea4f9256bcb77190d23b62ed828b067e009c10f870311da58841a48207095e53346278d291a0232ccaea8bda91db06140b58fcb1a26072456a48b58d12354a459c5392bba160468347958c8e2f621d6d29507591d8632395bc8ebf0a2c54385db0ebe2d44b3c87610f2a1a244599357196122ce61695b71911205e37b8689116223147cc93032b6e2ffa3cec64716fd1d86b3c86f7183e35e463d95952b611d7e14586f7150e009c6be853f0ebe31249bc8d5d19591d7e1458a871afa14fc0b5834904c6152c37b873d0d121e447e3886f083e14cc79b84a70ab22d62145c28b1a191a86ac495e28517176c6da85db0516312a263c2f50e1e22ca1d6c16b06924494b10895b02d60d24103834f1e8215c489c9656851744ac543828b05e614fc2ed8aa30df2529ca6b881485171d7c895853f0bb62a8c37c8a87294e1d843ce828b1b32156c45888e7069622dc67c428b869616bc2ed8aa30f3a14fc37c94a702e620541098749106622ec4159141113a0a2c13188b519b60bd438784c706190a2e10986f90a7e22ec44e8f47075a) (ReplayFast.packedGroup 6 0x222e2ed802690ff1c8431648178e761cf46bc457f8c8e2e82186c30d1546009c2ed8d7b0a0e15fc6cc8d490a7652fa2bfc0270bb6141c2bf481584262dd22edc5671e8115fe6ce8d4d07560eb42bbcc4b042632ba1d6c89f11c10c36284802685172164430422d86ba0d7c94a802702d6588489d8025019e10a42b48f36818b128c24e80ce804f08b406280271b4903161168027018a0a2c29c853f1b1a0c346b4428b804e08b406285db1b821bdc1458dc32c463f12145c0c5045a009c64c828b061a56142ed8dc12c460d849818cea861b009c2ed822d018a370464c887f075a2b5a145c0270bb608b40628dc1150e370c383828b19d60c344758d8c861b0bf4556428b804e176c11680c51b8230ec64c8bc92a55031618685390a6e031417e82f30de60a2c1168027102a15fcb0f9619143228549ce870b0aed15fe17e82f30de605ac48a84cf0a6615fc08c812b102e1c1ca4589b52cd9205e64f908919e12056186853f045a009c6b545778aee5042062c0c5045a009c1d68815061b03141a5830c8b03231caf2430d804e08b414580c506a20c3438396230dee3e52186c73d18821a2cb0e40c5851608b4013830d11160bf406288170a72586468785811b21222e186828b045a009c94a888b0a72226c3818ad7095e343c6c88a15273a1c1c2c0914919a6230c868964511da362a44dc22d004e2bacb33488b861a0a2c116802711162b5c44d95ad0d1631046118a890e0e156c646489b8e7a1bdc7df86f71a41205e39e88172b5a1a2c5fb8bd51511222e186828b045a009c575888b0d163104adf8c2291171cf437b8fbf0dee327c6208bb7041a2f3a40bcc7f0dee4c0c7e28cf08aef0ee4b09430d86c20c340139623099e0a2c1168577102b14e46c745778dee1cf44588839260632d48ab8aa6861b0d84267828b0dee1cf4116802718ae5674b0f94208517009c59d822d861a36bc2bb881505161554186822d05fa0bcc4458bf50e16314a40ac5db061a36d2145c28b150e0c3411682fd0aee205c2d7873d0df2226c10988152a56330c29d8cd09137304c5fa95ff1841205e2bb828b150e0c3411682fd0de64ed42ac88171117084ca958ce2902f2fd44598c38902b1a2439e90c88aef3244186c815061a08b417e88170aee21fc445853919ae561c613488b845a0c3440a88170aee21fc17e82f3004e588c37c938710560c24109951317f121fe2aa82fd05e61bcc0b585330afe0464a4584cf1a3915de40b88150aaa0c3411686f30bb62a8c6238577294e222c18685db148a291c40a855510fe08b22bbc817061a176c623822d154620542aa86f30aee5404445cd990a72226a2bbc30d0bb629145238815045a1bb43738576902f0c3437c85db19562fa43468817195a3e5c4458c830a723efa445c22d061a26ec4de88150aaa21fe18283030de605ac299857f0256372a40bc30d045a2fa434685db19560bf462c86f9099e36fc64185392841205611682fd05160c345438d1d102a21fc40b888b184e3124475c55b2269222e5a8868d2c5e33ec47b8cd6902f08b417e830d05162a1c68e8815102e21fe29f8cc91e9a306240bc6f3276a15640b5854b05fa34741829149119a22442c381bb2661205611682fd05160c345438027195a20546a58b8d11c63ea240ac22d061a0a2c5438cad0de6009c0b5854b276a156463a853f060a4cc454a81bb23e10c3611682fd05e61bcc40a8817061a21fc445835111d6264c383914911864344614855b22c9264e2d786892c0923ae2aa85af0d121cf410988eb2a5614e466c488b950e21fc1868815045a0bf4179888b2ce2265c4c9488b8d121cf437c82132a565774a50487f845a0bf440a830d111621fc5f18bef17ba156c459487f91160c3440a822d05fa268c43f88b318b5268e43f855b1909222e1a8881690ff317c385876117250c3640a822d05fa0c1418182f30de605ac2a5853310fe15fc08c812b111605ac2a585331e821564267830d2b22152ca2e89a31b950c362d786890426582c186952b11d2209c44e8e9f0c8a45942818cbe91171bcc7a0816b0a9614cc2bf812b0ab2133c18283031116238c86682fd18b5222e2a5945d138a372a43fc54b045a3d042b885750ab251742678817102a21fc0b5854b05fa0c1444549938b5e1a245ff87072c0d222e99881bb03b2264c44585870a7e307c4598bf09117222c868834d22ca268c06749938d121cf437c8213293214fca959591199d21fe1168f410ab2133c40a82fd10fe2fbc5ee88b391c6433243fc22d099e205417e887f18be1c1c3b08b8090ff20542ed80270e16264a40bc815045a031440b88b310fd265e3448daa91671554344873d0de60bcc17e88b30a72226c5fd86890e7a1bcc17982fd116614e498148b38aaa2b545f9870b1866140c604487f990a14e4344873d05fa527a40bc22d018a2054344873d05fa2a1c40b887f116614e4acb9357183d22ce4598c2c90ff205c543822d018a2054344873d05fa0bcc37c82131aca22ccb3c93ea902f08b40629665150e205417e86890e7a1be47df873d102d0316062887e91d71be4b064815902a23ac145822d05e61bcc2ed8c4b0aaa16bc344873d0df2084cb0596470f2123ae1458555045a0c1418186f30bb605ac299857f025624542819166818b59342aa82fd060a0c0c3798eff02d6))) (q (ReplayFast.packedGroup 6 0x45b2871c039010d43865a8812ca193145c0b85089a43a0b6a840c60f0de9414e12c80689feb0e3c23783d89f8f00e40354fc5883e14b27dfc07900ee3a5a6d0c2b3230236827d4c46d050a4aba7ccc079055e09fc8c14f95855e0b7a021c177008602227c5c8470f693e162da864f0bd90b0e0ff82c304853deea9f81ab03253dbe0068013044d3d9e23c846d0b0926e634789b89ec310c49b24f5b8a8a15ac2974f53859609227a6c5432c2d38062a38e0098573d343668c2a9e9b58ec3934f478a864e826dbc6fd1b6d3cd623384949e5b1be4a2b86cd0d9654ba78ac7090d3a1d6a785c4b71f193bee02b8c5897932bac5e44c318e1e30c2774c6010bf2425a749c2b11d253b5e13b826b004d3a7e0d4807f01de46f257cc18902e128fe01d80f902ea036c0af8cf900d528860d387fc9437020416180ce941b11bc1c783d6940f03e40ce815e937316dc33f49ab8a8e2be24d2c0dd00d91e0e1278782923f17c448f49258f4a01aa47ac5bd1b651f5629f93a082fb44fc0be4235846a181a382d5151ef517fe20f867c8b030494a414103820603dc26644d387ee42ca09dc13b00c2140c4fb42338a7e584209dc71d0e3e1c8c38b870509d604ec51f89c313ba0bd45138a55141a52ec06180b500be01740118017125604cc091823314423d044a881e32906070c4108ee91dbe4344300943a8467048c39d855b270612a47858f350bfe21aa09dc4eb0e3a1c7c3918705144e24944d289c51372452446288cd10da1f54448813b1e8216044d8413b8046005c0998907144e26ac29f88f5018602d402e81e329aa24d426684d322d6070c255855d0b16056476f803f01be08d4119813a924b289c3918925139614fcada890a924b1c148a488c510463a7c76b8a1b118a21b4503938312493b5e2758f409d3f5354a414dd58e3a017c02d84b70ae613fa6e5c05d00b6370637886e906611e0e01e8783266536fe34b8df70be136ce349938897ab189c5ea4da388d23e2a6d0c2b31f0922260a8888895ab026c56a46698d1219a2475c54b11d5366e3449568968f1dfc78a4b39968e2ce26ccc6992101365634494c69b231a549e044ad81ae12b26c6c6911edd362e06a8f5a994b15146524a478a96291a66bc69719ad35e637e94ca852f105c14b41278dfa049a22ec0eb2639116e22e875508b508ee30091c7239608ea6b4c401007e01aa400c8010f4a01a400282389acb05547c583fb0f9a234c00880032689357603b91989aab1be4ae94d538df251526a8c2e505c6033a6a5c0ef23cd076e0ed87269a7b047ca45435b858250c21acc35b06b2033a69bc1c70a82161a69ac55b116d34ce04791709a5302e48f049ff80fe01f44ff4d2180fa020c2304d1d80fe020c2994d13a3764c6c22c4d0f82960cc2686c4710a3654e2604cbe91811341e03f8081017a02fc9764d018b720ef42f54cfb8a76451267cc7d90f41189631286f499d707749a44ce18952134266dc7210c61309e2aa8c270069335e2dd82190bd93356085819699a302e48ac4cbb8332065408394169973059c08b4cb58e463552656c1ad27c932ae66a9266994b159c9c74c99895e57da647c3bd09661382646c4af2739263e38f924492b301fc0408348920b24144ac8067131d27fe05980bd13fd31660418c58990f14fc2c54c8397d231fa523c169148d31fe25b93e098eb49d429842bb85760b0433f4bf98b6e17b45fc8c6980ae17aa630c0451ec1031e37881fb018d317e0d8810d029d3176017936898b30e4c01a4c538dee414a133c66704cd20964128308988f0b241224c3b89120fba61cc70f278930ce2168458986355e491493c482cb05942974c278252059cb2a496580c22e8c4b24c25807a0c6a611c72117d21bd2609c03b00d52e8e5d195192009303e1068c0b85ae0a22271c4e309d64422604c72324892fe62db8683241a17b25f4c2ff17d12fd62798bf389ce1bd25f8c6f723212e8e12c8ba297d30c0401a4bd58596091246ac70711a92b5e56b953e979341e4129904897831c8c25d83010de92ede2ac8a309753026ca494ba3aa3240da5c6c05502652dd60a693c891d320c44744b598aa250aa5a8c10902161bd259dc3350e712bae12f8257206d2b5e0d7819295ab155c99f4aad89720e8a551d14d28092a561189128950f023c0ca4a47897e14ba2ffc5ff0dbd29164de85b70d2609cc34180830cfe026c2ab9081296a10bc15482c104320bbc05a80ed006a059c0ca4a198ede1bd24dec273137928561a692e693df15449ba49bd9da20deca5a49bb842657ca4dac41f2201109e8809363084e441a4d1c64716f5265e38f862c93271c1c3858cfe91ef18e465148ed842658f2336c2630cd923ae0b58532861b0c34459c501004d19b620f866c913f02e405b83669137054c8c646698b5e19a231dc63b1b99222e32286471749132615f8366861b0c3401396231116227c5a8889b116613246548dd32ba2365a459cc4d0e0e23da264c6f91166084c5db853b09921c1c6cf48b399623214383853b0e52141ca84489b804e35f46bb8c1b18ee1c1c109889b1aa5227e4459623061a1be401394dd2aba227c47b88eb116623b46cb48f797d630a4476c53b2a9123aeaae86f91166084c264954891675574642853b2701227e0138d77183631dc2d78213031a226e32285071a59) (q (ReplayFast.packedGroup 6 0x523a5f0c4ef09ca1bd2581c4f509f245b2565d0cd19e12a0e5058aca94b329645418b0502462c0a541c11f02422f8252cca8314b2049453f41658a96059263ac55708b12e763e588888b531d4c3a586ff0e0616a428a47bd8e021ef25c1c6ff067e379257bc05502692bc637f833f1be1295e5378a75024a295a3c1c38f0f052a7e23c90f294ef0e4c1e84a7180220f5a535ca532046093c8244a5384ae09748024a3583660d22505ca6b153e2c824edc9f113b527fe3788677069127c64f881c903862bc24f8cb9d03822bda4edca7714e2071c52b49a18af6079c06748ffaa3e23fc1298f0c9307400c805497197062dc45cf496d803a00cc1e8494f895e546a4a4c1252639008601089c092071a54481494380fa01fc98b4931823e57f2481c55307923482010c903004201f403f811903222522010c021126220ac46793a914a60d8486689da9263020403f830b05e60d22481c0211262240c4fd864b130524c64a18a1f12522704010808300fa28d432289fb129e26844988a0b0aa64c62498c021138224a44a18a1f146a19144fd894f13421a64392808100fe14ec2548123099a21cc46693a914a60d2497583510dce24c4b26895f8aa24a2a4a7c2130a06282c29d84a902464ce2481c695017a02cc48183c1093e400469049499252047c4a74943817a02cc4a1807f194a078a4a1c54b28b924f68b388b6920b01f4040928e9207020c03e83c108b500860108a4c83cf030405e808300fe31d2010c021005a00a400c802b03ce142ca7f41e7aa0202cc0f38019017a257c0f4807d00fe0644014966e85471d3c4ff41e78a0a0064014812f12be02cca8095130e2a02fc03e8081005618dc48481e712061ce43a682ef298e0a8a481c95f016602fc177895f066a540400c8029025e24240f395130042020c03e8081005601fc151821d0446478493984e5183a0bcc18e890311ff095c12f8f02854701f404082a3120a542ca5f41e7817a02cc0f3808112863b8447f893d039225224afc021017e020c00c8081005601fc31b89f1294a090c1a484e509d2141417983730a6a519c10e90031207257c481896d190225c2a89c3e90041542e14182811de954062848a4ca9471a4c9715319877e4cfa76dc69921d11a1604180810d093a962a09564930f4b943404931803200a409680bd029e02cc19c81e11d8d1f1631b83fd0f89008605f80b3149a24c401082ef28cd00864c18021126202cc05f82e704ba097c00c802b043a261c1909016804300844988334930f02fc059801900560b9c10e90028043008405e80c1016602fc89589310c6e02fc05982ef1792260a498c021017a030405980bf0c6e27c4895807d00520064040802b00fe0d441a486ed0de23a94a51949106e60dd43649319025a519c10e900312fe261c4be895f120624c434e811f1db5400e12b825f04ba400aa78c7af29af473450654cb8d2a51841e08d20a98f0a9c10e4ea58dda3a92a5fc07d010239ec73b827f1cf94bae040807f25d5524606080bf01060204a4854bb82ee073a94ac71b0b7a4a52a50c4b70a694ece34a93b2a93f46ec98d845ea9371a542f552d78b6a4b5a6fbc553079237dc6c8549981261a6415482ab04de03c4b128034a32319148c8549585260afc1a481b3019d517e3a392678c8e499a59ec5410a7e2cf2a2dc4290ad214b2a2bc345054d515634c82e31aa203142149100a89b020404192d88b4316ec10c8d9085f31c0434b87570792026c7a88ad508f6168417c937d27ce12cc680841b0e66197c25280ef01e21c7c0ca82a728530d1c37a42f987923d4404d8eff02d6065428190f682370be408d830aa84315044584c8b991639aa9f5c2cd0cfd4f8624392c0a7bb481c46053618dfe1c0c65793611af52a465488aa1024a2972968c42b0cf9322e1fd8e64921b226448686db0bb12f9606f80dd1c89050e07b814283eb07bc0fa830897132e24645820f17c930be02b92d107a12de65bc95fb185d4f1636d8308a7831c0437f8660a773496c50652cd8d1a4b329d7c1ef056208e29d2c79f00d14e2692d806ea70f4d7c506538181be35a29bcc1f91df54436344910ca6d31b9c4ac53639686048c58f536182462b9a9a2c3e90e021bfc6dd4da181ca36824cbc99727a60fa433053338e22542a993c5bd0d6219fa98ec54322954b9e3819326a5af0b0c31a4205840a09ea966c21318554abe1378348a52b1ac43155267842230aa922c6970bd93026604803486b712341ad523988623cda81ec71b0d6218b2805d00b04a6093c80d500ba016096481e52298e6a4b327cac0dd04be3e5290ec1f726c123b6383868d11d947c62ad9542a3c31d541535191a8523dc28a6c48d247145168c89145229917ce34a85f2a397041c085852ea37b15542704d4b81020b1c6a5519182f6453279cc4771e71460601f838d2a6645c6069806c84a309448119079049a4122128d17104b6094481b5171a02e0954802516791de0db28acc6fb0a8622c28a8c6c525ae1b1a8a6cea102ea3a628a2c1791f3936ee5fb914517ad2df65e68b9104262df264ec20d041e32725fbcdbb229a2f2a5eecbdd18ae08345fb4bdd8422083c5ee514d8c722f426ddc6410c8e36ea8a2cdc50c7a373289ac6491b8944aea4d80cea0a700f4829510b84be01c2400c25310010c9e1248245064e) (ReplayFast.packedGroup 6 0x89c74380df27ea3a0c3568e79019610042028e811d164c3c274861309e23a247468e711d1e579415c8d5d2be92a7e1138e87153e11ac74493f5238313a47414a9f953e01dcafa4a9f844e3a1c06f86ad1cf247047458257153d47069fa8e8329de3a343098e7f08264702a77c2271d0e037c9fa8e830d5a39e40cd95e50572473c8ec806b0006465ca7753f5a7ea578aaf9c3f325c14fd61138e87035a39d4996c0e308d235928ccc86309253a3e23a932d1d05089e0d681b7036639d47389409044e105e3e688d2844f089c74581b91d1257940db8e71036650240d68e7501b6105c7478e83265a39cc03b86ad1cf2066c3d2921f1cee4664932532d88f211c474695f31d0946663568e7901920ad415893f49d1f06cc7398077035a39d406d81b91d1206dc73894092bca1ab473c819b019211d4176955723321f3473e82b50f4a39ec90f932d1ced105e1f884171d0200fc74782ecabe70e644bd53f59cf639f4996c2912659089e11380db27e9089e3568e7904ae089c74183fd153f579454f918f00e1089eaf28226a9df13c47384227abee3a1403d86ad1cf2095c0dc8e892be6066c06180bd1bb6089c74694ef243601a47408037072243b438f84e50c3a504437a54ef83361e7c3eb81b7036639c4739940929dd57de20783990d5a39e412b81b90c6e032c8dd91170bea10e4740803f080601b43cf91a3239239ecafb911f02da510aafbc5bd0cf218b2af9c6ad1cf2095c0dc8e8908e23a14af984032a1557ce05281b91d1257cc3cf84711d0a01b401f950aabe71f1c0d681b7036639d4738940911a52a7e0cd81b703662a7c738529f85660b7a5eac0dd20a51ab60db86ac8403080430d82448d5b4fd4738929f01b605543568e8d17aa07dc73b803d00d21e7c3e3819b2be52a7ea0481408d5b055406d929f0336540454f95f70002000c01e91b71cee0acc3568e7cabef579494f80db153e4974afac1b31ce54a7eaf2929eabe705040d99408abd711dc746529f81924a7ca97d51f04914a7eaf1929f1d161854746861b1d0611dca9780b70192090c0fb8e7704b239f41778e7f04b20dcc73e552f9d063a342fa819b062205143e8885307ba0f7c032800d002246dc15b952ea53f032412e8e771cfe0c847674bd58192091430a8e8b17aa3a0c12183110bea066c1fe81b91d1211d4aae8e71253e0f72af2d3f502aa578e0db8e70abbb13c474153f5835a39d29d2c41b24652a7e18880c904860b0c0fb8e7b1cee01e415b8a9ea5b70c4412146ad86be45e2113c2b90bf2089c4498005274908f602f8021019e503c15682c9057e39ec73c8e7d00f207cc11e823901ba541440286ad106a101496d8e870cce4fd4742518d81be48da54fc1ad037239d454f8e8886370adc74682af1cfa0c6c8c6535da6ba17d47a9535d8146577473e917926ba39daaeec2af2ba954bea978e7aabab0b0c73d529f909e1f340a248a588ce0e34211464d914a193211ec0210bf617e4741929f1d19002e004800b0479574e16495151cf1574603c81f304a65412879ce8d017211b423b847908e63a1c7418e891d0a43cc2de940ca1e70fa488f856721e913eeade81d08637189c74186151d16034401e83fd04ba01b43cf87a70636207c73e82af04fe0b7218dc0f11d0e0c6c234846d1d06189c746431b81e23a1c01e85f509f60c6c74144fb81da39d406880790c4e3a3415b90f3112639c40d084faab7f03c4743846908d613ec741518d81da39d40788e8701a202e48c68e792ba256fc12255d181a203c474380ed1cea463473c80b92ba63a0cae88244aba703b473a80f11d0e03446b255d181a203c474380ed1cea46341008e78ab7f376c234846b1d062c0c744518d80f2055415a824f231a43cc188846b08da39fc7448e8d06e63d12adec1552b73053c73855b7855e09fc1325343834e06940d08e711ce64d0c73a55b19092547c86c90c51d0617d430a83dd07fa3a2a916c46b245956b62078e86ab3b39fc8d48e76ab37003c11c559987f6163c743525985620ad473e92591cf550061cb9400ab2f39fc1928e70ab2b39f412c80e50566514c16e827f1cf556269ac83fb04b200f4ab4535d84ba00f49ae558586e639fa100cddb040608045f05583a4020dfc73f556981be01b2ab2c0e5093155761928e7eaaa70fecaa1c47707b954ce7678e76aa5f0b0ca8fc3211cfd546e03c9552aa3313b4738551581ca0ae4129951387f63ce2a85c4391d011ab605085f904aa472440288352a16198c3338e850d5a447aa85d2db2a0311dc23c8e83298f13a474454bf8bf2095499c948f80f201dca38ce7b28cf0d1473953398562089c3df90e503da07cc443827d1cf61aa41a2866306825882356c25503361ab424793f526b239d40ce81a126714fd6241805f0bf20954a07931d9cf647248d1879f08724d3c74046ad815a3a1c1fc8e830d5a4c7299cce890a5239ca98ec399090610dc331849525b6221c43346ad9d0e0fe474182b10d5a39cc0d181a51ce213ee27d8e888d5b17e405685291d120d1473d91c9100a21a441a84990abe1ab298cc2591ced0fe62fb83f908d20f748e688632bbd45168a28e7524fe4c5e08691e19ce606948b3c4ed1d1145160ce8c5f1ce5402e300838b08ee0f7a801c61128e11036206897a9fb7597c9fa95769dc3160c7ed4c81a28a)))) (q (q (ReplayFast.packedGroup 6 0x109407a8155232d249630082530f7d1f3e06e82471ce2069c0a38e830f2639cc212803104a61efc30085fb1d1a3a2c3e7884d80f201ec73d8e85090e19e40b784368f9f091c7388425034e39fc07a9197236a05541888e7506ea47ea3dfd36f1ede0f7a3c9c0290046091c0ad80310036504490a46af828e3a0c1238e7101ea008c014822701a2037c0678e8708fe11ec7448f831d0912eea8f8242828f091c7388f75028e1f3c73c8e7f0f2612ec2fa8311084a00c400d80230052089c6ed884d124a39f446b83731d0e0d9c06f87590e3650446ae8257049e3a2c73b860d0c261bd474681151ce601dc3df88870d5e198c69f4d5d806200a4011801b048e109425d85f50f26213411389251cfa504446b8e8701be546c73d83452429249625d89250c3a188c018801b004600a40178ddb24ad249621280dd0f2612ec2fa82532a3639ec746933900ee519a426c2bf058a39f473d80dd04a6546a3e7c147062200bc16482428f2712ec018801b004600a40178ddb2a023a34311861d24ad1b1631395011d191896a078e7a897700c425d83ef2b5a531c06f82471ce2069c235803109760fbc1f882471ce2109407a86250282465c3e68001124918960a382471ce2055473f941d1ce915961a28e7a8977051c18882471ce2109407a80bb08ca1224241847d1d123a1474381a700f6037c73f91971cc6055473a4147848e39c421280f5028e1194244848308fa3a247428e87034e01ec06f91b4828f1b1473e86251d0e00c42b284bb07de091c73880f509d23a240d381470f9a1e4c0aa8e7526b248ca3c9c0dd0bea091c73884251bb6200473c86210c4e044c7468e7308f23572362c6251d0e00c42b283ef004600a411386c501e2235c54f884d21e51896a6380df006215941f785f50976091c738842501ea376c0d3846b236a01dc0058e731cf2044c31045658f261f343d287cf1cf2189473e840b08261592312c02f044e1b1415e86248f9f1e4c3e687a50f9e462c1f884252102451473e80a50d8945161f884251ff2095c2098e8a9ff33fe4036508184a6479c7fcc005046d1e4e1238e710f263dd60d394c68f27091c73880f5028d1b1615f82471ce2109407a8031004600a41138ddb019e235c06880ed1d0e39d40aa819f027e46dc3e6807700021e94739806b022604541f8840522263a2a312d3f51d1a189c12246198912120c744851b1d091596740934f1d15091e2b28247059a3a32123c565048e0afc73e42478222043c0178ddb0c4a39e430c8e830c42052c12346198c4a39e406e802f021e044430c8e7f021a39cc0878111084a00bc1929145048d18666ed825f1d1639fc19282470c324202312c25301ba13b47448479262e04347398077084a473c8e687bf231613c474186011ff2018a2b2d5dd0aca3a343c980290046089c92c80cf01a2189473c810d1ce601dc212860108ee1b1473a819d26de545a362c0d12a264d622b2c56524b21b1c6ed810d021e0444362956b1d0a4cac7ba8e82aad719e41a446c58aca49643624f758052008c1139259019e03440868e73084a03d4237916700ee069493287dd1ee915960148023044e496406780d1021a39cc03b8111021e10940188ddb0eb21dbc3b886f51d120694ab58e8508e2146c93288850ac91e4e92c86251cf2044408780311bb6095c74587931d06104c88947938052008c1139259019e03443128e79021a39cc03b842501ea00c4ae28e8d0c02094c23b8e7d1eba03c473a8e87033a39fc93287bf0f260c8c1b987dd110e3a1444f81610eb2145c3578663086d57163128e7924b2095c7458111021e376c80195c51cf61b1c08781112006579436155c5821a043cae2556b8cea55aa92cd259044e037c74380dd01b639f473a837923ad4c869908e7ea4b34964a778e7ea4b3119405d86251cf204347398077084a49943df91cf0fba462c8e692591d1a57d4241847b1d063a1c30088c90026018c1298e7d2b0a0bbaafac10d1ce601dc212846524ca1f7407a8e851eea459a92cc0f5091a121c92c8e88aad710dc9fdc5490a5d18a60118029044e034406f80cf09023a1a312d55d0c49188631086290de945166ed84fd1d1a11dc2fa80770e3e1bd43078e8b07fa45143c54625805e090a212c425055a00bc3128242a4b33dd47424625aa3e109230fc147222a283227ec61f0c49109605182ad01ea00c400d80230052089c73c82b905620ad47468e7d1cf6496474384251eba033c73a9411068a39cc27e8d3f1cee4fec361803d049e3a242c1956b022212fc738843702aa3a1490f8cf91ee955ae0578ddb26563a0c1fd8f9089fb39e415a8e7b068a00c401480230036504415c8e8d005e376c33b956b1d1212ec92b84fd022d55ae73c82b51cf60ae474686791d0a0d1473982b11cfa00a421280231eba39d492c8e87015e02ac07a85830a363dd4ab587de884b39e415c8e8d090e3a142458e83071e12347448023056a39ec1588e7d015e02a407a8031003600a4a0883451ce6146c7ba87db0fbe217421286631a7e39dc0f7803d0f11496615c8e8d044e120492c55e58ede19dc37a5373a6e60cf2af1c4870cea510aa77c323228948b60d0922ca7eb11b423b84731d0e3a0c742808311ad479e12989a4953f0b048f346ad900a468c429879f07b2001c0374267856e099a113ca9f07e2) (q (ReplayFast.packedGroup 6 0xb8474683f988ee2492170c25b1d0e398c1008e790562094c1ad85fb223a3a14709931c84b70f4c73182011cf20ac412980dd044e545430883fb08d23a343c285f504b639ec04082c7019e016c73882e111e64b1a12dc2011cf2398c12982b108d203741fd87850bea545474683d30c220b3412d82e11ce24c2403f91e085c3069c1978e8884b7080473c807908d20fec73182b104a60374963420185920174731822704023a1c8df8e8505c23a0c7ba825a85c30804743805d044e11f4067802d00423a2c30d84112635096e1008e8700ba398c113825b1d1211fc50d80cf1cf600841ad8e8d0cce0b841f885251cee511c342897e85c311fc252959912cd096e1008e871cc6051c113825b07fa0d6c74682e105660e3c237807b01ba473c8e683df056603749b688190f3e051c11385f5288e39dc82983e71cea1abcade43e7856647748eb425b88de01ec1008e8700ba398c06e825b06b63a3415987870f1648dc2fa803d288e39da170c76d034e56e212dce63044e008406784811d1a17dc159911d1d1e39fa100c05d1cc60b3c11382011d16008412f8405019e0b8412d8e8307f23a343c9848d090e092c7448e8506221db4acb861f141a000c42987a91a7d0b8674584051cc6097c1708e8307ce2e92170c5f508ca1014731825f01ba089c1fc8e8d091a121c3598e891d0a490c42891cd103e218cab288e50afa39d40f483691f2a0b8473d827d12b5080673182011d063a4c2fa86151d1a0acc7b788c91eeb0964ace48c981ba34fc01b8007007e00f44648e811cee21442f481f7103e488c1104f6f8f3e2124aa94e9384023a0c73182cf044e511c73b803d04b234fc3d3881f2b2a09143c994d284d3199c1344e8fa9de069c7384e639cc639f227dc4fb094a1a649ba4e63ab0a4ba26aec2c322f20aa269fc3fb2ad11fe6ade8e74842f093c0f7803d2ad2085c3fc87a697e745b41224b0387fa1e1254fc345068234fa1ffc39107323a0474283ff1e69213615991ce901711a41f992a88c233a0c73c82b101be1194a8a8e8d090e12347428e8900f60e3c1fd91a1028e089c0d38e71141a2144429918b0f5218447fc47cf834239d23c9ce8d090e3a142468e8907f60e3c03d80df08ca07fc73d82af23421e1e3b6934284b739f406e848b09063a34742824503ee07fc73b8e7b04b6202a3b6c1a72b2d1abe0aa95968ceb547c76146118622053a305c5b70be1149601e82b301ba3ce40368e790f3e0174404822705664fdc79c8e7b143639e21adc6750a4a39f47458e7f0c521abc73c8253056239d406e8147044e376c3b685f50c26182c3088e8308361cdc330835b0f0a0fdc74085e91cee07bc11c91a30f3e414c0aa95bd1ce20c7c5f9435b86b63a2405295188edb3a2c9978e7e8d5f02e430a952e8ceb120474582270d5e149473e82b11d1619d473f86291cea0374240841b0e6e129432f858f0bea184c7448e8306b606843df46758902089c33a82531cf11abe73c867585961854a69462981de12049d2440d87221032292ce8b0902376c07882c1083613ec73f80f12622441434c82ea89f7153c25244bb857a12ea27cc3fd27c513d60d0943e884b1044745802100be089ca1c435b88ea3a0c2088e8e848f03c454f40a59cea091c05293211cf9091e123822706b60b049304247828e00ac00c802d010600847428e8b08de3a0c309841129fd02960aa80a5015a051c113805d00be39e474188d104a611bc03083111d0a01c47a287710f4a0da412387f3281239cc27d857d08490d6e73e8e7506b639e41668ddb0ee2163c27a891b1d0a11bc74186271606091227ad409084a39ca1adc2cd02aa029405680af028e089c4688e7f06223d141b4837706b6502473984250afa13ec19787f30bea2002212c0ad1c0e145c2cd88d286b71dc42328227019e051c6ed8343048e3a142378e8306b6381c27a84f90a4a4cac37a87570ce253e21adcceb065e149c9954247923633ac3c341479bb600c40a38e830f2639cc0898115048e119423b847508de11a47468e891d0a3a1c29484370cea1bd43b6858f1235091e3c98e73048e39c421280f5004600a411386291d121f3c7318e8d109a1234067835b1d0e4d649348e751cfa05540de435b86b61abc73a435b828e3a0c6ae8e7907f600a40118e631d1a18a4744835b1cfa3dbc74985f5065d3dbe7318e8d1aba39e43148e89004600a43578e7506b6094c73e46af8f9e18a474486af028e3a0c1238d651ce1398e3148e890f9e1abc3c98e73028e3a0c1238e710046398c73e92691d0e3dbc6b28e749edf1f3c73195831cf9398e0a38e831aba39e430086291d121f3c35782471ce21094011802904a61efc0cf8e7524be545474347cf9aba39e40a38e83059a3a3430082bf058a39f473d82532ba64724743880510a6471c80587ce9abb0b2401784ba8f9f542c74246af804600a411380d101be033c23f8e868c5300bc3148e7905924b6c3148e790592091c73881a70f2639cc21280f50d5e46d403c85648d5f00bc35785f5048918a66ae87cf1cfa051c74186291d1a180415f82471ce2069c21280f50d5e002c8da4d5d8f9e39f431482bf0ab2089c1888e7f06e64dcc1b346298f9e39f43c98e73044e21343148e7506f203b40b381e0909b1e4c7398031109918a63e78e7d058218a41238e71034e) (ReplayFast.packedGroup 6 0x96412e8e7d1d1603c4076861b1d0e39d46b28e8280e3002c73c800d1ce201c40aa8e7f1cea0c849534071827a01c43cf8809001a39c40d18e73001639e4a4782e11cfa0d1473d959d028f07c4adb413d801639e4a47800d1ce2003c06891ab000600f48db8e77062209a2005c1471cee07bc00780d105be002c3cf91a3046e04f440483db1cfa56dc73d8239001a39c4a478345238a068c739413d828e39dc0f782df00161e7c8d18237001e034409e948f1125002e0a38e7703de00f416f800d1ce2003c06880bb00d201b40aa8e7f1cea4d6407683e71a7e101473e8e811d063a2c2cb930f0bea5414a0e800a828f0b7c0068e71001e02d40a383f902aa39d49ac84110f3e0f9c7408161100a462c42983ff00f201ec73d93791d090ffe007800d1ce2055473a935901a253b474484e91d060fec92a8d3e82c30b7c007800d1ce20fe40aa8e7526b210443cf83e71d02015c244885f01da39f473f837501a208e411b85f5062204f48fd81611d163a0ca5f83ff081653f4746448987ce3a0400780b50166051c0f68005006a34fc1c88e828823003473883f905be003c06891a3291e224c09e81a3230a51c21fcc2df001e03441ed8e7d08220da43d182df001e0344034807100020fe2208c3db1cfa0b7c0068e71001e523c1fc81a3034e067c7398e891cea4d64038879f2346165c74195151d1a3d1418891850ac901c6007800d1ce2067c73a9359034e3a24068807107f647021fcc3db1cfa0034aab8e7087b70b7ca4782e1801a39c400780ed1cea067c068955485bf0034738800f01a2094c12b824f1cfa3a2c73b8e7f01e203b41b98e871cea05540cf948f11261e7c16f8003232d0b7e00780d1017602d405981471bb635a40358e8107f617a402b8e83253a1cdc9878391067a2fa464c426983ee003c12dc0b9048508f601f800f01a2051c11383e700d24d643fc413f827e463c829420183ee50020f9c50b067d00360078147044e00340768e7503e656f41918e7e83e708040f98e7884770a4417442058b06158a100d55d001a07cc73c86750e3e08020f9d5dd03e62124007800d01da39d40788e8701a20fec2348f65141a0f747468e850bea384c73d82b50f6e06848b3420183e62124007800d01e23a1c05c8ddb0cea17d4a7984f71d0656fc91e41f390be003c00680ed1cea03c474380d109e213b47418e8907f611a48e1400dabba39f40f98e790562094c100879f1092468c006820507f208e400983da840b08043cf8849001a39f40f98e790562003c12991a3028e3a1c079846907ae004c11b831124fd0036100879f1cfa07cc73c82b107f63a1c1fc84ed001a3a22100c147044e053c73e81f31cf20c448b382b104a6003c23a8161034239d49ac83fb1a7e420400393231009058600780d10f7e0fe474383fb02c107ce0a382272aba053a0b0d2c7000234fa006c4751092003c06883dd07be0fec00693590f9e224a007c00f04763a0c12d8524801f07cc73d82e104763a0c02f8e63040239e415880dd044e003c8e7807b1d0a120ca07400f83e639ec11d8e8300be089ca0787ff1cc6037417082011cf20ac411d8e8309063a1403d919d0fb2094c2448e89287e206416f8369019a07cc73d8227040a1d641b38311068a08dc739800f0c320582102ce63040239e415880dd05c208ec74184831d0a01ec3e0883504a6122c74690e504fa03340f98e7b1bb61aac33184e509de08120f9c23d1d0e0b8411d8e831cc6080473c82b104a6037403c81f32a3651248e785f5101e47641f38e81072210448dd94fd1d0a09a474644119cc6080473c8253047a3a1c8ec83e71d0208ec2058e8287cf00fc2009568847b08f411d8e8300be11f4113835b00420b34067423d84763a0c23e805f1cc6080473c825301ba089c1f3940f1cf618442fa90ed1d0200fc11e885b23b21ffc034813d230908f6208823b1d0611f430885f507de0e2411e8e851d1a089c02f940f1cf6199c17084228c2308f47428e8d04763a0c23e822700be503c73d8667040239e40f98e630562094c8d991c887cf08ec741847d05c2017c73182011cf20ac412980dd044e0f9ca8d862487cf398c1008e790562037411e8e8500f60b84746936d103208ec7418253044e17d48768e81007e13c48d58e7102aa0f9c73a44118476103c741423d9d1a08ec741847d05c2017c73182011cf2094c06e8227281e08f473d8e8b082246ec2fa95d10b2f13c4292c4e91ce2069c74442e184763a0c02f82272a023a341708e8908d611c47438e85059a46fa170c23b2381096eaee823b847602b4170423b828e089c11d83112b720b8473182011cf2094c158825b1d0e0fe406e8785044e069c0cf8e891cea39fcacc9526827b0c440a38227027a56e211dc25b1d0e398c06e82011cf20ac412983f916060d6c746878507ee3a0411d940a87f3180429242e185c2016c2cb846f07f23a122cbc25b1d0e398c1008e790562094c06e87bf124a14962fd835b1d190fe612d8e87044e46fc1fc83f72a150fe612d8e871cc6080473c82b104a6037479c8e8d06b60b1c2fd8e7b239220148d188530f3e0f6c00391e685c3096c7438e63040239e4158825301ba39c473f82e10bea0fe4746835b00422c0c23a8e89014a165ca94910287f3398c1008e79056203741fc42e19cc6080473c82b101ba))) (q (q (ReplayFast.packedGroup 6 0x1b4ca6846538ca6529273acecd2b96480a739c5b52a22492c3154e71839254f2104c2410411398e2a7928a9bb71a64973451f895251fc28f81192b45361e2da8d909ad3026c65d82aa8acb1bec2b24d658d321d5a6adc7011d8904f6240813c9a7b373434e8dd099333fc40aa8f7e978f152434a842d077611825d4c48109492cee2d8869d0c0d05962ba8164963708341078c9a96071a0c33e8af9858e1b1a527c4df0f7d28fe02a9312943703b40f4497f84f208224b3c5412af9249619882c917e524067e881551ebd23e62f2865a91e71bec9d548c98ab645aa44ed1550629217634890e890af1c2c394460b8d1e182a426c573103f12dc9db449588d212522ebc6fd11761d2444e882b0bad202634682131132208c2ebd3c50bad201637e967a900314fcaa447b98a7e1bf49c8429d853a1d443dc82cd03721dc44028195033201fc246880112360d1497248018e021c0c3a880c50a0e1efc231429d8f7220043b88805032a0d0c197871f05391ee63b888090ab2207c3dc86370d3629245188a4e8f7302d440287710ab2458c3dc877b12021a4c97a8737070d207e1978771059a123402f805d0e3e4542404c805032a05ac0b381991c0e202400b85010265202619788011e8a1dc439182fd10121d4414ed33d0539202616681b9100a06540b58e071e8a06641a2816705fa01fc40485bd1eda1a0c062846300aa316412094170411203e0cf81ce90131dc48a648058a96154470348018ee206e4166848d2206503c03f92ed032a24e42a591e48fff055c51f423d8b6e09a434a860b1b1a07e4027829504791fe630a8f528adf1c6c2b787df8d761dca3e7c3c10be51efe02a94ab07a11ede06c803926be490a3d3c02f00664ecc1e847a3850a0a0480847938a8640823c5c05125a91e1e23894188f0b34fc234952c8edf065402681928edb094c15891aa8d9f042ca1346c58d26458a357c10702e11aae08381a902e11a9e2ad93ec8c771a0c22282a880e301c431d8645178d18ee31d8dc48d0b1a44aa046118422184418746758b8a09a2333c69304e60aa2312c62520b6093c818462584ae0974806461f879623e230cc6cf0d96150c9d54611a90e17622cbc699055515962a181212755158e018801f02591496292812102462c72292cb41023e31da25dc08300ba0b2cab7448981061214a17442596d2047c6574421893e43e220bc5c3196910460d481e287ff01d4157828121c9080602e820087f312c438384e1074a575a1edc2f51a790d6e144928106110c6e34b85f085bf038487242dd8d2609cc3414291806a171413c826988624bea11ec09d017203ac898827a847300d486583b92379089e05a903501de3bec22f41ff8d221a6401341619b0e356c6b1415f8aaa025c1e58460828f1a645d4413d859a50da080c10715f103ce070884c800f11ac06c851b02be1f7c3ee885d0f6210840038088815f038c98540a58a92118a038cb1b1ec63532007c6bf0d8e121c341400d81b63592005c42b0d224d32001c0a50622040473c800d1ce2000c007800b22f239dc18d95d48017029418881011cf2003473880711cea055400180af001e034473e80f305660abc0058e8d1cf63a0c1ad90c526ba17d47428fcf2a1502960068e7100e239d40aa8003001e03440528e7d01e60acc157800b1d1a39ec741835b07fa442c1a2879f234e39ca052c1011cf2000c0068e71001e029473d831b1cee07dc25d40a5820239e4052800d1ce201c473a8155001e03440ff83451ce6497401b803d1cee0a4410e41019cfe003473880711cea055400780d1027a39dc01e8003056239f41b982b51cf6029408091fb06224974a334101801e000c1588e7d06e60ae474682270202227c92783370ede2cea080c00d1ce201c473a8155001e034409e8e77243e1e7c3e380030156040209ec003056239f41b982b5047639ea052c003014a39e415882b5049e39f473d8e771cfe0dcc11d40a5800602bc09e40718006003c0768e7d055e39ec1598e8d056239e405780712b621e7a038c00f01da39f40058e8300060ac473c95892b39002e00182af1cf60acc74682b11cf2547c86c4003801e002c0b08e8300e2000c134935880e30b7c73e825300e239e2001c00b05be003c07980a51d0a39d40b08e83001a39c405c81471cf2000c3cf87c7234610948dd85f52b36234a052c00d1ce211cc23880a4800739d40a38e79001a39c40aa82df001e03cc73e82390016058474180d100d208f40018e8121da17d420b8800828f08e400780b92a660034738815505be39f400780d120a61e7c40482dd028e39ea16ec7a7103e1e7c42b82df1cfa08e400581611d06003c06890c521b217d4746929f05ba0da413e889f12b61d6433186a680e30b7c73e800b00e24c6216fc00b001e03c416f8e8685c3104c4bd423980160c4411c8e7905be0034738800f1d0e4d640788e7511a239f211cc311015a0034738800f01a208e473b82df1d0e4d640788e751cfa0554a83905285bf0584741826988d6531a11cc00f0172058474181f70d8a09120b0c00d1ce2003c234847708ea3a1c9ac80a59d1a0294744407183ee003c05c824500e239f412f8e8b1fc61854af58e8280e3003c05c822701e24fd47438e8d08d2189c741400b801639e4038813daa3e0034738800f01a202e4124917b1cee) (ReplayFast.packedGroup 6 0x277c4e787070ab608ca02dc05b00c224b402d890b0376141c5138061122e1c2c4d882330ab23d041a88a23282627124d8c06106a2283a48bc06106a2295202dca49219a230c868805b02771c3c02fc559229d016e2838a27121606ec48b90cd119a22449ec88c510da017c02d8f41140214fc09d84a7099a048c4d849178e1e24ac48882330ab2156c7a089169b971c1c11949f380c20dd44b2413b827613fa485c0610a0e289c011801713fa04cc19d8963125624444858dcb125b0d444964025802e00944f9821c9bab1a4c33f4dcba19a231443c819302b6206c81d891693fb0d2c03049f78d2a3a124f3c05d13ce093c12c8f0293e7005c0129351268d279e02e8ef304a63bd23ddc7030a9a4a2a0f9c54727a101863dd806103e627da4f0c46907ad272603d80771e9126a62b394c092470bd48b3491f8b5a1842487c09b0b2d1f56050806a8f771eec3ea89a91221147e29d851e8fab1f543dd89068fab1eec48792a90faa141c09d8a270982017c02e892b29aa247c2ac89c90e0e1c2c384892d1216248c6e5877127a5272629f9149118a23344368879112256444968dd5122e1cfc25488e12c2e0e94343851c923f14fc37d805f00b6259427f95671216129c25b870b05ea54ac86689170416231439f8d89116222f41d285cb0d0e247a3ead2a9121e1eec283892b0faa289a3ddc90f0046005c4d481330a0e1eea4d4c503121d259602f805d00b63a249e4490fa5aa243c01180170266279c4d492a913fa018428089e113e625944e452d5a55227f44f381bb00c227cc96a89c893e7372c030805f00ba0db4a6f883b0c6e231c66d91490e1227ca96ac9a912cb4334467883f2a560dc410582cf12c94b1e26f8b8c921f016c763890e92cb01744b252a98a164152953c6850dde4eda543c1d9150d4a7e379925d1a8709e41a44ca180aa3282269cd4309a642ea1e2c6f10dda1bcc31883c5290137e634a83c90aa637e27fec97304163ff294ec74720391466380851924ad2e263818b5109b23a4a006d0a3212e11d484b8fef214200347be4b7996f22e22837c07f20dd36862368da0a26b44d4445c88b1a82192c5e551359a9a44d45eb50bf88da11e423990bea5030f44934c695209d3a7603a807b1d3947762c191dc9a4f313416b8d26a4c70b5c62551ff88ce124c8ff808aa4c3432c2704c09996a302292ec4bf097a00d292cc699084115fe68f857f1a4912662368498a4ab4c4406691a69bf737ec57b85f0a4a70b742438db2a497013c111523d9bae489e65895ab1af948966828b37038e34ea911c4df026133e65038cf900d1487e34985c504e219fa90ac273251d47ee37e854323f3049476947138e2636ba794c0811e51478603b9262a3bb119c07184f524a5472605b80cb094944c689893c7276d471e38192eea1a7433486994049eab06840d38f54a38b15d49c74c95992a2e4c107821117dd470e8528ee9209147062928a67024a2a6a8dbc46d23f101a601d80db02ae01a28d2c3f7234946d61749076a36701e415791cea34f03c42524d3d9a7a375a8d2d2e1007e4e228d0d00d244e28328c7c273137110ee22f843b08b145ee04d869926f9227644e836ca2e351e44b9510d8df244328b3c70b2ab53b6637b8ed8a2b70f047bf500986e2482c41c86d120114556358934ca2a31c243208726a29b049466551458ca2413a896c83922ad2d161e0860a958b2cc4633811f15692a0e1b68ac523d9282e5058a83168a047c63d511d8d12314a319ccd70c65442e1648e88a1e702fc5f490f2a20b015c2f4929ca1e71c8c8d250e381a651ca86cc47323694316306930ea1570db441c883b1046231c9cc4a9d8246299a534ca6926c6048408f8c7894d32b2453481251539071623c82b3034207148724425884a2b9a7d6c5411f6d159608f85430aca1b748a54fa59dde097c7714f9b8de224927a1c6f1060218ca468cfad1f363e944688f42a0a7414c64f506d8e8e2244202858a8fcb41b43f250818ab255827eccadf0d122b92599cadb156a071c5334b2d9b6a3f645b44a5f94be2cb40e48b32a0b72d6c64d8d6b2ada3712829cd6f2b562d7a748c15b277539fe0ce8e90827b03bc09e4b3b8e1a2cea4a7c85d1cfd1ffe0ce87fe87430e84af140d58e06253a021c0d5008540f606e910aa06306bc983502188da577a186c5c90619131e39d84c68303150c0c0501184a650f2806c46f2a713a362028e8ca01703c45d44ff988d257ca7f8c1ab23ad1d7e2a9875e9fc71514a2d4fc78b7a40f27dfc0d31f8d3e5601c9170940f05d450341df8a9e077a2b7c7770add3e0e2a393928d5706143554f7f8d1e4be27bac0751f7d1a8639d86a0852f07e414b43d587e60f527b7c73f26ad3d9634495cc898f1bf42634a2f8d1a28ba221c68d088530ce2a48c329ec715f4b384f538b72511240dc53b10353c8617f962c9d9b152cab941df8efe077a046c08d21553b1633e868309163c82749c05322b53a4606a94ba9d1f0a04871441780b602040fc810500a600d416281b7270a0d0420b91929d1b00f412e95689d170dec3ab4679858e19e49c24e898dd63a42743d53121253a161e0845884930b241244585a25a45aa28ec5850a3a123c20f8c749d0748943964e818ab23bfa73fcedb004d39f62e486589cf70b2c7674e79827213fa73bc7290e4e)) (q (ReplayFast.packedGroup 6 0x141c8df8da4a3ab090466d51bf8e4a326c89a8adf22ce45ae2818d6a8d771af435d80cea2cf14fcada515f8d3623528a4c73b0e7a370a895c355019d416e5fb83e925292cf66b5905b167a150c5a7505b8e4a416a53bc1471ea2015c53b49f3a26a27ca889c4b9180127ce65e88a713e623144118d4118d60bd418482111749440e6a385af23aa2e924e5c557139543ce51c8c0501a9432e04d855703293cc6092955a9b374efc6544cbf8aae26c24f9c72723da1c2c65f49df93be35024ebc6b30d6a033a49ad325222524c62a0872882ff05fc29148a793e6141449a89f30e06350445385371a9a273c1ab8c0d197a561c63548a79e62275c6a68b3718d624c455d4897912e229c6cd4f31926a1de479889f2a15f12bc60049359a0a27cc6a089350eea3cc428786f9052242bc7528d3a9e631a1c8e34935a15e35044eb8f3103ca489449a89df13ce2544038865706c20ce47f749359a7615046a69135126942d638d8a390de942be4eb8b36822f045c30f803493af0d444eb4f6b8a3646827aecf6b04b23d5a3efc71d0af21f7a4ebc9f30a0a27cc7ae8d411a0a2aec60689df0a02009c69d89d70a7241bc69849d78df2275a837c43128ed41562de960e9ebb34144f98d4d157631ac2808d3b03923d74826c36119793d76a95870b04163d7490550019d763f0e01c80d323f93e0eabc9483041604647b44f7b874a3dbe8488db692cb10c44b24f69a7e656044874f5d859e243a5dfcbbf19513d0e93682a49e6f317c7bd4f318a0227ca5b9c28516e527ce1a889f2802f005c94f4b89802e2e22794c01724c13c0e00b8f289dff005c8374efb802e4972604c0171811146600b85189d27005c7494ecd802e43ca762c0171d8918ce00b86329d3f005c7a1413d802e04f2244c01709111e9e00b87a68d9f005c3674a39802e28e2600c01718013a1600b91be9bcf005c77d4247802e091a11cc0170471376600b94949b97005ca2a4c23802e308a6a8c0172735268600b89a09a97005ca4c4d49802e495a69cc0171a9534be00b912a9a07005c6a84359802e0d62613c017184d316600b8c589907005c6414a15802e2852062c01701892fa600b8be899ab005ca1c4c05802e5042576c01715d92cd600b93b295af005ca594ab9802e50c2532c017281d297e00b942494ab005c7ae4a49802e4daa0eac01703a9289e00b925e9403005c88140cf802e033a01ac017006927f600b90ca93e734b468289f30eea1bfc50089fd1a822cdc69d8c6b024a2aec14887b913ce44b4496886d12e634c2511c1c106e128064f987750dfe253c4fec50913e735344fe8557099e28044f9853b0a7e34ba4f9cd4d1a8228040ff84cf1a7634c42548c6b1ede27cc4ef4a0f903a36ca500c01706ca0d8c3bb856d249235044ee9369018a536c24386b7028e0c324fecb372b5631aa4f9c09b272a0d848668cbc93cf1a246a349df8d1a30324eecd6510ba0c324ebc2912b19273e34c911a9397005c04d93f31ea22b5474f8196938b1a648b149c3842216b417a959f259526c604d8ad5032e107c60249658d2245524b1c69901360aa249ac2911f6d245685a90af0a363f0a483c3cf29c61382339c673068a3d8236ac48d24e919ce348843104d21a042de832e85231cec6a782910e7a351a148c9350ae6258c49a87750ce60a446968c6b0e861b5c36a8b37024a51f2339cf371d9a19cc79842918a0a24d42588547120e1384148805106a2140426781e506c20ce46f98de71c2205ec52f429185221cf455c8935120e151c1a88ca90a02259408f8b3502d62b5c77f4291926a12c448a8547120e138414883930ae63e0a148c0171ec205bc1484981903a1bd24b2c3510e7a1b5c6818ab91a7254d465449078a0a241a40ec0171039241e08c89350a8e12c4381871d0ae638040b689651302241c2de942893031d0c39e8741195257f46a449658ae61c74a6083612325258e1a88361066e31ac49a85730e3a12dc267836506c21cf436b86cb12c604648c98131291613fc7008f831a9246ec1a2890692c7005c1b094650ae61c7425b84cf1bb21cf46f989630a8e3804aac834318be1bd4a60861f1471258e53285150eee151448b892a92a31ac447a493f8ad64ffa49ac73f1a6124b62a4929a92571c749c78c5f2981245e35894ce92231a4c3ab490ba2be162a1cfc26f0aae026c4858395073e4cfa485c017006a0d1466a49078b7a1ac433f874d299d23ee34a90f890ff0c84161413f81ba04fa119c0ed2099030e120887e802f4aa400b40b5a8f2518a02ec38b075d0096105952a80471564aa740179302415400b89fd0675005e2838025018602d4011801700ba140c099900112c5017601285370a06241c488892b2ada155c47d40258a06009202dc2531ed1009602d8233004a0172030c7cd1b4501760118017025e02d428380c303c6289c02e833b29aa3c14792825708363c9a012c023002e04bc030896529aa0ddc1b9802513cd08ce02d85070046005c09794d5016a030c0f18559144e017411989511256270c0e1916b1dbe2234127954a84675354485853f0465242e0118017025e24fc48881c30b0a18dca904233a73e08cc9d08934846755b48b5890680b7141c485805b04660d844eb423380c206ec51382330ab20d2c4e589dd1b96277a119c1bb144e3d044f989cb13ba) (ReplayFast.packedGroup 6 0x3bc81853178b724c5a74ec0771d391d7e259875e8a3b14e428e53678a7e5232113c091044d352e0598d4a8d431a24350436f8a820dba1ffc0d707fd1db606e876c8d4f14e435351b78a7e1ca27eec2b3236d376603e8dd88f0b0fec3c243db8e160f6a3d3c01d0f4d02be0d080ae840b06841024007834a001a79cc2b91e712fe637e959e965f1a3c5fc466d92c619b456a4a61965e29840e48b4e96333f7458c4f7b8e5a231441188990e7a16bc7bd8d94a6c71a542f6535b803e026402a937ca6270fac55652838de60d0c7ad4059812e0162261c6f70b5e575c26186de9b53338c29f8cca998335bc29f8da8964b33042a1853b16493306660853d1645337e662853f19bd357eb338d5e94bf0d941b18a5e9ed3222c7db4f4d82d640ec998802f0212588265fc3a5197d330e4b993d92506206a62acd1f1ad63da464d4aa5954a3154ada8cc28c331bdc30c8f4ca5f32e549ad93b0a4a31d34152488b8bde140c445515b9b56494429f915a9b574be47ec8ae51b562a6a97cc6f7219a3d8c4628ca91f2651a296dcaab2a562a6a8adcf63192132960b48ca491171c9444593031b924d9c7b193f09117030c44585ef0c6e456c9bc9363004d456e989915b25f23d8c96d536794fa191c56f53259faa35da981cd6b0c8e2ec297ccae30c8229f28fcc4b7272536b606190cd18b52cf65b0863916b5222e97c85ef1116141c9c8488b911632a439e8b3d01862fac62d868b2845222e59e888b264a17bc061863726d636b48fc93030c72082c3e78ceca64b17bc06186370e82588c3e7820b23f1222e2f78b3d23e6588c44551f9a3f235dcab68b62a3f347e45868b4116521a2c99251f98dee4d9c3a4882b2af21bdc8fc8ccaa6cf435434581251bea2fea8f4d3b1172a0b2c8f4515b81864d9c5cc4b3da6f22cf26e4c0c319da191c5cc4b3d8bde030c31b8b3d26c6140c8ad4b3d8bde140c59e4dad9b9236ac6794bd19b5a23da2c5c1c30b152cf659e864727222f429c9c3e90e3e528462f84fea5f3140c2f7515ba5f2456a9c8d391168215046b053918a7e150c5a953798a0e17ba9b9c2f5268d222e061936b2c2e1c2c445936f98b656ac594536b8e7a33dc6bb932519514d9e3208cf2a6c70fa466b85b526ce2e529afd12726bb06cc927535982ce00d229ac16d0a694d5e0b681b90a614d3e0b68532878b1b9c1e2534d881613fa669ccd31989370e3458dc2972b1c7ca54488b81862e5466245ef911617ba680c3c91a014d1e2a181252b4913162628df49b5b35cc6d6956d16c127ce39289f2a6871a648e34e819d022eea99fd4dd13254cf62da8df8a15f1c0c857532f880a0ff4849475d8e0e1d72445c88b0b6a4cbc31b9653267a030c2da92452643082c990533d8c6e491410580c30c9654ac5cc53398e021a54731532faca6222c99c80c3197a3034997820d2a554ce6b29864b11164cbe31b9339265e54aa99cc0c317314cbe1059268a64b1c2c981961b0e7a04945b153239a8e1a2c6065321aa5632f298ec11920754c66410882d22513da617a870b219a56aca95948b119e2d6c1058119107e3da216fd0cd119e20fc869847921060dac0d082de9ec71c2c17a8123291536dea418c3902a2420a262c4c51b6d0c5e0a8831699a714ec6694c219ec6576c29d8c20a62f0eeca4d52f5a8a64bd2989cbb10c8235ca985c04f00a6066296dd651171d4b2e5d895b514f937e61e4949a81870d840614d018aaa18dc34a8df90be604a4680526d8d2e4dd2928cadb0a7e2b1a8dfcae50d162a327e2c73b0e7a374a66dd5750ab23f12061ccdb0bde141c0614cdb8e4a4b2c8df85b50c6e526c92891bf0b6a1c0466d83952a89336e010805717d218dc6118cdb0482302266dccdb1d11042e0858b8ca4a346fc31b9268a44b00cc96d515ba4da2f42319c6970c65030e06185ef0a06030c2f791bf0c6e456c061922501864942983c5e318114be63208b61194656ac6b9525197b2494446a52db8062007c8b7869725b54bd612282bd0549373e3848dcea5970d2c19f4bd197a22ec2936ce730c8236b66b9853f1b5948963208ae3194635cc8b38dac9ce72f0c29f8bb097a32e3cab68afc8bdf17bc5d286411a8917be325863f17a1030e8df80c30bde1c84010863707d25444120841d15ae4bb473992348bdf18dc8df85b50bde491434b85eb05fa4b2a2f7d1bf0b6a1c8438080210bde31748b792ef095e489402b8c22a44b1c0401086370bd61d5491245efa37e16d401086370bde4bbc1de80d505fe49b2977c7250a2949b62da83cf24d9030e8df8725018647cc31b85b50d2e17ac1e48514818746fc8f986370d2a413c2da949b00ae10e410e8bf9018634a66948ba89a0318dc6808701004217ac37786e924494bb638085b717814b6e010863715ae35442f552d597d23db2063c6f1018e17b2965c5b50e421c04010863717822f8410095108a6b3bec29a42218066007c11052a9895e13fa0b2c4b702c92e1e5bb8b86a53f07640c952958e0612c437a526d8e0627f46115261859e495a92fc04d055549761ae835f019d1e763ce8c40a4af0a9492582a68f1711643c5845e9b071c1c29c855b1b05336e37784f719b5489674984e08c33048430c51bf8e4a46fc2839134a37f1c948df8647226a2f0c2818bb127e2459c53e51fda85a40ea8dfc725226a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x323e6a892d49143228439345a19bee240c1e485530d2a323c9be804f1e52168404e80bb01d610dc8994b1783aa1dba58ace71162e14ec58a4e718a8614f46374b219642150c63d4af595ea14ec5794e55a7fa28e46114da9999e150c5954d818a862c9a6afc08100fa51aa36cc6d909a134de6fb83c90b42086c7944cbf98ee25cc6424c8792e6238408c8cbe988b020403e82a8986704641058a6e963316bcaeb8b1920fd2ed632892f8973f0bd47984ac59abe599c29d8d808cd34f543349377056e450a559cc1f26f62ed2557c7250cbd2a963458bea952f34dc7488fe095172c7429e8c8494f715ac9ed48b3879207ca42bc73d1edd130e34a94c881cb039467b80e509862acc53d888b0e161c9c461882d118a208c42b8ca88987130c072888b0e161c9c46288231caa32a2261c4c311161c2c39388c5104603946548c6d11662a2c9bd8bae9167130c4594a23acbe3112261c0e51952222c3858727118a208c26188cf107e3e0a30cc695077630ca261c0e51a450636108957881cb0394555818d01ca222c65b8b9918b62fec39688cf107e480c106815727bd063644584c3031a039462d872d119e20fc5948b991446047c12c93de831b063434b870101ca222c30c8a9712be316c2ed91c0952f2a5c3a38aa518b6459c6654a978e5a231439e86f71b5222c230cc2f9031b222c0728b9918b6063467644c381ca32da0c6c5af0d1208440c640e581ca1864261888b0e161c9c462882314ce2a5c563858115352a5e54d93a525b52a4e2da80d4936328a49bf894c81cb1864261888b0e161c9c46288231362039454b85010a4a520c5494a979116130c30c850701cb1c9419e870b0e4e23144118ac5136229840728515272a2a4e0338c6a81cb07947f7870b0e4e23144118ac50b92233c41f83f10832106c2098fe51fd63f9c1b8803f0716039423493a694c3070456c49b195fa52145c7472b8bd23d4230cc61911161c2c39388c5104629f43958a8d26f62a6a395c70b0e4e233c41f88c510461caa42bc70b2af257641268ca68e572ad47c18a9a8c332a4c53085510c32222c3858727118a208c39589b111161c2c39388cf107e2314411873d236e215c5c78c7717d614ec9018f4d190926c66368bb126f6306a395ca9314c2186426187010aa21a5c945888b0e161c9c461882d118a21e44368823152e31dc39585db19091cae29d84a90e56238408c83a513612a5e63693929527319c53086190e1634242ed937894c318645308a931116009c3858727119a224463b8c91039239c46438559091e3d046428d89074a3d42549ca6118cd29be9f98233921e08cc4b14a618c32130c445870b0e4e233c41f88c5104629847c1802694c31c94380888b0e161c9c46288231a122abc9bc8697099e1e04a9146198a021864261888b0e161c9c467883f118a208c5378a611922072490182f917d52986445870b0e4e1c9419e88cf107e231441195792906082c08c80270aaa1a5c79b8ec7037629841b84a6fa72a2e3a530c2cf14b72e8c16182a48c33319c261888b0b9f1c2c39393ab1189130e26185cf11162b7c3858727118a208c5ad94851935130e2e7888b0e161c9c462882311321cf4344907f098618649cd8a5b22b22a4a30cc4c31116173c3858727118a208c44c907f27361a2439e8c770c322c7245ac41b0cc1173e26185cf205635aa2e7c88b0e161c9c462889920fe1a242e7820f24ce1c9c46288a9116a2faa261c5010985173e2e7888b27620c322e7cd1f11161c2c39388c5113236541d2907f041616bc34488a9104619b45cf44c38e4a222c19e84c314de07943858727118a208c2e78131158a2a5c53094d91dc92a5e098868924ce2a5c6d5c5251dc9173e392888b067a130c0f285cf1ef629846d54f7b8e4a0cf453781e50d12499c54b8dab9fde3156281866094df07944ed8fef0cc2196420d8419082617d47f58fe51fce0f9c92d880a8b9f1c2c39388c510462b12261c4c318aa27cc0338725111614542aa8f7a8987222c3858727118a22a47ec84c315be1d8493388b514fd130e3858727118a208c44c873d14f229bc6ca84c30b9e29d262acdab0a06009c8ad8c5518ee3f549334dab8a0636aa9d8c70b0e4e233c41f88c51152208c7c188b5171536ae7398dab17613dee5e58f7b171d4eae4119394a74b520c10581191bed4e7e09581291aa131667a88c59028d4e6e10884c314ea52145794bdf8e7a3eda5cfcbdf173e300c9bd8c6497bf41fc5b8cb7112e2083c5ef539984c6258a8e0caab1326332ca098cd89cab2b94a428b629c9f393c72a838b0f092a2e5458c6d183114968e08525158d4e56a41811927952b166338ac529054e4e63b8d7d1b6e2b1a8dbc68b21aa46fc6368bea955f1cf4385888b155e46dc631c68b180d2abe5578c62a6f32ad4a098d10955f31b4557502b91161c2c39388c51046326c6368ade89871a2486688c30e7a1c2c17a84c32a9122d634488b49e9b06ec7a648b5916a16bcaeb8b1984160e943364a97952e2c627b7c68b2841173e42b85370b9d08d62d8869f04693456137950295b32cc40e48b528b9f54ac1d285cf1edd29865308ad92056345217cc55505f127762ab89dc8933039424c4e8f81a63a3a3d3c02b0f4d08162358204966b4c5c59a4b958ca22e52085c4d902154dae2a593cca063) (q (ReplayFast.packedGroup 6 0x154c88d8cb119fe57c41088bd897df2c441a8805f1afa56ac5b54b9f8d32153c7a593750dc62d4a588c35116212c862de86b1264e0fa416193c29623017c658443b88764b345fd95c32be11d869668c4c887710ec2a9870300be32a4348911b196110ee02f876116220d4421d4b11a59a1d8602f835117de1a3459096091e5910ee5ff8c1f173e2c421fcc68d17d5017e8f688c519ee1d8434c86891046017c8ed87030aa64dd4a1e911d0a8210ec648960307f150f6a1e8ce2a3b747b467b88c50d121cec37c91db272222c28edc7610a9e1a64a5f937480bf33dc344805f23b62c72a1ec54118a533de02f8ca923da23144118cf7031a2f4a3b0c76123da50f4462476180be1c1c4768ca90ec22e3aa2dc69b11e917fe8f885ff296d2ce62188b3905b92d4e139925327f2285259cc6ef0ce510ee21d85390a7a2d4a21dcd850a822d2a02fcb3900be10ec8f688c321a2231441194c7031a516aa63cc851a6a3242a60cd55287b208ca1e4b3980be10ec2c3ccd91652338c2ad8585155505d659c8b1d190a31dc64889730ab6206c0ba858680bf12dc8f688c321a21c1c02f93b6887710ec2a7869126ea2e4ca5fc72529770cec09885251be15266ad08c8488771cec8f688c50df252ec458843b0b7a1dfc2a7869126ea471c3729499176f1a149db869b176d10ee39d91ed118a1be4a5d88b10efe153c348875926ea471c371843b2933526458a54bb8d1a47b446294a117d551b613988f50d6a0d9a4bfc30312fd19a620f86689cef45843f745d3824a0c3c2e98fcc984716f4611457f8e4a15fa366c6f71cee1b34365946ca967084c79654a9a9b23c9aa50c823101250f276cced90d961b5caad5499a59a2c124bfc5c512fd08d6388823485f3291417c42098b820822955c70325554f362e193cc822f1d7c08b52ad8dfa4ab28f4c65123d105fe29e817e87f3151c1fc522d81c648b2113c557044d352e2a98d4a8a6b02f429a439f81020e7a4e1c6fd138519ce339881e9d3f0bfc74f4dd981d23762a45c65929155256381964ea91f4b345bd4be39e5a1ca4107873f17c552361068c3ca4931ac492454878d26199c699807d012a285492986f1103a059c9de51db8e0e2bf48ed8b62999f1c2c6674b938e062e4a73cc5591cf12e4e349854c8f2b1e546e349a3934630f22eed4870bb92dfe5bf8bcf259a2e4aa45c24914d5520617e8c1ca8ff083480b539f8296249211fc23f25e947fe06c91fe8bff1a6c2ff4f9b8dde4e7c8de4dcf8dde3e6a647c72723da373a1dec3cf077a323a104c2ff041151f688980350de60fac27f54799e02096478d49a9829615144d454778ef24b9aa39c279184d36fe2aa831b273e36fa3efc7df06b151c660d88e1185151aeb2c8c769fa70494a628fd30e4d2e7e3858b9ea8d3306c2c08b0ca8cf301454954658a023242870c71f21c1516e53e8b99290a2bf231dc2730c754f769ee90e2a8ab14043c054498e3e3522a22c20d2be110ee2188685160619dc240843a98df1cfc637543f8c163a6c39284190cbd50f65f58b0d17f65214546423fa8a608fc7a15439ac2a33da995c6371d36222a269d0032656134c20e88a6a86f30d429f8c1aa4c7498c5eb543199aa118a997d32f17a5080e1018d51017e0912a17c0b3017e0bbc4825427ac463edaa12d44d0d6d508e8dd94fd0d01498e9318d249ec310ac0674897912e41fa35cc3bb098500561c7801520191ade35c86b7019d276e4ed8fee8ecf10c42a48f610a621bbc3b3868491671bbc33e45a19166168257acaf50a7a150c5d3541d8c6e3dfc445517b8aae45eaa0cc0c5220150466e886891b89503e5b485411b69502ea758460a813425c1fb908ca8030f342f853ff859e55429fbd3bd0312199a69fc03d1a7d4fd62468b029d233a442a1853b16952c1658285430a7a3042583c68d17f52c16582853b160d4fb6b348d850a7635829f1c5bd225d4f6ea72843116050d9e51a8366a7a7317c0c952b3a3764acc33e53d1813200d29d9d3b318954aae2a9929a8ce31714338528daa1e1182338c81d0ce202049465111819a539a6bbcd7d255635da33bc0b901761b1a338c6bf103a19dc33880bf22210f861cc83e1160544462e1928d22221b1a9e6c42f25f54f1e2428680a78b1d3c1c28194a7773fbc0aa8f7ca7634ec454653b38d1a37129d8c68d15bd4eae20984fe89ef13dc19853a78d22003a9d2c42f25b10f161f583c4a7371c7c51c863481f33f5435f8624800f03e4003460d8c1a2f829cacbe10c61298e1188a62a227263c8898034a72716f406a537988b246ec269532f8d122f2a97cc03107a14b6e23e84a4a1331a4484c523785861fe44dc518d938a19827eacfd51a8d42662a984608a9b15349ba4eb9a31a48dc0698eb88bef17dc2fc85fb213117de82085f720954b5682083fb2089003e007867ea51b19fc340808310394a2e02a83d0a38316549464f839f063faa8dbd0051d560a0c8195167817203240f1462f9a5218ba8a1c47d234d1f1601d80390005134e3e284d29e633cc4202840121193e7e99791429d0f3a1ca988f9ea2b71a548e35143a1420fec84b502b8c9e52927f0cdb903862db27ead2c31a9d3e0e2008fe49ef70b043614f6fa132412c2fd90a49e9b311c1984f37a2324e2a798d0a10806422a748cd590a7a2d02738c54b1ab5) (ReplayFast.packedGroup 6 0x2340998ad51ea211ec281938a801b017c2ab808d0e0604cc4e7872d118a226404d894327e622f40ca81190252317c1f183a5077e0ee426c8d95006a376c294881d04e2487ca5a896325f6121c805859f07022e240fd891b2006445c00645299952552c105826f12c50f8e02f808d02664fcc09488bd12861cb44628ad51ea20f8c217803504e2487ca5a850320150f8e7a88ad508f6107c9f981190136155c0ca89431152058c68194b5121e098c10593772a9632a2099c05f0266077404687030aae07fc11241b588fa4e2a099c1330efe023402f870313b904ce02f808d117a250c0da85570e4a172428184af0a521a444f983e3077230149c98133069a15b40078345147e064a2b6c6e9103a15b465c43e38d22140c2ab87fb025220741a783e327263014217931287c70f8c33b8ba891d71a449ed43e38cae4de21f0c3e307c122f60958aa88adb1c0c094812b103a4e9c13c8341070b27f44c041b580be0234381877913b902361a8808c82674a8c9e9408d80be155c099949703a6023434c809b036a1c942e488bd06761454475838505c6357468191370ada33540a3848322e63b6c4a4c6591cb123ae2ab94970b9252d44878ec106de07e4a0b803507864f3c8bd48bd8aae525c0e98515117a0b8c6818cd50856051a45ec6990136155ca5a890f04e209b411183c328611b561b78e928267017c046809b0aae06540da872502d6155c04d869927e6065408381330d0b52ac5c6937c8adb4884123923b028d08be20c841b1ea104ce9f9809b0aae0654083869904fa0da40b98cbb171a04cc62f833b0a2a258c6998ad51ea200dc1368e850336106c7f793bb045e3aea046c08d036a14a6013805e811b06d402f85570b921a4404694970a521b8c11245298e4a0cec0ec81d30d22155c2b686591cb20892046c5c9043e1a440da805f0aae1c9404686ef0dc616f42bf92c90cb2522c8118b7f16f2553c2ad8b86811b1a4404692e329210d3e478940d04f200d2046c725036a1a4402f85570b920cec28a834f0a5219642b68091227202343d98167026515b64eb856c8a53087c8118b791fde147c29490a30b0642841a68cd48aff10c4475456d8d22503433e8ed71ec114a6348857b23ca4b4228fc55708621a1491c816b26ae1b52213cc7d18ed06d60da805f0ada077e49c8b4703be12741ac41b580be24e40ee85570e4a172428f809b0d3206545cf857f036a14a4213945705c60312294c1dd0aae026c0ca81b50d3224e46e58529296a0b14a0c457f8efe2d1c24f86610c723b6a28fc05f061a15fc39688c5101221e4436805f03ba1dfc2ab87250b921a4487588bd0ab2147a45ec77f0aae4a6c5a3849f0ce7198431cc33b1cb1161e583818d16f515fe02f830d1f661c9c462887910da017c0ee877f0aae1a442bf90eb0ab2161a28fc6732a9e307c28f8c2c8b0f553c3398c7b0a3e32222bfc05f0efe1a4487585c9168e4edc24f949913e50dbe0199176802f05ac2a593b50ede005a0e2cb1d0a8631da02fc1c50b92017c07287250afe0dbc4a88dba86df161c1b7805f01ca07142bf88bd0c6e1a4431c8825a64e0b0c7e346398c72172459e8c4314be364a2bfc1c50b92017c323863901ca15fc1b7858712922cac105879504fa0bd48038c3115465984412819f0d360acc23c80e111ea28ec8724a5f8e7e14f4abf49498b92561c4d14587838a1c942e493f08aff07142e4805f0afd0dbe0e285c91b91071602f80e5038a0dbc2c395f104161d843858727294223123ddc20b0ec10dbe2c3870b00be1c9c46788c5038a039437c8b1d109a0dbc545945919090dbe41f86910b921a346338beb04e61eec1b78c908f77321434887bb18ee45fc54d458798b6161c0e247618d2209cc333809901264f3403e8c05146a297c35b842b0d01161e02f92cd1652039465b8bfb12a233ccaa688c5119e208c41f8949023e2aaa0e2c05f01ca161c58081c52be2082c5958760838b017c072858716021c2c02f872711864b34467883f21a2231441180e52be206341058b2b1622301c4cf88b706d650140e2836c965709cc3f78667279a01f404c8c0522223762588d2cd16192c06658870b0e4e233c41f88c321a217245808c6706d65014167869b0fde485490f924a96031c2c39388c321a2231439d8beb116e50146aa85590d364a9c545458799fe017c62d92cd165232dc07291ed118a233c411883f17f625240928ccb167214042c34949861e082c73b436f838e0dbc1b8830324c10d9e139836688771cb446294bd1f6e1cfc608405f80be19142e489f30a061c9402f888b087600844a48b010b7a2d4a580c63917a12526348854f0efe2e4ca5d87568877017c21d85c90c6e222c322905b114d22f6426888a8877017c32285c9087622f428189f2917b017c32388bd244e2c0245ed39127523c5c462868d10462faca348bfa8877017c44586910a9e10ec38193748877017c445864708762c049df8cb1189a33fc6cf8d7d0d1a0bd439f89488877017c44593bf1d221ceca6093d680bf017c21d873d0d122fbc381855317fe33dc34c911b117a1c2c59548bd97fe33dc34c8bef0aa61c0c88d805f08762c442d786890e7a575c1d28727118a208c2a986f9212222f417a8b2b99ce3eb45954cf780be2c441a8876097ff14045f7443b80be10ec5f787030d32))) (q (ReplayFast.packedGroup 6 0x23146a08c6b11da30344fd8ff30b7a026c81c820b2a960464929921514aa4fca7f9c8a71a9e1c1c6a08c6b13ce440a335cd41114e353c63588ed181a22a42fa85ad20a2279c7ea8d471fe619ac1059398a0a335042d688a71a9e31ac4768c0d0186226481c820b2a96176408c83a506ba272a81cc09b0ccd174e436882322b2150c2e9502786161b74ae7500b86c22862476c0c311d93fce44590509b7f36fc68f4f2198520b5c5dd4f039e062e9273ec2732a75345e10d82190069282e39d8a0b1be51f163e2806a9807300c12f825320ad300e84282572071044e37a91090226379a4b8c07b08de473a1f9c3f312e10b6e070828524e2070416d49718f5e21148e6838b10160ec42fa8e7c901320244b88c65041a300a56cc5050261298656c81c314c2345a68ac64f2489305660a95a718e1339679082411a292efe6158bbe91e34bac4784a638806298a0efc56b03bd3336666853f19c915fe34486f9221a51ec45d83a5041622b4336456d8a961a44218857f24724d5c37286ef0b1a15b2765c3c10c1616dc8f9869516064b6479d80bb0936023422d804f1d953fbe34a90b894331c0459c85b7231e09cc6cc93cd180a0b349de8a3506ce433c50c4fc7841e2e6a72dc7011cb53b4e37e8ed292cf150437e87490fd6259c840963885173cb414589849f6743bc4054fad918a230c43c90d10bfd035e06b91b28a3f147c11e4f6182623b927a5cb51282d3cb623390d69e2f0fcc24a4a718f8e212423a8a7105d92a0678b8a8105ae2a3278bc2d715693c0e9018c0c94c70ff47f94a5d819a491a0d4ca6314b906660cc81a9032d3b3600d92f89d8b53ec9c54e5b8d2a436a72ac65700e23fba02cc12b00b1393e24086c69bb30f242f948d78d1e32da31ac8d70c69372e8208475208d372632787389b7f2f2c16b8c3c9a3309bc1044aad878e0edc68c8ad689ff12e455684ff1b7312142bd4d7f94920aaa6b1cbe91811354e38086ef0b72348a699ccd7006a086c59a4d238e462fa49cf80349a33052c5a18ecd0489343e34b821b079e5322685c549138933de67b93d8835306a450d4cf7a2a625ca5a1c7231685339e37f8ce699e70f246df4ce78eea3b6a65dc301242d32e634789ee996f16dc0074c93874a3dfa644c3a50a3931ee2588c7a98fb0f242614c7b8e0657a48134c7980ae00d2637c5b72c1d318e141905e9867120c7624c3198c6348a616c5eb0bda015c6044c2187760f345f44c118cba29aa5ffd13f03052fbe6da8be38a7e35ea5e8cbc50a7e2eca5d4cf51028e0e9420f8caa973f084c4024b0f85ae2faa53fca7f235e2dea53fc20f04262e3a536c68d16f5297e52f8a6c8657139c1954a6d94da084453f4a8f961e047c5474b438602343a564cac91ac6070c5a14b898ac61d7a5c3c74d070d2dfe094898096ef15540958ca123792dc62158c74967b36e429f8d7e87c31a441f0842f07452c462178ad4960f4e746134b01992614fc63c4aa99a1614fc68c4a978a922a5a02cc3cb00b12a2e34893b7086204ca52fc2132b8d250e34694b291e30bf472a48098b922dc23b3c9d728191b36040807d054d0f0e04c83c324b1006600c802d07a23482365c8f10069167e2a78d1d1fc6033a2c3c3d11a2514a62ab8097216d0fe62ab80972151012e02f800d01ca14a4177942f0136012c34885c90b0e168c0a3842b07f1161e04d855719761c0c28684910b3d14a60258501001a012c07285c90b0e27cc9df85288cef09c44b1459f8aae118c52793488b0f141c025456d8d22440433e92fb01223c0a2a6c167069114a6322872d118a21b429494990756202460d45298e5a23144369471259a51aa099d3f50cf9012e006805f0e4a1724025813327e2161c6e441338266012a250c42f0069012e00680e50d22017c39285c90672012cb2682ef1d820dbc25086610a2a396497384af0f024e7438e9109006912861778ec10136155c2818cbb282e065c0b18a1b24290bbe04d86910aae08cc4b1890f27e6065413682712622041c177949329d2118a1fcca552429012e00680e500be012c837800d0e4a1cb446288230a9a172410f8339094219841fc44a18a06012a1fcce5b20463edc5bc85390ad9012e294804b07f21cb446284a10df2499c45886cb17c510ee26c851e87f31d1c1fc404b8a52003439283390b92128421d89f300960fe62e4868d07f24ec4ada8c1a80971cb446286f91162354c3668e5b0096104c20d8e4e8b0f54ac6198df48adb2ddc6424529801a039402f84d90a511536346858707f114a6006805f01ca147e2bf86ef0a3d10ee39688c510da128421d868d1852564c60d443b8e5a2314a5e843b1f6e4b3463744d98d22155c26c95710afd13660b5876689433084966842687c712dc89843bf894245a2006c3bf001a19142e4850713e50efe00686470c8a1c942e489f327e229f428186470b92372486688c510da208c9818e7302464b3c2e894628267191c39285c927e23724ac38b7a811b1a44215848118e90036046870302661a642a6805f0aae023438181330d32026c39688c5113200340e981d907c60e941df83b90796518426c929b263e52d4487826d0416033c2ec94b9085616ac240867c89b322646ca805f0aae023438181330d32026c26c8197263e52d448781f926b1136608c81290a5200d21f1c05f001a) (q (ReplayFast.packedGroup 6 0x13ec38081690f02253a0b4c4fb29f626f4395931702d126f60a380ef157505a62ab94cb137a13eca7d8169086d1cae27d865527161cac11949bd89f624e668b823282d313ec04d85570e0205a425f8a47032e40c40d781090e2e3d4450d86f50bc6243a27dca83137a17a456a8f5108f613ec0ee822f271513ee2ab869722c626f449c821b04322a0c2f485e10e0208bc56a90cb1ea211ec32f84fb296a0d1c88944fb85ca13ea4dec939137a155c4878cf3166e2d4a5d2c3bb16fb09bc01a4b53a7e6432c083809b0aae1a5c342c16b0d092cde34b8701263d2a0e5418939810602cc060893915752a0e98b8d3315064fcc08390ca9507155c34b8a829577051c56a83c109492a0e380822487a729141e949fd8952049495649fb838e20fc3f5837127fe4d4a4fcce07250e1a024f9c26f04f20c321fcc69919aa0fe462c49e799aa051a4efc1c319ed259e2a0811f290a070c5ff46d990e61b62498c7011971242e39d90c691df036c96248ed8e021bd2438c123253a21c23c3d4d9009629a2356d2e313ad135610891fa87b30e343c3930d0111018e26a83d0800b11dc30086ad00c6004c002938907b123a603c92f090d733f40068cec90ab4b841ee908f0c0240fa0ecc1d9019d1ae635c8b7c904f4c2c10e4805825627f23aece87002d1ae635c8c9d2c562fb235ccbcd193a30fa332cdc318810f1639286b8862b00b41e2911285231c043324017802e0c5463586371a9a030c4f9888b26423a6a00bc75d002e353c4538291166e0c546a6880526720d8465e80e50b6e182c21d8d91074a34c46c48d2c900b005c6a7831518d6353410595f120991d7600b8d4f114e1c041488b370ccb1de4520401785222cdc18a8d4d0cca005c6828c6b062a35348f6875d04161c041488b370e0e155c34a93751a76201401382f9013634b49b3950d095204649e78d30900b34ec34a88c510460a4459b83151a9a16dc21d8d31280e3eb23aec3151a9a1a541488b370aae1c0400b8d0523da230c86888cb11462314454886d0e0e1d649ba8d3b0eba16ac2da85b71a8a3f546a380270c0a47c44b191a104c619ba3aec70105222cdc2ab869526ea34ec6358d910be234b41d2965b02462aea38ac3cd0c1659aa335ca4504d609bcb3580c518b1005e3358291166e1c542be83151a9a47b4467883f118a208c38389f913f622e4aa78a8306d60acc23c85590376068407092c50eba351c63580171a62504c2808d2c8ebb0c546a6836b059e0da41488b3713f6198c96180e5174a597c6068c6b05fa3074487820b0432086c18789fd11d91c563358701062a0da43ac87810522253c59b466b862a35341488b370ccb19ac4f94291852231aa304c5431fa50a461488d4102e60c546a68665111618241e485a102324f7c10584c28ccb18241488d410b6e0c546a68d911bf2082c31b95f118de32f2304c3151a9a56ac69643d38b6e36643808b3904e636cc16e93a5180a4f849de8b53146a51b48678c2285230c546a685c9114e353c0b9805f018647b414888c50ba634b41e985011a750f4e14883150b92229c0b98d4d00be353c06191ed11864344383893113ce0c546a6875d22ca1a6c2ac855b254e34c218ac505157619946a785091a760c541488d2d07a62cdc0e1812119ee34c42a486091a1631ac4ef89668c130f4c59b8d2d1576142469d83151a820a446828c6b22ae174c41c43d39a5a142469d8abb07a634140e4853f0cca353c18a8d410df20a44937890b13ce277c2478ba9028e10c469843d3862a35043be86ff13b90c5618a8aba86331c546e4431598d619946a785091a760c541a58d050392455c41b90d10c1216d42db8d451faa50ea18ac505197a0bd43328d4f0a1234ec18c8d2d02461c5c18f8d050efa37246a28ba50462092418a8f050ab2156c0988f411a610c56387831511d222da18fc2f52a690c6618f85b506322aec1998d0518d6142469d81c90c110c7e6358319063e0f4c69d877b1cb50f4e1998d05174a30341068abb03923c0c41c882307a60c3a18fc31f0a1234ea18fc3190666341455d81c90e6e0c7a304c2fd0cca353c37f960f18fe34b4698812319ed0c7e34b83190cca1bfc4fd8cd70c1216dc9768e9b1efe30b46f392b30de60c7c09993c88c130c643328d4f1a8a0ccc6828fd506da23bca1d4319900a351465e8ba504620c641058609197a19946a7870f18d60bd482d4609957632f4635946307a7048c7f94319866a1df44028d45197a2e941188abb10aa303434b871718d619946a786ff052218ec6a38fd50b620c64a428b370a0a548c6968d3109522fe44359382863316c438782f5104e208445190d1105a2fe430495c10632129c1e98e788c771a5c2db863b0c15215655d8cbd18d62154414882b10e614146968c6b04fa1bf414887370a1234ec29f874919264b3a42acc6d1fe52016327926918d60a4410588550d0e14242828abb1a7620146964855841631ac42a83a50a12141455d8d3b1a5a048cb2e40f99d3603e2332cc6b0cca0d446824c9399264c8a332c36906c219943ba88a70a0a34b41b08cbd05ea193c6a28ba520be16047688b36a0bf1c44118905b904220b418a50518a7e048c8969027904621b48134ff38a0a34b2476c1231a5919ae4538d4f0e0e030c39388c511da19ac6a248ed914e030c6a787070e4e) (ReplayFast.packedGroup 6 0x40dc7558fd100ea00e410380d717aa01ac871900507e2277c80882db208252bc11082970f5a40cc21c82af208611bc8ce42db85b6412c078903701d63aac10380d721c6404401c80d100d603bc7e889df07e22f5480280bb017238b4274861312f6411c27884ef23761b0c32f8389073a3d7c82186630a0a11c47a584231e0a3c1c42d40d785b6412c0778fd101d63aac078903701a202ec05c80b31c5a1e7c3d091d910821eb419583f113be10247828771208e035c30e903f08064124309897b23761b0c1c490430cc611c4211461d89be43b41c8840d00aa188c30e928109ca24e206bc039208252bc6e583fd00aa035c824903310324014938817715070d147d348198bd220645844771807213a482094af07fa015482484ad0116401413e82810bd22c24819458f8cf240ca195c32b081e005a204c7a107af1eb475f432ba0821e7c3e3820705b6412c195846f1b96410c2c784ed1ebe4a847d3877112350cae3cf884925c2283481f84392085081e0758eab007203bc7e880f1206e02dc0598e2d1202055c3978f05020a13c427690411b96411c0d08a8308121e7c8ec884901ae4b841eb9033207e0e24195820700aa00d2541c0ef1fa224040ab8f05112713c408292c7295d1026068806d2022106c00b42db81d63aac01c80ef01a2102416d9047150652bc449806b14c313b448048939506410423b80f1206e0acc0758eab00ea03bc7e880d10f3e2984449819d1f4d2a0e16d885589d2411a16dc40901e240dc159869b01d63aac01c807501de3f44068847903423e248ce8893239a47643d687ed10aa52bc54191ab05b63c140bd8d8b05ae073216dc0ef1fa206840758eab00ea11e406880f1206e0acc204903f1f12476434d91cd10aa52bc54182db016638b402984f11ebe139427781bd221203d401a934b04fa45ba541c0ef14eb13c448048559f7e24042788855208129863d087ad01e240dc0758eab00720344520c08b0502286e1a2903292732d447494221807240442f489390442206613e808a85b701d44498819233a1eb401c90371746401416d91aa881303bc7e8840913bf06840cf9047137b13b47af44098812410423b80f1206e0acc34d80eb1d5600e403a80ef1fa2034405b8f89233a47643d689bd235601a4480872f1e0a052c96349bd882a03ac75580ef1fa203c481b80b320222e8c2f48057127200c49cd865a927328fc75f8f04881303c481b82b301d63aac01c807501de3f4406880bb016638b42048391222e13a427884e5208e3d7c4808479034246ac0de8ba301ea442463c48dda08a4b54200930f207d1cbe7e8890102ae464c78247139bfa1d5a213c6d1210d0c6e37f8775129d08ce18d88ce82c305849f6827d0e564e420b0c161069608ca0b0d39102c210ec389416184664e44a1b84fb084e05840068ac48e2708cc1a88233272250dc27d84270e2633040068b3c8e27109c1198713001a2fba244c489144e051a389c233272250dc27d84271272337c44587070e4e230c868939102d604ec29b938e884f50dc1198d0b27d908ce119871317c6109a389c427286e1c4c29f874718ee499c7394427846650dc38984270096333455481610e261cbc9c8843b02d64f3c5808db1219604647b281bb2906082c411890f1072507a213c233286e1c4c2138aa911ba2c02213c233286e1c4c397939125d60bf42138273137a082c48793ed02d6432ca728a54937b1d1c5df4427a7221d1c4b18349041605ac61584268e274e440b48712927335b429f8da68e5f1cbc5f748dd82c24e440b593cf219604640dd836d1072208c187821117a11cbe06193910e5e05a40258ac48e5f222c21d9390846708cca1b472b8876009a119d3ed0dfe4e4429b816919ce079c0b593cf0e56432c38c82fd04660d241b78ec1111e0e7c749472b82d205ac8658233195a0dbc4478c048e2735ac29f8da48dd7025c1e684608d8f14dc3a38cdb1e2919ae11e85b704d209c47c683cd1df5189610f82e920350c6e41f965e81f305a46ec852501f1085e5798b85023e29d207cc1691bb204c42f98697209e335c13e87010cd61d5c72d831b25ea1524225835101f22f645d88afd14fa2f0c4ef8bba81f33a6c35f85c914d6189407c837f042e1b1c321871315c6070c5b046c79e02093c786466b82d2376409885f30d2e413c66b827d0e0217243ab8c471cb60c6c22588dd042e11565308b32842f3b747758edf1dde101410b401580f6005218dc75708aa0aaa17cc6c7284a1b0a0b4c7011db605a49f990cb020e0c6c4b182f9282d0c6e335816927e6432c083807f0e020c6c68b83bb0cef2b541a394ea863705a49f990cb020e19dc03f86eb2cd635445d2831a8dd705a40b590ca8cd705a49f990cb020e01fc38086eb0dda1ba46cc866b166a0c6c39783c11802197a335c16927e6432c083807f1a2e4c5c397809b178e086439586e91b321bb437584fb0e0209ac0b1866b07f21e0485a865e8e571ba46cc816927e6432c08384fb12c652d410c8c59057e4c4233bc72b0b6e3664a268d170cee00d2395c3bb162105a652281690e021694520416989f6155c38094cb29f626f40b48a410e5610dc49c8a1b1a661dac5234a1b9ea213ec2f48232927313ec2ab94cb2062291c49c472b8136155c34b80330062007c98b83bb18b240d4117928c82d3)))) (q (q (ReplayFast.packedGroup 6 0xab47429044811747349704063837624040db82fd0e5d00060318eab01d240dc110904701163f4406b9045022602bc0009032815f01e4157922c80030d0400040638442411c0458fd101ae41142c1846b0226034424988610f5a506c0578f0501163f441ff80b702e605dc03140af81ae4114110904701163f442c1846b02260344020817b2b160222045c221208e02ec05b80b9149203b4755903708123c1405787db01160b447d381a502f20572045c0af0f5e02dc05c80bb14923aac01c80d1011502be2048f05016e02e405d8a491d5608848238113239a47647df81531ebe13c482080af141a0812204c0b7017202ec5248eab007203b41ff8221208e000437686f30226035c82280b31c5a04243558fa7034a102420b81fb1d260e242338bc9044608742e485e904fa40fc99a8f8b0761119e00080b7017202ec5248eab00ea00e4076903701ae4114110904708d6044c75c82af068240ca20bc0b7017202ec5248eab007203b481b811301a22e8c8028f95050a1e843d6808a881303b481b80b7017202ec5248eab0226035c822805300aa2e8c802903f1f2a0a14903933487ff088400086f327f60d0c000438d834e0b6e2788f5e840b081482142d180021bc437686f31c5a0a041684221844240fc27483ff20810b46a1490328443000406b904509d213b48208f5f0442368c3e692a106863e9a110c00102a63c1408492c6840f13a41689040822f119c82140638d5e3e9a000c2db1d56035c8228221208211a40008113017602dc05c80b31c5a0e347e88593157240dc103811707fe40fc20c80630bd2410c453857b0a2e46821f3c3e70f5d0ffe06b904501a23c5c43183e7a39a3fe208bd037200a0a5c90384ac80c70e4c20c859300ae17a4ae48a3f114e018c48d84ed09c6045a1c6c0d705a2411216dc0d7208a0004110904101ce3f44168c4ed265a3d7a110c4e90003035c82280bb016e02e4716904708d600042c18fd1149203b47559037015e4104103841309de139449a42078226035c82280d124560caa057d047015e410c05b80b90176035c82285831fa22924755807501da40dc2358113040e09f41428281200a40cc33c93852096198c1598fdd1f02157c95d8866840f02dc05c80bb01ae41142c18fd114923aac076903708d6044c46087af239a476419582971ff20f7481f85f50bd2106432d40af81ae41142c18fd101da40dc05b80b901762924755846b02260e3c05794f1118102be06b90450226034405c827d050a0a048029033270a198c2118841247d000606b9045208e11ac0898001208202bc75582211fa203b481b8039040a410c10391ff05a23e42102c03901da40dc10280d7208a11ac08980d109263e444308ba30f5a230413e82810b1d088606b904508d6044c06891990376044c06b9045239a47647df890102ae3c140828ff9258e40fa102d04b044240dc0768fd10226035c82282db11ca218c42f838d11061a94102438d82264734aa142db9fa201d406b9045022648b2110c0d7208a11ac08980d105661264430885f0f5a47847d38039148102be0009041208e044c06b904501d2039c81b8fd1015e410c03d822120960acc9164221a0860e3c0738fd101d240dc06b9045208e044c34d82db044240fa16dc46b007e3cb47c8886310c2477412f8259108a216415783b1112e2292110d043071e039c7e881a101d240dc06b904508d6044c06882212066467c8d9422180a2410c07480d7208a02e41108297052a4e1458485e9165d0a5e5d18d3f200908861c780d7208a11ac089952c815f035c822846b0226034497e80e9206e035c822846b022655940738fd101ae4114235811310c6217c8e682211d5a02ba110c0e9206e0abc81982b32096035c1c690448003035c822904708d60004110904305b63aac074903705660abc14b904b2066218c8ec838d8126111433c903f17460f9a16dd04701ae4114235838d0f5e1ed48ec8869052e40dc07682da871b411c00080d7208a11ac1ff903701da0e321ffc113052e218c8ec8f9505a223021c6c0d7208a11ac08980d125fa0b6e089838c8443035c822846b02260884431886123b2211442c82db206e03a40768eab071b29d47df42db8226035c82282b3055e412c81982db1d560e3481f840d06550e364c2851b15050cae8088f9485b740cc167811301ae411471680e71fa20b6c8248bc9207a3a340348901200a3c1414a841685b7412c08980d7208a18dc206903f007e0f9c1c688a50762096444b42218226035c82280d10925000606b9045208e11ac1108eab01d2039c81b82971fa2035c822811301a229d4431885f23b202bc000806a852f044c06b95652089088606b9045208e11ac08980d100ea13c47af81a70b4d081e01c903701ae4114235811301a247fc249828110be40cc8f08a828227035c8228113080a4122089c20701ae02ec089861311b9044e10380d7208a034405d8e2d0442411c14b903f261e0e4486285f50c1a185c27884e51ebe069c089903701d203b47558fd11202160c1958f0500aa0b6a195c17b2336222216dc0b31809044e05981131d560144602411381ae411482582b3059e411c0d3846d01a202ec716807529da221c3548663068240cca5683ff2886044c5d1429781ae1004822422189d2081e96a80d781a238b407880eb01de) (q (ReplayFast.packedGroup 6 0x212497090f71b9505de031817683c3078414cc0110261078602e903f03c209ec82242979eb23aaa13dc401002d078600080db04f63e9c0f082970f3e210487a84a5087e411c23e90431a1a410214bc05d207e00fc03181d700d5078602e903f007e05cc03181e084f7017481f803f02e6018c0c481e19d5602243d791d91f7e075e02e903f00021004a5792db2089022e17a93192905017604580111d9a0174820851500c638b438b8b510bbe178c8248a6b07fa29ca02ec055002238b4948805d1f4e075c57b80f5021204147af81e10b6a263a0f0c1a30722018c8dd8c3b2086411c950851b0b35050671685df0281075e045801100aa4a440b481d70b6e009a0ebce2d028313bc5a8408b80222e32021c7a50f62036c03b8063000240143d3804317aa103475590372096113c22282eb217e0ab4932405d8022015494883910d2a018c0008e2d00fe041c01a8d5100ba3f442749047034204d40b9855703123aaca4f87570072139427783ed289e3a4c8db84a51f1e160c822405d820e06146fd40118a06022c82284df207e10042608063156e00fc9c0879f0f421f1c421805d075e0ecc82080110b92229c2748abd09e2411c2af81411ebd06d65069040831f0a149ee4101a5423e9a045c4c100c6137c81f803f0116040482094af00ba211c3d481779f7e01ac75580dd265240da080c40f0369022e81f800101163f42050c38f08de54b47df408b81b6022c05092db295d028606d803f00c601ac3cf87a10f8e210c02e83af2082004427888d31ebd022e01f806307e2103c03590410f42210c02e4063811641140318fd10002168c0bb80631fa2022c82285a301423aac01c80d3000205cc0808ec5094a119423e847b0902155c8209043209602241c787af0f56473442084f908464124331802709f64632080c08b208a106c1f8817300c63f440508eab02020cac979903682030284755803901af034c97f40ab8f5a0222050c08b208a114c0318fd10142062c782818f1c5a054c7af82251fe10286045904500c63f4400080a10b46078a045c08b04f6018c7e88001014216740f140a180c606b47e8408b84f60404820846901ae123c0318fd100020b1c2be829903c2075c96a80a10116000413d80631fa20b1c14c81e103ae0284055877f06d238b406b8101208209f41c182a1053e40dc5d19089052d0a660318fd103563d7c13d81531e0a0a2e280813083af0b1c2be827b0202410423480d7091e018c7e892d501be075c045d5af00a2124c81f808b10c5075e716800100c63f4406b827b058e075c06f877f06d20404820846905420e0c8028299053e0a2a163c0631fa200040bb827b8202410406b80631fa20004716818b031e3c140a98f5f035609ec0f482c7207e0e2c0c7803b044a3de41be84f309ce1e145e48ba3009e179c15092b8858f38b422b8224851740dc5d18f99206509ee06b80631fa2063c71685a50eae09ec22b903e84f7035c0318fd1030e3e9c2c990470b4a15f413d90430a360a2a13dc0631fa2035c0c78e2d08921d5a080c0d700c63f4413d8f0523621a640c58101091e000471682c7088e06b41c142c7a36201340c5927724f5040606b80631fa20404782827b82a60b6a080c18b2445035e080848f04f63d7c06b81a589e24b5206bc1a502e63aac01c903701ae40145d19271240e55a206bc1a502e63aac06b903f007240dc06c805705a20cac3d087ad1d1e0b1c04342d180ae17a410f8fd7296909ee0d281731d56035c81f8039206e03640318fd102a63c1402a81851f4e068c13d904917921014ab487a10f5a49c47478087200a0b1e819827d241909ee26f8eab04f640dc03a840d220a412c8028ba31f5109ee20c8eab091e410496a827b147e196c1c985f50f6e410a13dd0371d5617a42f2900517460aac5b94205820a4b1a0d2c0d7207e06948248419040a08860338016840b018c7e8800124f2411c23581a52092035c81f90371d56036403a848f040a4b54206904b056608842be838d0f1d08860f181e503360da46d04205807203649159568834b06940dbc405002d06961f8903701ae40fc75580631fa2000457580392ad21ea493c840b10d2372cab2857d02ef06b40f140d78802035c080c06325e63f4206bceab206e040442290371d5604041d2848f01ae020c22d41018f5e216c43188c1095a408413e8281200a412c81981f90cf20b1c13d90430cc6229206bd037008a01d48e691d91f2a0cac5d180d71e0a04047fc904109e238b47af815d1fba412c1708389097213bc1d885c90da905760d3885482033c140188105020e3d7c7d381a31fba412c1708ff92081035e0a98f5f1ff202be278904080c706ec48084f1037624040db80d7037629846e5904100c6055c7828901020a036c716872f0e46139c5fa80af1d5601f40268c011aa227d496385030a0a40fca57803f25c2214c3d4806d0daa3042057cfa71b96410482381a101b605dc01c810500ee00049638893207e4b841ec884b239a02bc82140d7837629846e590470342055c782890101b6000403f81b118be0404755807501ae05cc0e193ad068a145c81980b10ac20adc442904b10ca4a248228113a5aa124a080c07f0202539492e40d7a08200e406b904311264e1a06bc0750362041400092c7112640fc970884b239a02be3d691cf18c2) (ReplayFast.packedGroup 6 0x10482180111e0a018c01d80a300c22832051c0111e0a00ec7af80f70082410c820838f08de01747e8807b00c60fc496a83fd209218a482580ab208e069c176878d0f921f440f6885910a6108c1ef8663295a1a7c8cb80dd01a640dc75582932481018642788530f9a1ea43ea87fc80bb028c7af805d09e2018482092d50082410c1c791cd00c22784822405d80c20174822858301c60104821886321fd028e0088f0500ba0184822858301c601048218471092e2e74431406180c2028c82094af0159028e05180412086017423881a100f601143e680db24c902b6051805d0342010482180db29ae25c2051c0a300223c14030903f009201048218063015a3d7c2789041295e0362056c0111e0a22243e687a50f961fc405182ad00223c14030903f009201740d08063000201ac03494af07e211f4252857d02ee0742030c05d03420044782806301ae01847af88890f961f343f887a5015e0ab405181cd06d202b403440af80ba01847af80111e0a03dc020904308e2068403d806311b1018603083f101ae0104821805d08e2068403d80631c5a036c0bc8fa7036202bc82484f1030a410428b838f275a05ec47789710afa47341ef85f50cbe1ccc4a7418589e241040bc8fa7030a010482180db00ba11c40d0807b233a21648064185836205ee03f8001055a033c240904b056e286a057c3fd015d05e606d80111e0a035c020904300ba11c40d0807b00c6146c67c8a070fba1f5c93287ed055a07340bbc369015b0b54988903680c305dc7d3807f00c206c4020904300ba00447828063000200ec06d806b0f3e212427a82ad019e11f40da406180c202b20bbc05d0082410c0088f050a361ffa06bc0111e0a05ec056c44f1d5502260f8826680bb411c274805d25aa411c04480ab800211fc95f405da08e13a482080412086004402e8f04811313a482080412086004478283f100bb13b450681771ebd010602e804110a901760568eab01563f440088f0502f6022481f804900c6035a020c0ab1fa202b475580111e0a05ec02080450f921eb402e4177a22a2222055c0ab1d5602b621f80ad208904be28b8436815b022481f8063015a1e7c9c040ad811240fc42487c71ff204bc82040ab810a01d4044903f00223c14031800101a602ac0bc8fa7015a120c1cc84e909e23bfc8238f5f055a011407b81a70f9a465c3d284792436412c1709048815b022481f80111e0a018c82094af0f8a1e7c42487c725c202b46e587fd137902ae06980111e0a022481f804900c602ac06bd4af01ad02ae0088f05011240fc02480aa811311140448eaa8283006c18293bd013903669dc806a8083411406c80111e0a0104031941b01ae1ebc96a87cb025f13a40229046822f0f9c63040ab89d2411c02280ab0f9101160088f0500c613c4022408980223c140318117011213a427890471ebe069c3fe87cd0f4a3efa08bc1170872411208bd041022e036403180111e0a010403587a910d2125208bc48f25a9022627490470112120c21c8445208a3aac06c846b022606947af411380ea00447828063000203dc0d391970ffa0ab43e48eff0f5a3afc7e8408980223c1401d80631f4e10e42229045034a3aac06c8f5f02f205dc04440619ebe0044782888907ae1f2202ec0111e0a10fc75f8eaa808b28847af40438a3653da008c011051600442be806302e60114755818b03123f447d3819d008640fc02e904501c6073c3f891d9270101760228eab002238b41784043808a3aac22780451d56062c7e881891f4e06740b980110afa018c82280e3039e1fd44348043208211a40894043808a3aac0c58fd103123e9c0ce80110afa018c0b9904501c6073c3fa88690086111408b849280870e440228eab03163f440c48fa7033a00442be806302e6411407181cf0fe6013403e83f100c2101482484df0b2228fc88281412196010c01a4045808a40fc02e8fa70203041c963405d80ba3f4401c80d3002205cc2be806325ba39fa030d4c309d24b5202ec03902e6004403181851f4e01747af85a3034a035a02ec0ff0346018c918803901a61eac044404581a6004402e8f5f008a05cc2be80631eb241142d18fd125ba203a02ec01102e615f403184ed208e3d6482285a31fa206840e787f123b2224c7df401180ba018403183f1053205cc008843f1d56075c81f804501ad00460eb903f00c201741f8801120860404082841b2092081c097804d00a60784755420783ae40fc01f805d07e2018c0b982071d56035e06b8fbe840f0404276904720860184031845103123e9c298851b15a50406030805d08363d7c080904283c3401453585d1230104060eb903f00c201741f88063081e410423780a1141a4694755884f179229ac3e6810123a5075e030841500b904060c4810082ef4d549504061a08a018414c806302ee40fc9c087a50fe63f4407181731eb23aac0c48fa7033a073c2c18207208d05de7e88177040a3d7a0bbc05d08164cb48204061a08a01741f8801100c600040bb903f00aa102c82081d724f204bc87d904701ea3d7c03082ec83af411406f806302e6062c7558039260105de008813100c605cc0c5829680bb018c000805d207e07847e88177208a4e043cf88490f8e3fe482084f11ebe4a847d38185082105de0eb81e11fa2017481f8001007e4b6c82081770f3e))) (q (ReplayFast.packedGroup 6 0x1cb4462886d030a16f40ce83a528d612dc4b280d8833b06140578c770e5a231443c886d0e4a319c29f804901ff03fc0c5c0a3013636346424185815e31dc29f818a82bb02bc63b853f19360034061872d02ba0e940c2818b99523e4c5ef4185919a22440578c770a7e1a441ab85bd196205ec1f18c8482f712a47d6415d815e31dc64d800d01861cb4462886d0a7e3a0ca358f93096e0d5c2de80d9976e32c206bc1c3153502be39280d7015e0364348815d01a651dc6ed804882bb035c64d815d02ef0d2c006415d8a0202bc06b8c9b0e061c943c089dc81b302bc06b8f9302ba0364658415d81ae326c057870301a62772057c0d71936017c057834b18cd035e06b815d02ed035e2808c91079250744e0872d1186434406b817b1962061464284b11f1906161e4941d0e5a230c8688f9b1b221a542a98d8323e2123c34d8463241e19fa0bdc69501a64b9a0bcc4a322d105de28085a102320f24a0e8695163a154c648854115362e240e1872d0b0a23142ac87e32c72060c0ad808513564df20aec3c9283a16dc305823d190a1404648872d119a224458e93cb1536448446494951961044e247861881b3222c8f688c5115222643838ca901ae326c83f8b1914fd035e2808169004d02bea328b1d0a0631ac05786450c7e18dc64d933d1945034e3bb87791922319c06c80d70186034c07fc0af1639034e06980d981b2231407dcdad0e59036607d8c850eee324406c8c77095221e43a6886d28d60e9437b873f02c2028c45880e317d6355464d8f7f0c6e4d9c07f8769137103fe907860a81f703643bc836109b20392071cca91f2605a455240d98ef21ddc6488c67163a071c06c80c329bd03666338b1d038e270462d80e500961c2c64d920b14322c3c5c740d78ef203940258c9b0b6e1d3c3a689c101a612bc38e890717121462069c775195e140c06995091a02326a069c775195e1ddc648877918ce538454d40af838e537a056c231000102ae37785e309c1028e2548c8681431c24450860680df0254153406388d23eca030ca891532083453c4049843e012461e8c9b067e01ba024c0a100c6087c53f80a300c20124330833f204501265f58c2b28be301c39688c5119a233c44c882310da21e4aa58891107e0c2408c86db01f60bdc2ec83a5009202ac62680ad0ff630d44cf8c1b2b560ea4586878923fa1f6c6618c28815b143460d95b5151902aeb1188c510da2fac281884d183630a49c18a8c80c3018c05080a314fe087c17480ab18ce2c3c03040ab80c6028496640a3a91e2e3a050c063043e268c9f880c3066e012c037c2e91b7e51fc5e5406385d2498c10f86b900c30cfc80b4041a86636ba01dc1d5059a24fa01ccf5702aa3f2a009c061172a1f3c285870107e20c445a18001008200e400980c3244a37342fd80a101462e440318eaf1d6e461401d91a3006a1e7c01b805300de140c00181231765028e009806104ae0002050c06116861f3c0208b950026489468b81f9155a3dfc891406380260184000850b172a030c6e685fb0bf22d0c3e78041244a345c188870107e2018c835906107ca00ec5568f7f1ef61afc82e835724c500ee39181fb09ee4422009c03900c2000418883f10076004c75d806320d100e603087cf00822d0c3918701009e3544319916f17d22fd41984013807601845ca87cf0082000418885c907e207e49078aad1d763dfc84680391f2a2a7c3cf87a120f2468c42182b1046e004c1d8403b80761f3c38080a103fa07ec5fa40a1808201845a18b950f9e028410d8d530c6502860308bc906960ba201dc06117921f3c0208b430e463704198863305fe3a7c10e93150eaa014c4138503007501060308001062201fc040807300fa020c0108ebb20d242747de80d3056a01040508f7d214a068c07f90d880c74ad47ca404180c22e540318001014213c402040a1818202fc05e80b300c22e5417c406381060084a2680c1010225f451b8bc91ef637a2030c7cf07e207dc03085f507d22ed4188806300fe020c010909d212e3ef47fa884f0f9a46b41968f7c80c71c0403085b50f9e07dc5da8bc107d22b5c7bf841d06c247a2030d1750f9d01767638ae6808b3bdc12c8f1280874cec5c340419dd23dba01dc5251e4d00466cb8daf0ab6374a000c00107e20184020904300c6103c2059045207e037c9c087a910d23cd2000c03b208e004481f806100ba3f440318001008a1f343d29381208a11f4919403b89d20182008c0111e0a018402e8fd10082410c03180010076103482584730086411406f84e909e2411c7af804501ee069c3e487cb231223a43d682ad056640cc81b837905ce09f414988c11d55010e716800100c211f402e8fd1089a1654252403b80c2010482180111e0a00ec822847d01423d7c2278eab01a613a48238471034e011408987c91f4e1f6402140a189e2018201dc06105b6018c824840500223c1401d80df00d61e7c3e3806102ba1ff2030c0ab00ba3f4403081ab1c5a0284a5791d70896113411240a180223c1405580a30082410c820805d1fa2018c71680a1141a3aac42987a91826037481b845308b902ae96a904501be01048219041141a214c3d480111e0a018c60940a3a082010482180111e0a018c051904525aa00ec06f80d8814701747e885a300ba3f4403081ab0002078a030cf5f2082) (q (ReplayFast.packedGroup 6 0x2e641c18ba10efa10345c782f514fa04dc5e18afd223215944b3934727161a1c04283a50149039e09b8bc31762005c5c78a7d02462f6467b8bbb08160584073834b03c9039e39d86ff171e0594073877d2a461a1c1f140e7826e07a4073936a8817102c53e440daa461a1c8c3440b971e2ec40918137178605848288ee517420ccc39b8b991dde0bd420195a481ff0f9c07f44098aae1baa1bec6e906f9080e2da8202880b17048ea43ff8b6a34521f6c53b19c10f9e2b6843a8533240c14c43d7815e32ba005c6b300150ebe38f947c871f0204a3943899a4250c21bec6e31b9d077e2de8670826f29f45c7813715fa077c5d08357823e0f5a09bc3890a022ec453e835717b20df409b83ae86fb048c5c7435780762eec2848bd729ba2e3c2808bb1282629f2115c50b002d077e5c7838f07120fb42a883e704562f4c3bf853b1776077c2838bd9002e396c3839191179508ae1f6855107ce222c1158c5314fa2f641be835717310fb639283b3876629f21f3c77f0a122f5c1f38bcb0e021a3c3ab43e7845600341f3800d0186523a1f3c0c30efe24441ab90df0dc62f645db8c530a762eea115c7470a9e08ac5e5932f14da1b145c992cb17ad08ae2a7868704550f8e8c383df86962e621ebc3d70a120eca1ebcafd03820da41d98bc303ca15041ec8bb102623b946f687370aca3bbc343850b002e41b4414883d061e0c2c1b8820b07ae1b745bd84cd13f621d21ecc50507650f5e2a08285050e45721d9cafd17ae2e3c08f83b301860f5c5d081c107b22f0c2a0872d1db24f7c80488cf0d0e0a1c10589fb16f50f665eb83d9118a47b439394dd17b10f665d08b8f17ae208c18586d103b50f5e5eb8b8f06960ece57e83db17310df618881dd0aa20df40c98c5f23de3b1a1bec1190a022ec4284837d10e625cc1d7c5db17750e0e1c181c917862e3c7b183898a122f5a1c1c38307120e3e2808bb087130e245dd853b0a122f5cada8b8e87070e0c5d8836d1076231c9d4838d8a0a2f5a1c4c5671e822bf4b1a8b8e87071c3c2608bc302c207249f485590ab62eec25b8f4115fa04841b68839107a1f8c4488a9686fb23348668bd6862b16d4380869719ae07f4a24911305fa0c5217cc70b200e082c17c43398d122c62195c95926b2588217cd32b2bb10bde06191ec85e33b040b842eb82c23f4c6b040a390da21e405142e782d2402a170c52728510b6ea078b2d05b634945a48cae85b71cfc39e8d9d1672374216acd2717b10b462d18ec4858f3dcc0a98f1a856b2a0453e419d833a024c214925c855b0d7498842a18e6e3c8a14cc5531a6d02d609180b5259d00ee280803b06a215ac3bb8299122e06ce1b080e4807700ec28484b714d20d4428489af053229ec2b587770d7a3d6c0d980c50a8a14b494182a106c20ce472d8df1286a134a01dc2a1053215bc38d89af007640ea150c4cf05320a842da871b25064a5409842a18a8a15ac8e5829914f64b1c267928302621c0c25884d3053229ec35e89af1eb606cc062429986c215ac2a2850712550a5e73283f71cbd0a2e19f8f4c84cf017ca6c423d8c7e005a11bcfff07ee3fda116c6b7141d068e0d18bfc80270cfc009421b942a4974072420780a64c120fecc690bd907c66638bad18e64dec60b41ed960a2bd458a94451649078e82e8259201d07862dc85f083af41ec12c902483a302fc06086c8839f17dc8e141cd8e0254920e2cbdd17022dbc1098b96836b32545e78c41041a327a0d8c6b91c39018652f8060834b1ae481141a39f8e33ba0ced3650de64abc77d418b8556494404c8b7c830b09ac1fc417b8ae23d020bac9d711e903ee6fc83c912063e6a071c121023e314206cc52b219d034e463872c815f036407d80af01a63b42057c0fb01b2038c654868f0e0232c40ba85510eae16dc0578c77027632144e093a9118a21b443c946b197e0e9408c860b02f21694985819302b6059c0b1938d069e1ab420f808d160505d606c85b70d1e04ec64280af18ee32440bd93a881f702bc63b813b190a03ec462886d0a4a25ca071c0af0cc6222c63b813b190a1cb4462886d12e605d4071852482eb04ec64280af18ee198c445872d118a14ec39f8cdc82bb1c04936413b827621340ae813b01b216dc4e0851f079a0eec25b88eb02db1c7c28c415da77e04ee4458ca90a92036434a87010dee270407f8b1d02ba4dd43ab8c9101a632c48f688c51186215c8688beb0696316c09d816d238904ee2a4817502764e3a0bac34d02de1c042a4869526ea05d468b8e8b068a0a920bac5490c3210b45e38cd526824b7a0aec0af01b203fc0e28ca90e7a222c2a487010e4a27040728fb7154a3594069878119620d7c17e888b19521524380835d2a9e4a6406285590b6a307430c95591b323bec68b8ce481ff1a5438081690e5627bc07282fd0459036664d80d919224fbc07f8507002d03fe0578c7707561cb4462889910da3dc46cd946a81b3036407f8177193503fe64d8ca32a9a233444888c510f221b40578c7711ee14fc2be8725030a03fc65887810e7635545f5815d074a51ac25b8a8b0dc624b20aec0af18ee14fc2be818b07c605d207fcc67015e31dc47b8ca32a9a231443c886d0a7e2134642946b0e7e0e946aa80ff17d5036664d815d01b218dc44580c32a124f8c62d869b0d62434c65840d9815e) (ReplayFast.packedGroup 6 0x60c03f8555095e1c0c0b38699273a026c9f98239263e0ef20c1c07f0ebe14042aa84af0d32026c5838199077900ae1a8802b04e6254428286930a021c7428181d1095e1c0c2a992ab09f61d849e691092bce508ca308c270ed64aa49d693bd060a0d940a7402b8a0a0744015802d86a20392015c02b099e00ac2808503005a060ca7d8ec50d32026ca498f51077210da0c1ca4d0056060c38e84af0e064fcc86594b5121e04a474983b90ced060e01585550a02140c0c180f10d32026c9f984df2519060e01593f309be3d42016c02b0aaa1c0c4e7402b86a2074419e802b005a140c5c4807f0a0207945968c050306041c26e41838e0612bca6690af1aa23952016c5010a0612bc00d801f0aa61a641e5809908c6579c6a5928c80573804015802d0d32073a016c4e3005714040e8833d0056060c5c48c0480570794016807d005632044a941838e0612bca668e010a022cb40f281d1067a140c0c18b891caa154c34c85010e3a140c2d08d51079204149be8d132552024c8838579094a44ca0c1c5031526229c28081d1067a079459694110d32060c24784dd149e3e0a0c1c70315ba2a4c2808e012c4e0cf40f28b2d1c2238347f58183089e293c64087c316a9060e2a9962711b61fa49be87fb010a04643e1818316a913762128ee4877b4844155402b805600a427c41d18aa61c0c39181d1095e44240558203abce088a0e8c50306961a640e887fb09b6140428287030eae0d843c041d18d3202ac28282fd09a61c8c257870309be3db41de81d122da171c3078621226a0c8410141d183a20bf47b68dc10e0613749148756877b0bf47b681d10e0613743ab83bd245237021dec2fd1eda16fc01992f483a3137c0e8814b0ac604b42a9814b188a134c9ad94e51a9649720e8c12b03a22b52101d409002d074604d814b0156134c25787030552583c478826f2ac5073e2a9935a81574f2c0558505067e1a5c38184dd259102ae28185530e061c8c17e84af039a24940a58f6d0d2e073c27080ab188a0ef20e7c70305fa12bc0e68f6d0b7616e434b85051a1e073c691815d1abd073e381872305fa12bc0e6892502963db42dd85b90d2e1414269865f1a1e348c1018f5309f251bc51e81d1039d128604184a089a70bf40b8c693095e3db49c985c50b86134c280850309ee25649de836104e628d4a118171006a13d491a41718036015caf491bd02e113de282834b27261a4c39184af0e06311427b828b130113ee426878089ef134c271c4af0c3d134e7b693930d261c8c38184f709a6140c280850509ba3a2c2e185b70b8a1a4c27c8053009a04ac15481e50cba138a27cc0352c9a04b2269c4af0e0624144c0812b09a513de9c985050e0612bc26e828b02961a4c39192c9124913d63498273167227e2271c33f28a601c453589da89a71a4c48285631d26497c09644cd94fe30f225ccf9f002d0c0612289828517052c180802f0e460a2a251c70118424c1a24cd0d52b6a46fa24bcd251b6a4d4c5b4449581861cb2202c74f111d0f1e18483d6876f0f1c1db8be90e020fa432885b5080a444a249d41102d25902241cdf10ead11ee1f9933488e707dc925446f85863b0c152446d8262505c76d8c5c88d702e490943d18bba55ea028c3d100a2165a233c21115bd038e54880e31646048c58943e1849202b21dac3b507c11196760941688bb315c0928b2688b7355c29e8b3e88af096480f44539e9e054c7734451875621c2225d31706dd11260b3885d103a1a449ae867e888f14140b0443b82d219aa211c6d1082f030c39344118b5a0634108863d29111036108830f0c221b6441443df87be2a6a173c3d306a20b9a205c64f06290f7e10880a4842f085c090812315dd0f666ec8d870a06197a11bca63046d02961d9813715b202921d9c13707650e361ab8b8f014a04641c6948307bd0e3609b80a5026220ac467870306ae154c4e78bd90d32458c9d48bd686af04dc5d0835714f90e0e05281191bea2e3a09bc0a502322e3c09b81ff0706253c8e386ff176205849d08bd6870704dc1c1838d17ae0c6c5ec8b8f1742029408c8bc307b22ec40b094c514fa072467b8bbb096e50549da43d9826e0e0c1c68bd706362f645d081371786029453e81c9171e04648ab9535106e20f436890d11122453c9ec8e80871b2e3c5d080a5023204dc5e18a7d039242aa1c1c13703fe155c8b1877917ae2f649d488c510460d2c052811907062e3a052c38d014a14142058bd6871b02941c6813717860f642088bbb0a722e3c061872d119a224420b8bcb12862dec9f981bb27b2103220bd3cb014910469e7872a87b302941ec8a7c86af2bf41ab8b8e88172e640528b8f00962f2c6fb83c904165074af840a5971e2ec40528bd7081610445cc80e52a56082c5cc8b8f026e56ac57e804b08762f2c5dd860b074a3622208c13702c22e3c0528bd71762102c5d08bc32b562bf437e80c30e5a231446688cf118e21b443c8891107e47f45dd873f095223843c883a50d0e14742ad840d86c22f62205c3df171e02945eb8bb11ec629f21f1c73f13f9029628580a48707520c5cc4165a2e2520a052c13717861bfc53e80a50392070c5d08afd01cf1df44a740a594fa02945d88b8f026e2f0c82883511741029600b840b14fa2ec45c78123026e2f0c37f816117b21cec67b8bbb01ce))))) (q (q (q (ReplayFast.packedGroup 6 0x9cc025894502320d7404d94b527e643c4757443781a639dc0c343ff9672034a1cfc12101a601cc173412182420d6a144c20b1022061c04f872500ea01e414482d707650d6e408818700ea28cc1ad8991296225aa1adca331022061c03a807906b628bca58895c86b7262403d807710f24e344ca87e301a601d40c083e71265048643c87e3013e01dc03d8075024220440c3807500f20d6c4d68c0f12d50d6e069887900ee01ec9c6835b109a28721adca5100f601dc43c938d013e034c7858a1c81a70d6c04f888b14864f5406988aa86b7290c1ad809f030e0da4072839f1156231c17b8a50873f027c0c3836901ca0d6c1cf8a3b00ee01ec5198a5105ee231443c82fd183a12dc50e938d152628221cfc07b00f243f4528435b813e061c1b481b28637222c39641afa6561cb20c4c2c31729061e0c4809f13d200340c380a513b21c2c3938a33013e192ca0e83c1002d062604f8495030f27a40c38188833b2754abc89b68313027c0bb8a32830f231441187e30696027c4df89d9030e267c9bd8382830f01dc03a95792906082c08c81691bee25340c08a0882ff046414c411380ee01ec0894121931226440c0938d126603fc4ca4113935a4e344d9409f824227a4089809f133d044e08989bf041a0292089c9bf02260b5c0524113830e01d403c8289102644f4187811f124d02a617a807500f20b5c106835a813f292c28284f90152027c090807700f601d408989b3134e24dc64889ad0952071c0bf411389f2044c054812100ea06240ce8d611226259c1b089cc833b067450989e520a224620cec07700f601d427b418989f202a404f812100ee01ec49d894512824e3444087eb1361044e08984f91451044e0c381210152292c03b807b00ea044c51289eb038e05fc25485051421044e03b807b02264dfc3f091410a422874054c0a90312271c0c4809f024200ec49b89a7073e32420c4ca4b024201dc03a819d035e0c6c3ba81892686278c0c081250fc906260ce8189073f4dfc0e390708313292c18d8775007606bc0ce807700ea062441487e903024d0c6b041898312520a18dc1af033a02a4525839f145a1dec18d439f80ea259c49741af815206bc528431b94961bfc2a28d64835f0d844ec419d8152292c04f89550eea4d0c090809f127602a44aa803b128e250482888fc831300ec648811f1239061e04f894c81532ce40544113824227a2054c12113d212dc3ac81870152292c2a486ff1aca0484039807700ea006c182816f03724f940ce87351d3102a60c385591496152434c942b088e027c03d8079129a28a452189b10152071c3f58ffb112a28cc0898588830f292c2a4869928565564296842d0153292c04f807300f601e44a68a29148626c42a087e71ff622b451990fd1a2e0ffa04fca4b0242142418d809f13d206bc054899913a6324417a8fdb12e902a60d789e90886027c054899513a226cc17a8fdb12dd02a64ec8a5100ee01ec29091eb1a69027e0c383450312061c188809f015201dc03d839f1daa3a747dc83210646483c7d58f4911363e8a1cfc189073e155c0cb439f873e1bfc17e871929d606bc013818704f201cc04b8034873f06240b38cba831306bc013818704f20bf438c86ff00e60624402812b16fd06260d78027030e09e41cf88bf1dae1c6437f850d023201dc03d818913ea48247da8fa316a209642db8436873f06bc013818704f20bf438c86ff00e601dc03a94eb0cf62d4401a804d073e0d1474c41878886061c1cfc6ff0e6a253a0c3c2fd06920d8403d807500f2418c75792870312061c83380791e1e01ec83180751d5e10fc1cf8c910a0a24740918d60888706bc395443780ea01e44ab895d088625e21cfcee120c9073e03980cf062201dc03c8f751f5e29240748323064223420d7c1af01360c6c28c81cf1b720e7a0e7c5190aae07fc03b807500f202dc06581631d2e065c139843729560e4c28881ce873f026c0d7831b0a32155c0ff807700ea01e428e8e972196065c139911f26b60e7c28f93e5250a557a28fd5e129f64f9a28ec6ff129e026c03a8079068a1cd4757451980f601d403c8eb30a1b0d1474e41af813601cc0b58e9d00ee01e403a8e9704d6152c0b5819526d607fc18d8169085210b4282850d035e289c4d091690a164a2a286c54b02d606549b58a47282e295415544ffa77a0c141b2822c87ff0ffc51d44fb83be0b72090c12109f3142452544f7a71a21dc0c0412189f213dc52584fb024214145044121915e3cf427f8a9b024224dc2ab916289ff01ec03b938d10f621bc79e877d0dfe4e0c092894f11f913ee3be86ff00ea26cc48c88af069627444b390e9128913e627b8a2b142614146488d61123a048c79e44f7949622bc2a4916289eb07249ec44cf8b92133c271c27d09bb1c9402444cf8e4a003406192cd07ad12961a9912a87d71bf4a7a42398102020c05f80c1130d001e6408ee51fd63fb47508f9d000e3fa20c1c555030608e404d81968473137c28081830aaa140c34c90cb206a073e04d928d1ea1060e28281cf00fe060c0958129147200ac0e880d500fe04ac0948a390e3e317c0b58163180a0fac28084df09fd073e11c84a50a06073c00b44a58a02060c0c485550a0612941a294b4839f140c11c865f039e3cc2252c0f10d324a3211cc4df0305073e0e8833a8307) (q (ReplayFast.packedGroup 6 0x57a12ad14b0dba23ca115c1fd241907ce58586091831073e10c8d1882bb153c0ae41bd892a231406186f71162314c39f8d9e83670edca4e400380061e320d7c00305bd06ae00192c4833b000caf7419180061db2079c00301e502c600180b08313000c3fb4187800606f20c0c00307e9052600191968223000c3e0410f80064992082c0030f1100a600191b88037000c8c1400789da140c0878111029605240e6810d020a00c4014850b0a0e001c24383a12886263c4eb87531be21e1c94f953e800f001c1f884f10296043400d8fbd212e42747b590a28037000c1f88111021e03d400d802f0ff2400c0008e4d1ca639449a88e1d01be1e0a003c10f0222052c0a481cd005200bc0c082c1000e1aec4eb80cf090e140c8fa850b11165044a5381490052033c573924d1af63b049f8814714a6159457f4007830218dc285810f022213c40a581490e3e07340868105005200bc05d80e901da096c20e85071902064431884ed0a060e942de83a123f2001c4458b65169a2cb45648b5d075a340c35c41818c6e0fc4278814b0e3e17d4082802f0302096c00086310b7a222c0c38f231e3e3c4c23483dd04aa19320c3c6370a162b9c5e485031766048c5c84181821e04440a481050052275c445818109fa4d846f841818c6e142c0a4802913ae222c57386bb0d36052c086810503022f2428384ed17362f6c5e2870f28823c945de81570d4d0606285814b037604345e4850709da2e6c5ed8bc528821c3c3538bbc82ff3af4237417186321d347c2415f8d1a175a09fcad3013a019c5dd41218a120582089cf211a2102766cf809d0456367204ec09d06c200346c78c850ef20a448ad80d281df56ac6ac40d39ab256ac5a5409d813a034c50f82e70365034e6c78361009502760698d8f013a029a069c7010d2a005c50f83c101a60efc73180270b6e00241b18365019d034e6428b4b2b56140c6ac40a9aa563362053cc8518524b346c740a1abe2336204fc123204d0276061804a80f70a04142901280f301e414182851c7101e670c82811c3501de0d58d3880e74a5ca0b405981462ea444693968007027c00188c5092a01644b0809f0706016602c8a51013e061c00188c513b21c2c393864b0c8e034c8a88a3b0b7a239c41c8663280a597c34d899d1b6619fc4c68189133501660698187013e000c462915114762544057899f01522762001c0590006034c04f8073041601dc03c836105ee0bf40b88a1080f301cc105805901a6061c1b480758ec22caa039c07500f6016441180d3030e0da404f80731432017c0ce407580f6034c02c8273030e0da404f872500ea01e404d833d1d5d01ee0018823013e0d8417b84172b76271a03bc07b00ee21e49c680590006034c0c38369013e0ffc04e8a2505ee2caa04ec0590ec2034a02cc003013e0164050809d06b60a240d740a1813e082c050932b00061cb2050c35b00b30164050899f137e084c51940a180b2204403a8079013a0a343468a3280b3204406985b71b22082c02c409d8006208c04f89892af20c24211898a80b3061c03a8079133e302c0524003937e0484089800300b20f2410f40598226208c0c3800304160c3c08c83090dba0484408807500f207cc02c809d132a302c4b7409d90f2204403b807b00ea01e429187470a7a0a3449940598aa6138425a86ef01a61a44381818706d201cc874821f01f60234794834f00b24d7a046c5530e06013c29488bd01de124420d928c80b3034c0048691030e0da404f872500e60d3c3b4925d02f21e02004c6910856023433e40038226154c06981211046000c1e5860b21220274218805910f2204403b807b00ea01e4004409d8aa6208c1e5909101a61a4443c881100ee01ec03a807902be426402681f3001302745178995001224ca04ec07700f6285c4a580098a7a148a001c0731046044c0bf80d30e06000c0198031096610bc2e183b9074613bc1c240039046044c090807700ea060404e80090142000c18383451d2902862a9807301a6027413c8f2900ee01ec1a284451daa0c1c7d1400980e6034c04e8279006a0bd400480a700ee01ec08c8129020e041418780a1236258a40e78fa113923ed40aa813e839f1c0c069867b1b222d44391839e814301cc0698279006a041c0c38369013e1c9403b80751d3a3a6433d960f0679027617a86db01a601cc17881cf013a3dd4083881d006a3644050839e839f034c039807700f601e47d892fb020e207204ec0d300e610ac222860b073e028401a8129020e02748be80b9039d0e7e21b809e85e30bd436d8553013e01cc6fb82f1073e111479480a1086f012c4ea439f80f601e480a83071e210bc603a80791d4e0c1c00140a1813e030c0698073005e25fc2e28209069e08a451d869b014106060908187013e044c41183690e4a0c2c08c8df7009105fe37982f3061604643af861f180904860c38113119e20fc41180d31cee034c59c8187024209cc105830f0612046417993bd146a0db40dd93f305e1048631d820b02fe0c3a089c8c321a2034c039812102262ce40c082e71409060604f81130096030c46190d10242233c41f8a03135a21e4411809f00ee01ec21b820b061230ac36e87470a45044e46190d10242233c41f887910461f8c069809f00ee01ec03a8079271a0e7c21b820b07fe285c0898181061e) (ReplayFast.packedGroup 6 0x38540ab8ae680e7001c72380dd0e021c0c90e8073026238dca0b827d02e6479c07a87a11d921eb471d8087052a37aa002c0071c8e03740a98c130f3e1f1c00283110285001673281b1000a3af471b400582a6001c72380dd18261e7c5388e6d04a60014102c32f1cdd06c637186e12b5239ec318410f883600a600b93c1028a053c9e080070e021d4423e81b11c8e037410f836f04fa0fbc2fa84e909e239b470281a7021e189c71b8253005211c4734843f054e0d144b44029856200a4969801a821f069c0038e4701ba1d4c37186e10e961d44737862d056611e406d810f0e261f340a987fc83631c0437f9134833f015c00387010ea2087c9a8844f0779053e38086ff029e22d472c414f800e38f40a6c25f0149052e01f803d1c3d051614b83fd074d036e02987bc80d71d4c3a587511c2a055c0aa8713040a3812031c6311b75001e0a2806b07ea1b8c37084f10c62001c1bc814f06a605140a6806b07ea13b403184050b51018e0038373028a13b472b84f11c9a0de470780db07ea17d41f884190836392c729858300c50516035814f000e1b843738373066101ae003806b028a0de41b983db1bfd0516196814e80d706c431b83f5029e090415e8229059e1c0437f806b064a05340a58a9b014a0514108806112420ffc1fc866080d7053c0d8863704520b3c37f806b028b2b9c0529205092901ae003837900d6001c1b98e0e80d7001c03583731bfd01ae06d803d0362053c18887010dfe067c0a287cd0f4a3bb403541b1800e0dcc1fa814f000e1d4c38086e30e961bfc38187511cb2008406181b105ca4fc489a8d7b225e2b9c091848302620d5425d8247028d06c638086ff043e06c20a7c701029e087c926922f000e1bfc19d8e1d00c20edc15e8d2f057e03b4707414f845e032c0a780070dfe0cec57382bf06f2383a15fc7530e961d440ab81550906464c6ff422f829e001c17282e326d21bfc681833b15ce08bc0e98e0f261205546ff422f8ea61c043a586ff0e061d4409883c6829f001c1fa87010dfe00340a782bf0ce60f54003800d0dfe0cec11783fe87ab0fd4003800d029e0afc37f8638857f1bfc15f82c312c60cec1ff414f829e0fd438086e30dfe45e44cb869b11720afe38086e30dfe18dc9b89134829f001c9b4814f07ea0b941ea82bf001a1c046e343d58e961f7a15fc6ff1bad053e00387010dfe087c0a786b906e638720a7c7010e0600ec006879519e206d4af88c9e800f0f541ee875124321bfc19b83f50e021b8c37086e5057e4c449358d5d132e10447a293712756001c0a743e1849e00021eed2190dfe0cdc3808703043e387435c803b09910f5615f920107ea1c0437f8049262249ac13e83e10bea1bfc38183f107d20cfc5c18e0f1ca6393423483d5265a0f747258dff1096052c3d68b8d1b162bc2208c6ff0e020f86330913507c110163a987010e061d4400c86e30dc2091c31a43f58e021bfc32c83f487ff1d4c380874b0e061d44a6c813109050fd638086ff1b760fd41b98e5887eb1c0437f8dbb07c30cfc72c43db82aa383a1e5d41315190f1e3c38482876f1bfc380821f0e060cec70e80010d720714030824f001a2eac7b18b8a857709b415d928e80b3156c02c43ad8d1a2e7a1d1c8b10e92239c0c443a18bea0f82093c23905cd03f637c8749105622c4473882f0e1a16b40939405290630e4937890b01fa1a943518151030d02562828120811f023c04a82fd24ba4ef4929816710390e7e254855b191223821cbc65f01f50bae64882eb169d0d3eaf8834f070b1824594422b8d1e16dc392943f0cbe08aa01dc72500760d4404b835b82620cfc0f284551b550c0e040808325f50aa62ab8091206a0652063c3031a8501fe03f870106b5025e1b0803b055200b41a887250e3a0124380944d06c613644a780c702c6025c1adc3450891025e2ab868f08120f3438a80970f324c2c21583892715031e01684d906a21c9402480c706b6101438a435b86a21c94024802d246e51342db8701257a25fc7f783c51a91031e347944d0b6e1c0474d81fd018e48342248348855300b4331817306a21c9413e8693148a09cc4a8822d242a0aa4a28865917ee0c5e19b90691d763f0c000422d80fa023c04a84ff02ce058c116423d9836133c6b5409d8e4a0f5c7ec95b5264900ee1b0835b007602743bb8551005a24441a889511ab61c9419e8948813b1ddc2a8802d12a2356c392839680770d6c1b0823d013a00ec0168385014d027601d8759013a00b432283851b1d08f61b0802d24920d6c1a894dd015e0e7c6848ccb1ae60bd4283823d2ab62b1c18b81da873f1c9405794dd005a492439f853b070a504c1cb93b10e510e5e2838070870b1c04347895e86b70d841a88725005a017c99c92490a0e195c0388131067a52a21a7d5f119950c662a88910858f270c3a0841080b723fc0a9805b058d069610f81a483e70f5c148820d03e50c2630488e116950c1e60d860916190bde0b08f688583058416042f396b602bc3048d6a80a3572402842f1801a1c94057886b16b60f6c56f42df872e502a160c88b284d0a4634594692c290a3639283d72a5650e2144c2f3078d0626a0288b708f20bd441f882b0f360dac1b69579225203840d0818882bf05840af42858e7e4bda141c1cf0b6a0bf4975825b8e023664604415f8426))) (q (ReplayFast.packedGroup 6 0x19e0338ad280db0d84061806d014e001401287250f022d2c03981bd0d0e1d5c057855301dd01ce00285371ac901b65a5872500da00943c083d72b564d0c6ac406d990a367c5a580ef1b0a1cec24a88c50dee5084637964280c71a549ba405f800a4372012c34b00c600946ce805f1b1d00960318d9d190a33645a5806d004a4caa036c5cf01dd01a6108845080c72b4c01fc50b007b005c03380a4805f17140178279018e09a4a9b401d8622017c68f801d007a1e5418880e50d2200f431b831101ca20945fb403d807a0c4407295f104161c9401f8761009100fe188870b00be1c9c4628823003a2d7ca428ae0807b1c2c39388cf107e0dac188801d00be327c01d8b8b05ae00ac5f3401da2be0c44072805f003a00f43928dbb11ea36fa01ec36b1076231c866401d803a0c44072870b0e4e22e4aa788cf107e0dac15984790cc60db40d080e10d5200de41a8110803b00dc188805f0bea1c2c3928dbb07062d6c39388b92a9e08c446186a303b620b40d081c101e62a5418987cb003900de2fa870b0e4a36ecaec401d85f60bb200dc0050d323b6c3ab854f05d500662db8f9b0b7216ec1e7832a800f117466240058dfe0ecc00c803d0036001401f80370ea2001c380821f24ae00741538ec10dfe1c0c5f2825f04a638d471b80010cc2018c232833f1bde055c1ba8e0a80c70fc471b85f500c638bc9c0879f1092202c1f48e3080c71c0c88284451c6238cc04d9243026a214c0318dee806f00640038701003600f400286ff1c8a38e47158e3d04ae391c3308037083238fa031c7a9182500de2fa80070dfe0fa4720880b10a2462c19d83111c05006600d8005000e1c0437f8063043e07e4907827d26a200dc02b801900d239147158de31c7e095c99a84011c8e0fcc00b84131c8101a600c806303f24d4402b80370e02087c13e920f0036001437f825f04a638d46ef8e2f1c6e4cd433083f3082638c2031c6ff00360ecc01fc03f04b2094c70b403f800e386c1278e2a807b006c00387010dfe19646dd8e471c6e094c1d9401b800e1c0437f8751003619646dd94531c8e00f401f8e25054a09645bd403f800e1c043a881f7010d00f6380827d043e001c7238e2504fe38ea019c3d7014a00a653f948c8037006c0348063007a00cc002803f0051018e00287010dfe0fc43308c8a807f1c0410f85f5007e18547358e651c4a0964612403f802e1b8c37084190c5500a63808069007a087c019801b000a00fc30a802900c500fe645841d002d00a60a585f50e021b8c37086ff0c5619841f8803f1cce3984714880b24b600a201fc0a504b2388401f8e1e80d300cc00d861b014a096472c91a91c4900fe40591cd10c6408201ec033007a029412c8e4d2352388201ec033000a00f40318469000e00145f280330bea1d4c380874b0dfe1d441eb80a504b200fc70e8e4b08e6036c7e78de500d2120a01fc6ff007d01a608f811680c71bfc729803f86420cea01ec0070ea200fc15280a504b221fc70e40338036001400387511c8e391430d8e41006600f4152887f1c7900f600380050bea006c723861b1c8218547248e4500c6378c0198e1b0dc61d4401e80691c7e1114721867d2486256c4258e3923a20222034c0df101647344318f16807b001c01e80051c8a39041fd801701be17d420c8e3f0716202c425885310861ea41d8820f00d9018e0038e471c8a0fec00b87530ea2021420c84628067001c38086ff007e1ef4239821f1c7e00dc6f1827d08f5006e00287530e021d4400d800700661bfc70d825d076500fe02b87bc8067097c00c401b8f7a11cc85b40198dfe0eca002c0190e021bfc89a8019004200140038751081e00fc019806309020b2c00d82ab054a03ac03480ce8037103c01f801b05861c0437f806b86960122034c6e516ea0b0a00dc40f007e018c16584810d3600143a8801b25ca01ac21f806880d70064380806b11aa1e72035c6ff1895006e03184810066103c00c8021000a001c38086ff0e0600ec09e80490d720da41ac8e1b1c42382470c8e2301a203ac157825f034211d400d8069800e01e46f18ddd04fe3782031c40f003218dc38086e30dc21bfc0314033881e006431b87010dc61b8437f803300c718ac6dd403f803218dc38086e30dc21bfc0314033803200840dc82cd19a90066002800700320fc420784150836052c72f8e471c4a3994014879f1092397497085f508ea11dc1028e6c805309644d24019802e001400387530e021d2c37f87030ea200a43308e471c4a385412c80dd007a00fc0a28033003201ac5ea806902aa1c4c72c91df1c0901ae2fa847d000e391c3cf87a123461eb49d784ad1c6e37ac164862701d610fc73780cf1cd20acc0cd936c806711f470a80071c8e13a41f791bb09e239b40198e691c0a3d54623847102aa064471b403f800e391c12c844f00d6063c6f540298dfe1c0c2d18514800b067c002814f005218dc38086e30dc21bfc6dd91a90c6100a6002934500510016014840f00520fc40a780070ea61d2c3a8810f1c8e397c732803f071601cc38980051c0a03d471b80770f42479a07ac0070e021d440fb83250586021e92b821e80ef001c72380dd1cca1d4c38086e30dc21bfc38186311c6e094c79c8e6f00ee38ec95b8ec9062203d493f8c5f26621e1a03bc4810dfe1c0c57c80770076) (q (ReplayFast.packedGroup 6 0x16dca008d910c16155c99589311a12501434d81db1e7606ec222807f032901a600e932b0b6e364430583a501be000c0f5806881cf00ec8f68ccf0e4d037e1f3804680d300ec6be4047803a4cac02385b71b221c941eb80690076264c39388c321a2231443688230b6e364401d860b074a513499580df16822dac184843b060e4dec05240dfa6560bd441185b71b2200eca268609176255dc1e98c1a80d30e146654047803a01a46c38aaf1bb100560168cf50e4e232c45188c511521c941eb8fc50c122d8c5948b6116d60bd4af889230b6208d434e8b3b17e2011c08e84c50c0a07bc25584a9020a3edc00a880d0d160994337406981be4dbc00e80df0e4a1a54a6483a5265600b41e283cd00d21cb4462886d11c2000c2a480e702c2079c26584a7003a16d40b640e7a6561cb4462882301ca1c940ae80a507ae4dec18340df814a332c002801d265600b439286950e161c9c46190d1118a208c07283d71afa4dec60d815d1ac234d400185491d164b2452d4069805a007499587250cbe33d49b185ab00d232a439388cb1146037c3048b6281bf33245d78d711aee4cca034c725003a197c9b185ab0dde01a400e872501ca057428a4069a65600b439283d7060e1cf467a8727118a208c06e86f7116201a45a084c5165101a60f688c321a2231445488230a8601a40f886c7156503761488aa481a3152400140a1840e25da034ccff0d16314c2a18cca803b012c006cced0142003400e8069030630f2050c00d09c501e600295e7257101b623c81aa80d30034057803b01b6230c41688c5104603940368069014209f40688079198a36dc68440d181b6233c41f88c3105a43444628823154e2ac445b9579194e0dac158824d035d028601d80690e0e1cec06d88c5104601b40b988cf107e230c86880a1154e2b045448ab1116e55e41b588d52106068414382d905a611e440081aa814300ec06d88cf107e230c41688c51046039403c8d09198a30e41b68151290501e601d80db118a208c04f8c6d07ce334a034c03b01a1003603c80a101ba00341a8806901a333c45708f631add01a6006835101b62314411806d0e761c1c0348aa7158237d408c93b12c2e058429d81dd2076000a034c70701a2000ca09806881a300341a880db118a208c03680df03ba0344662931d1be9034609180d080db536403694831b024e8206fc351001a036c4628161013e08f206ec5010e4a21ac00680dd000636941a8800d01b6230c8688d351b8d037628080a10e560bc206dd3a91595034e6b5858116b5001e5938cc5000e3d1a068c7251bea21aa050c0a105e102a60b580028143025c39281830a29025e3bf805e80f3003464d406d98e2520c6624069801a35aa012c257212d000e00180970a12001401280e7012d000e68880031909019e39d86fd00d9000e0338ad300d20724001821316ce3364001827d004a01a42be80790dfa2b4c09f873b075a1a340509055004d02862be873b02c235d45d3407980062b4c03380690392364c73a836906ad01a6033800315a6025c1098d85014235642288078800702a40338d85014a2b4c0548c29004a060c0b0813f00060da4b26873b0422356466c81230f7201a480e86870d12005c1d280d11b2d02c604786668153142404b40a18a1e025a001c16105ea02840548abf000620bc41c88e7187244a41b5836d116e0ac42ae8187020603dc84a40038e761bf40128823116255e4a418003023204740dd80b106d60a1c9f98a848163072c0df82f5107620dc41e883121a2224461c9129280a3d9c15c81488007520c08e9579008e082c343870f05ea025c49e889d06da157c0fa883b106230e400184ab098e17342d98acf1f0a2b42054c31f02463562050cd61159a31b409188211046022c8688839280a22dc1b5836d0572068423c80e10161019e6c7802500ce05a46144067812e363c0508655002e019c05240a19b1e02a40508d9f04fa0da40128113014a009c34785b71d3607f490689b90d36109c7ed40a9812e00943bd8ed11b1d02863ac813e812f025c012816901a5025e0698d9d004a02840c18096814300940698d9d014202a40728495118a22a444c888b1b3e1c1c6cb83391b1d034e6ce80a10152039424a8d11119e20fc089836a8153034c05480a11b3a344466c80db02260be464240db948a0092069c0a91b3a012c6c740a98152363c0128a4501a6028468840d39b3a02840898797092902a605480a106ae084464240a9990a02a405085c90092367424a88c52a9604640508025285e1a4c6c985bd011e485415d92010f6502a601280a10b9201246ce8495118a226406185ad0bb20e9404d8f51055a4852050c0a102ee3672050cc851b3a363c06d80a1168a082c1a580a88143363c0698c29004a36746428017026e0d2c106864b0141036e6428d9d06a2367c44591ed118a208c6c780d3004a30a409b834b26f63362069c1690049034605383bf24b9029e24d8b7080e7074ca014025804a01cc6ce40898756005a012cc85004a034a043c5c909b901e6289801680ef1fbc3b0866716560d7493540258a020092039c509004901b607e83a2804b01b45a580251a223214b1a8ad280db33640398c29004a34446c28b4b038e32140368d9d014a083490188391046141418781251ab101ce039801700da142c6ce4073871a) (ReplayFast.packedGroup 6 0x6140dd81e7846634220ddc88b23da233c41f829718621a2c5114185800605a428087070796306a0bdc5510277044407240638a06018a087c023111647b44628823014a1a5408780e5036204ec586937b1651043e283854500461c9408783c509860f340b585df28ba04fa0b5c0230d2a15142f6904f0dde1ba468e89a91669043e25b872500461a5462e820b111647b446288230e464cdc0818de7021e0a2460e410f8a8a008c44587250cbe044419f808c81a7008c051850300c61c8c63d80fc8147140c05580628047028c011804b16b5028e0bd816b01a6028c0168503021e00720bdc0a3111605acb118c5282d71504069804b0a023692087c495118e012c8a486f70cca1e42069c88b0096034c087816b18a60a520b5c0230096150c5ad410f809635aa069d6230147028c069804b05290416445860881a7012c0e885030019028e011804b0e4a2d6c05195ab07ad028e011804b04b2012c006888b23da23143928ced07ae012c411850301a5008e051834b020a028c445804b001a043c24f8023168d043e025800d005a452408785030581043e051802d021e000c2a581e702d62a1c0bd8a14821f012c6d2804b001a222c08291ed118a012c153916a820b00b40258dc681471c9402481050006039424a88c50096099429d80a2820b039424a88cf107e012c68f816b285a432a07ec72507b100b61b0802c81db00ec1b08062813b50741e085ee810f207c0014077a2c24852028c10f03f1012e0c28051009601dc0768017092a2314061803b0b921bdc04e94bd102e22c2028c04b010e074407e80af0096030c3a38c2b041614dc03b80ed002e1254467883f118a21b44118899010e1a6410d83a50baa1b6c185811900a204149e793f30006564c0dd4105809612544628077015e03f4a2f8743020901460b08537010e005c34c85c9121e0144155927d04e210b425e809304d64d3c2cf421b810e058407e80af0096030c3a38c2b04164bac03b80ed002e1254462886d0d32088c137823d121e0aac04c809304e23bec7f1821a84e3000cac9845a847b021c34c8293022643e2111c6990a6e0584088823c81fb02bc02580c30e8e30ac105945f0a6e021c0768017092a233c41f88c51152226434c8d951ee20e940c281610222342407e9161054903f629b81610e8e16bc336869925d6098c137826b26ee107c93d846101fa031404c853515e905de17e836106960d7451a80c50f0101de057804b092a231406180870b9201dc105954b121a04641d28ec10446021c17e836102ee09cc1ae8a35139639f2111c2711b1a026411141e98aa634847944077810e05dc03b4185810e07440254105975e174c57d40ed8a0602bc0258495119e20fc462886d010e1a6415685570136525c17e80ed0232552c10593f712c6243c135810521960d7c52a81bb13ce0e2421483a507da000a082c55702ce1a12076c5030aae525c04d8495119e20fc46288790d324fcc0cb93cf02b6058c001818501da04140dd925d03d24e3424e89b4830b058c0b3809b0d3252d41de8184837706ec167810506e23422156c5030a4a02bc0258495118a552c108838d010d09c61388674854f14e405142998aa65892043c177010d07b62968002814f1a4497582fd0aa205e492e849d014e10ac0f64297898200ec28b853b03790a5601d8dc6831333a464b8d1b031236f2148c1ad14aa35fa143c48b279109960e4825983a235aa0e4c0ab03920a0c2848d7b048f222c01d8d7d1aee22e20e4c0ab06964bac123840b1ac234241b086bf1aee2b1c0e48169049b04c42928ef0848f35846bd8495050600ec4618d7d1aee1e0486891f12746000a11ec35d1e85086634b82fd043209bc3b1834b047d08d6005921501264972118cbeb024a306a10bc21714ad08be3879146800b001416f4229800a4e52112c00506310876002846c841f00141704205800a1122100c0051ac507ee0028bf283f3001461141f5800a0eba0f8c005289107be002898083db00143c541eb800a4a6a0edc00517e9072e00291c0838f00144af41bf800a4b220d8c00513dd06be0028e628357001460441a3800a3a4a0cfc00510b9066e002894e832300146b2418f800a24920c3c0051d1505b6002862082af00141004155800a2f820a9c0051a9105460028326829f001476d414b800a08920a4c005178105160028cb48287001463f413f800a320a09ec00516a104de002944a826b0014576411d800a551208bc00521d1044e0028490822300149ba410f800a4ff2082c005263d040e002910881fb00142c640f7800a165207ac0050ead03ce00286f481df3b4c8c381a281cf00143c0875681bf1a4c975827324ba28049e340a1902a3052046c0170bd63cc4a0485b90b6a4c6a03fc0470e4a018c10585150e4a0f5c99f952b2a1a332c0918aaa80c7018c023801d0e4a005c34a83c90aa62e24a0e807f0b42448426b833b039a197c689940880ff00141e48f7f0b6e197c03f8d0f21c20a6203fc3c90a020282034c00528ea087432f81fb1801018e00e8725072e007402383c9120603ec0b4869518ba45bc04690f2808f01a400e804702d2009c00280e50aae018a034c0df0006007430583a50b6e364499581eb199601a400e932b0b6e364430583a501be000c0f580e711864344023807f1a6a358203fc7070d2a)))) (q (q (ReplayFast.packedGroup 6 0x82c139827d0cc60b3c14d826106e64004834401d8e4a00546dd804b191e230c86888cf0cb20044349801b02fe029419b81891f0e33b200dc0110d22004400a800700824bac17e834b04e602c404793bd06ba48540b38046801b001c00a8011001a00741a592eb00361a4c13980b1011e0d747609215008f003c988852903bd006e03b800d800e0054008868f148a08ac65b82cd1371001e008801b000e00340768046801b140c003801100361a4c01d8126800f012c035800d0a06027405780150e4a36ec4918006813b012c035800d0a06099a035c0110036134c03540478d26049a00dc0af002a0294025801b013a011c3208b572b56359a023c09d0036011a04ec01b0a0601de020801c803701dc052809d092a233c41f80a3002216dc00a8725003602acb2f8b308157029410688c510460c3c467883f024a043a04ec0110b6e0054392809d003600ea04ec09d002a029403b820d002216dc39295f1191e2ca446288230036453418740a3802a00441a580a500ee08342db8725013a006c1a74077802216dc00a80a50e4a50fc6218b0d0036082c8a882312525006e281865f1bf1005603b80150e4a0124008802d0146006a016c5bd060602e4064802c814700442de843104d215241a2927280370044055869101460054025801b001a0044281803b00061a4406d88c5119a21b443c88911b8e36941cf8d6a81570054025801b001a140c00885bd005e090c9b8863705e5028e2a7811080ef00442de82dd00ee528c00a804b0036003421780a30786025c602946c8147004413980770e4a028c0a794b506f61e02051c0111672000c2de80150096006c006850311ea1a6c03b802f01464dc431b90531462156c6d240a38b7a0b0c12186b51ba901de4a8801080d7030c023401b85fa006a023c04b05e5006e008800b0b7a0c0c00d80b724b9006e008804700ee01ac2de814301aa1c8407984a704e6004403b85bd0606002c0678691000600ec24a88c321a2231443c80c3002a012c39293f90f02053c82985ff003501de2de830301720324136876680d7004402385bd012e035401d8143029201ac1398a351cf901ae00a804b0022025c00585bd06061254467883f118a208c04d82ef03aa1ecc1058119061e01dc6324047802a0106392806a802b0044020868f0b7a00541e69401009e23ec3478112805b09dc3b340158e4a004400a8041008e153c347944d03664bb42de802d00fe182c1e28c2100c607e203fc04725da51342de85e900fe0bfc5f484a1262501fe347944d0a9e011c976802d0e4216f4079806383b63a240df833e808f1c84347944d0b7a3a6c7bf81fd09463084120822880830044347944d002a06cc2de960f25dd00b630a82410d95008ea2682e6802b010403f40138a060e5a008c01100c61c941eb8023002200540098697005a082c44595f1199605a49b7402da28a011a009c02300220054009802d014601062da80408147011c654820b02c2222c1468602805b0044009816111161cf4013802d23da231441180dd1f6d00b6009873d005a110417b40419fde2ed40fb8b94802b008c0208169048e0044445801480830044009802d1116029464788c510461c94013816111161bdc02088b103e60a32020c8230e760412008c34b0e4a00b400980e500461e0402086970022028c0558160814706f42a480f4802301040098023005a1c941eb878101ca1254025828304ca1304008819b014648f45b540a38e8e1c94ada878101ca125446190d115b656ac5b093a32c62000a008cdd32b562d8c738801111c50106392801301460f5c02090d52b56009c586868b16c501060518c310026010407e80e5092a233444880d3000613d48df40a3911603f4629801302c214dc07280230e4a028a07ec01301ca125446288230e4a00b401180a50dee110408288b10a6e0584051d4cb0a060f2426187fb0e4612bc8b78c5d0345004e2a780230d2a04ec011869501fe0f0421080850a9e348407e83bf093e27dc0518013005a02943928495118a20441eb813f05aa2d1c24284a4827f1104626820d051d03fe01180fd027e03fcb35413f804603f4280802d0026028c2a78695014a1c9403f813f09860f141d2816b022205720b5d45d194a05ea0aec495118a21b400188e103ce307a09fc495119e20fc01180fd0a0200b400980a308821a54052947522de31746a8813f000606c414b8c1f021f597c68440fd8a0200b400980a30882029437b80fd0636231441188b1020b1b5c39e8c492aee3e5a07ec88b01fa231424a87270e1636a207ec74308822dac8ac8d7c8147008c051802d0e4a004c0b4888b16d60f5c3048d7c802704140ae810f0026000c07287250a0203f429d829709320f5a07ec88b21aa3a446294013821e004c01187250a0e130c1e683c501fa04140ae82e901ca029419f813102d62e8c02285df0cbe090448482008027008c00985e102ba039417e81428027057407280230e4a061402b801302ba008c4458725002e4cdc19f8f31087a02320c2c15d01ca0414011947522de31740bdcbe91aa2050a0aec02302ba14dc34a811082bb04140878023111602bc629849901fa081c2d04105804605740728023039202bc087888b050604145b18b610d3a22e2087c02302e605a4057810f0006140434a8551111647b4052817b0222) (q (ReplayFast.packedGroup 6 0x6c50a80719a0e06c411c8026803b006c0fc801d010602cc05e80bf0182341c11b81b1134100760fc80f5003a01e403e80c700e202043798201069200d41628b16810307e42c8800280fb001403e86ef0de21ba409b407d83f201f40fa823280fb007403c81f901ea01f400181b90b321dbc040834904363012040d13b14c901f600e807903f200143798349224a588413a89f303aa001c0ca84450be101e60fc821904ed00760fc80f5003600140138073003a08a411b8233091a22ca039ced706921bc49f5401d83f200140138071018e01cc0c9876f180a00d41a4801d040208cc33d84eb027901ce3c0806f83a6076200dc01b00dd01c6101822304650166650888f0be1006e00281c7004e006c09f81170ed21dac4dc8f3b068a016200dc1c701a61cfc00d809d07ae1ee40c24049800a012202cc71d00b200140e380271dae0204709867b0ee60d941a0874f01e610ac06782a90122042c0cb4059800a0d440248005038e009c99382790d62455438e836125ae0e6401385bd01764b8c2ab91f302a60f343cc860b2716209a00dc361000a071c013947700b24c9c38d91550d62006c96b8399191a0e3a00dcd7907ae001409f8007004e006c03880d304260a1489e9579008d01c6002813f004e16f400d873f2c9a155406e853901de046406a84af080e0c141a38ca1072604d202cc00500820f5ca3b836100b2004c00340598b92084c02c401bac9a1554054801b0466031c5bb8223184d01662aa80050e3a12bc281833d00f201c432b9022800b01641b080630cc601641a883630d32026c2ab814f0eca01f40548345068652d40028a5d262201ca03ec059029e1d943b58351034a155c04d836506c6018c0b480072196065c942818302c2029ca7d807c814f16bc39e80210afd01f60c185570136065c86586990522033c0299127282e40d4367934d1d9901ce097949280df02a40fc826080c701640b4827d02e6012c349895106c209cc1168dbb02fe19641a8831680b305a402c80970aa2341c039816302ce0d141a180f700961a4c112903900de0d7403e921524024d24985881d001e1c8402884d7014e055c031406f8d26341c264924f00dd03de0398059012e0d140b180f7099252d207bc66300e60d0c02c8097068a02a40b18d0706ba1c8c2a880970d32026ca5a800528322974097407380b214040398059012e341c2a88169000e1a6404d90cb01ee065ca5590f9292604641d28ca1171a107c60281a3277a098c0259377115621bc1f6809c84ef07d4001407384ee016602c80a90d32026c0cd8781278a1b34039405980b2034a13fd45b02f101660c180c9013a14e402c40738aae026c03980a921960d345438489019e08c411b406f80de283a137c26f213508de05481f9046d09de0a7809b0aae1a6405481972196166407b800302163d420eeca35219102ee06580bb018230ca082c105230d03a600b8f1e808714040218509023d010e08c8ceb0a120d2c0ee85510efe0cec1c380f501d20a7c021427184da44d42da817884df427c28d8fba83ef0944aa340ab83c202aa0aec1f703d902c6003821107ad02ae055815d016109b612380a484d3096485042678e460052132c1f503d909860fa81b30005005e1fb801684b30fec00b406580ca005a128c3fd002d091e32180168487192400b423d8806005a001c52f000508de2988002846714cc00142318852000a115c431000508a62198002844710d4001421b885a000a10cc5690005085e2b88002840f15d400142058ace000a0b7c16f0005080e25e8002840312fc00141f98a96000a0fbc547000507d625b8002839f2544a36408f839e086203ec07d011d05d6a51817483e71a5420441eb947207d20f4c1311415079e2e183b4835f2134001407b835e01ec758827f1d6901ee03d8c6283c3079c28081e083cf02742a180e483c3034c2a080e483bf1cdc7f341db846e005a0e4c71107c506f612b8ef2837704c410b8f1c8207040c10141b38ae6000a0d7d0131d520a0480c40b18156461c05841a58d3206ba0a0c02f01060264222803503d2041c0a041a3860a1532003c0071b8903be00380ee833f001c7f04189800e069202ec00700b906160038ae682fb001c24b417b800e0b6a0bcc0071b9905ae003857682bb001c5474143800e41f209fc007276504ee0039262824f001c596411f800e29a2089c007084904460038d3c821f001ca534105800e590207fc007282103f60038a4c81db001c69240e5800e2da206ec007186d036e0038c4e81a7001c6da40c9800e375a061c007196502c60038bfc815f001c5b640ab800e2fb2051c007163d02760038d7a80ef521408f817c80db001c1868ed11b8901ae00384928097001c6e84047800e33f2020c007189500ee34a83bb03c100765238002803712c4001401585fa03ca008c0e1056601b2006c54f03d5001e00680070a0600ea006c0ed000f001c008800d002a2d1400d8551148a27b449885b70d1e51341e0800902f2127c210925d0f32483c102401b8e4a001c0088015289a00342db868f033e0f0400483bf142a1e0200ac0150e4a006c00e865904920104174821f000e0044052819f070229aa020c015003609243928659003a029410f833b04a100760088273000e05cc00a80a50e4a36ec32c8c8f1196201c00e9487296a) (ReplayFast.packedGroup 6 0x4e3498273254a03440c3400f8036003c90a827300460d7433382fd277a1a4c009800514ba261c76081dd0455003e04c80050036008c01582fd277a09cc1ae8693047200b408a810d00a20df4007402d85fa4ef4139835d06be1a4c11c881d09f6003c06c80508057006c3498239004600ac17e93bd022a0c8c139809324ba037c21582870d0100ae1398005005e4f349e8402380560014009801b004609cc3498239000e00b43f7804f005e4f346028035277a073c0b781790b5a0f5c072804703920272016c02b000a006c8e980748057227c00d92e92429008e139802b0de2375492986930d06227c96081750046486490a40238d26008a015c2730d260d9c51a80b909920b3490a8681004710bc0a0401b802603fc087804b000e1be400281e104fa039407688bb0f2222b489e886f07ae046c0058143013a3a947698fcd01a608541d2808907521a6424f854f0cd21162009c00b013a006c01180ed000a039404792eb05fa096c2da86bf022206140e0824d0a9e004a00ec36d0382061200dc09d09820f5c00280e5028603b402395b301a6153c6ad87810027000c002800b001a047c09883d7030a078419f8df304aa1a1c07a85a51dca03940e080ec801b025c001c3d70016027400680090032009c3aa80030a76004c0c2400383ea081405480028027048c00c804b0e7a01ac12a400d80360f5c0728047001a03b4b1a8184801b004c3bf800d0039004e00d804700160f5c0a181e1003a00ac1a883d70036011c0058143013a0594009402ba30e1cec1a880c8803b006c023800b07ae050c0f08351021e041200dc34b07ae044c02080a501da083418788231072597a009c687027e16dc043822b01a2081c10b927525b204cc38f820e801714140168503226a004c0158183001600b446f87fa80271414009833b09be141400d805d005a002c26d84af09e6040a00dc02b00361a6426d814a80370074015400b80160d4428085050056060c0f083d70036123c01680130aa61a640c2811301ca011c06980c90062521417a873b010a20a48a5845f112203fc464822a805714142818013005a1984019401d8a0a0072005c5050016007601586990a02154c073400b8026141401680070016140419e81e5024e05ac7e5401b8026006c282833d005a002c2a9801d000e140c2808ec5024e01a47088fcb00560162034c33d000e3b143c08127032238447e58059827e01a200dc00b003a016434c844d00361fea02cc00b003a140c009806f0a021fec8e48f372326006c28281850aa606441bb80592775006e08c802d0a0a001c009813f06a2006c036873b0da626ec061406d83c201b2037c501003a10e422783a50a0a061400581e10aa600b42818013095e01c48d382ab00de1cec39f804702ba08cc0d9815b015e067c03b80c280e300740058439089e0e9401685050aa6004c257847f03da1cfc0378187055501be0f08007027e01a4887400b8a0a00b4005401d8a0a00b400e80b10149007601685030a0a0072036c13f01de0f5a034c1e1030a1be446d80ab1122084c648858b01450166282802d18a9014e7e490c30a364302026cf3f00930944799402da796141428180130d2a0f24016804906760232024c02d0792140ca4d850504e100b6024802d2242141428184af039a197a016c5050092014c28184af030604a401640498a06141463e4031808e034c4b380e4803f461c023401b81b61cec05540138a0a0d2c00d81d1002614040188053009a04ac281812703ca0f3c305801f0aa61a5414c8d87293e4a3405c80f1217a012400b8fdf1d461e8c020404980f60102018d3cb0035004e00d93cb00361c8c2578013021200c42da88ec80630a2c009402d80d203ea009c01b025a0744257826706c2341c009401d8cc240ba00dc50503a2001c257804106c2032439d855307ae2ee400581e08033002c347800987ae00b40d885570062056c0048019013a007400d807301920ecc02380d326f6465440d402d81da0f5c0398019008e0bd47ed83b280330bf400c8005003601c4005802d00d616dc063855700b206aa016c009013a1bec00e853b0e7e00141a580ed0276431a00cc02d05fa051400c402d82ce056c004809d000a006c038801d001616ac2da85b71aa2012c035811110fa107c0f9401982c6056c004809d0df6007439f8005003601c40058ed106961e0400c806b00fa107c1ae80c518ea0e9467d4019800a006c038800b06963b443c0834506ba05dc46b879903e201fc10440138de20062004c00b000a006c03880490362009c2db83c900263644004916f005a01bc45e946680934b9c00d945480170124002834b001636ec32c803386760622005c06d000a0d2c2ab81ff0062317c0cd877900e20614013802d001601bc19d821f006600e2036c06d0362012203ec53b21cd01b63a680050d2201b203cc2c702f101ce0028040803b02a400e403180360d2c002802700e6031c03880790102052c0c9876f0016092c04181bf0016061495180310dd2002426f85151d9610646dd93ba8063061495186cf001605e404880f3006204a42db89ff00fa0f942c34091903a00d40f783950011020e002801b00e21bcc3788c050012079c1dd83b90f7d0206002842b004d01f664c80010c0254747bb407980360014013807300e201bc0ca8091000a))) (q (q (ReplayFast.packedGroup 6 0x41ca0b801d803a00f40524093873a0e6c13380528123006c0288019010e02360cd9222803308f400c4087a16609448534035a956087401a4023a452006a003c023000d000e5ac8002810b05c4001408380463342040c023033101fe01182d080fb008c15a407b80463b1203cc0230c4901de0118a5c80eb008c5404073804629ba038c02324a901be0118b0680db008c404406b804627c2034c0230545018e01194fa80bf1c64001405d8046342202dc02303c901660118ab480af193c001405580460ba2029c0230669014639b8002809b1ccc001403b80461152010c0050006008401d40498bd230ba010c021047a3caa010c6370092053478c8021009a015c77e825d01490136005929080433cfc0108f0904ae0292010c023000a01442da8f3f00420ba4026869719ae13a40fe91f509e205240f540518006142c0118f3f009a08f47958a5d2561013e00185130485010e011823a807b093c12e905880770a8479f40398046319a016c023047e05fa00dc0030a16006a012c5130005006e01180030036009428481e4804b008c00d80a50072428412f825720ee47dc000401b805a006c0128f22805b006c01793f3005900e600187330071006e01d90a1003600f42728043047a422a021d2c7149e04240e6403d800600ec850801b09d246ec38b87390e9e08f4132908b020209ba01dc0030e66002c0988039805e053c016403387de002ca55401ba126006c3ae92c7149e000c39885df027900be002803c805b008c15a91b48057000c0ed873703be005c7f24029800602942858050801f008c292800e8047000c28580290006008c019802f00161df4292802b1ab600ec7fe80d08057000c017802d001600cc01c8525004602941998097138a03440b28ce3155633b4121802a805b0294019822114cd008e0018033014a00e4199802f0016008c014802d161a2ca41068a67024202d2016c003014a00e4199802f268e1e4c17a820d17f500a600580510149008e00580a500a2002c01980290a4a00bc016830f105221cc4b98695004500b600183a5005200e439b820b0be500a6052802f005200b411e80030072087c005803302621cdc0178e271e02010ca6c815f14b100b60018039043e002c019813106661cdc017804f00a625b40168f0101c653641e88a58805b000c01c800b006604c405283330a4a00b412f91f51de9014e00580330262149477c404f800600cc01c8333005e071402793731005008e0688022809f00bc00580a08077000c01c87370efa1f3c07c4039800600e401d8033001604c43be87170a12142c04a87391ac201541108af303863b9488c80590066002c098804f00a501660018033001604c40e18ee506a207a401783eb05421a1c0d681ca80ab00ec005804f014a2b0c1a583a1154100ee001850b014a00cc01d802f024a2a7201dc0030efa1c5c39c85090066002c098804f005e088401d82a106960924000824f04a606a47898793228603a201dc0030066002c098804f0efa1c5c39c827b00763c74272930f220a033477b81fb07c1014e13d803b261e06ea027c003009e40ac02985091b49014e0018053001600cc2928131014a40ac329802f0422022477b8c2f1e39014e001800b014a194c028404f80060294a5286372056194c0058039009e01461108ac6809f002c2be8161005e011c025c22115bd011e044840c8073002c0198524803f087c01c801f0e0901062848002807f00f454d403b84b23c7a01ac055250100ce00185090efa066a018c23d08a500be001803f153500b612e81bc8057000c0b9800b02621cdc19981c30afa17240158eef1d820dfc8b3927f1d9e016a015c0030e6e3c04015821101ad00ae00187371dde0dfca3c402580161492011d1630005007e0da855b16f10076817823d2051006600b90ba8027004c00c81b7047a42b428d8fc0803306dc11e90b08027245413d8052801f079422a8f60801b416412c9056800f00040128bc924aa006a002c50b0007002c00180190191000e39d809d0df600340b0800701a620cc3ac80030046011c002855b2bd900163ac80030046011c0068161013a1bec003873b0e9220ac00280fd0026082c1eb811f28c5003600683d7000600140f08007028658dc00781a502f605f41678085242a0d84025873d003d001600280028013107c655822a800f002400e802b000e1a2404e813f01120f5c031802301ca4dcc0234009803a00ac003868900961a1c1eb809d027e0224016800901c900b63dd879280470d2c007401d8056001c00e809d008e029401180c907ae011c38780a5005604fc04e80070d12012c0c6882121a220b401684a9010e15643ad822f04fd00b605280470056001c0c6882910e6208417a870f013a1d1c3a087450dbe172c26881230309008e344804b0d0e06bc59083d7095201e200ec34b01da00ac04e80070e820f5c01180e50ba620e400e402b800600ac00c800e8057000c1a58097005647cc28a402b8d0e05e402380a502fe0cec05640238d0e002200cc0190eee017c001401980320d441ad401980320014013401b84a209a2009c00f0026032c05b8a148027003c00982e304d649f2009c00f0192004c00d80070d2e034401d8d5b030e0344155818b012605bc10080cf046208ca00dc3d7000a0394025873b0d12002c04e84d50149) (ReplayFast.packedGroup 5 0x29400c802500b600ec1b882cf1f49006e0178a6680133dfc59783a5001100661218046802f002c014400d800200340528005048e002c00c8017023214940528073004201e41108074802f0294123803f002e0e9448f804a802f17d40528247003634ac00b8033019a01dc1804017814a091c00e85fd0442005c3088ade803b40b41108466803300340528005048e002c10f8465185e005400c801b9e5e088456f8089158d00660a78524801b0294002869d001a0884572400d848e17d434d89b91e763a6c7bf9453008646ec60184390c020032008c361002100060288000802b48a400040138002010400992290335004e020805a8023014c000400f96ce5984551900703420042003c0070a4a09f409880a505ae010402d805500763b8a003c059000e001411040078082016c0988525007209f40358005000201740b0809f0fa6056409c80511dde014c0db823d03ee00c4009901d09ca0e4498d948100d90006000836100450006020800f000a0004011800700fe066c0268069002a090403880190dde006c27286c08037001c0008023002a01c4120832d033601a42ab807f1a52120492e823501d6209c0ca829d010a02a400f80348033155c0118267023a16f4037808d004d005600080070336013401180152b1e099c27885bd0c5d001e0118001000e12e400c801b09e2563a00dc32902d9006600384e50971005601184e71d11001e026819a8003001c052802300be000427284f105fa063a000c00500360964005875d097223e4024901f003a093c02a802d0001001e05280050016008c03f846b00e2393c003837d002a2e8c17e9453048a05549d38d2b0056011400c8524800f0014005802300be13c427381fb00022e8c0038253009200f2015c0650442008c18881d717463d74a2981e3056e007423b8181005625b462340158046017c00a80232216511c744400f8016003a011c0610046010400280a50016155c043807108d601ec02b8091011b1a646b4405780ae02147678bc8810f021c02b8169011e01545e44087810e0234048c055044200d2047c08502d21e648f1408d80e6051c7a883932515021e53b821e80c3001405280230082066c124804d14d6001c5e4844b00ee0fba01ed075002e41ca011c00b004500d610f806100fa405a011c041001d008658d84cc803b115c83a4019811e009a009c00b0026008c00d80050042014401a80050036014400e8019010d007600d8053000a0144009802109ca00f400e8465282e042460e403d863a05b2009c04100460084046801b00420014020802301220144274809309ca0fbc0668151001646ec09882370026)) (q (ReplayFast.packedGroup 3 0x9a002c00302d2002c0178929000604c402d803b0a4a3bbc002831504da2b8a001c02f15be005c1ef80a5000601f403c804f002a066a001c00b005e2b7c54d8011002e2ba40068aab07be1cec34c82fd00060584007811908ca4fdc7ec8ed2801f1a6404d855727e601cc0cb80810106018c76083bd044e3bfa006c00b15be01645638173001a0464007801327e5003e0058adf00b22b1c9d88a8d00ce084c29f800e801b520c0458821104643444168839280a22dc61c836b06da003423c82b3034e03840ce80370d421aa200bc011005e2a6c00b801b0a8604945748adf0e76174c41c800b005e016400b81311536) (ReplayFast.packedGroup 0 0x201040058003002200bc5748ac715b6001454680070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42477 : (runProg 6 (evenMask 217) (s42477,get4 s42477 0) p42477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h76 h84 h90 h93 h94 h95 h102 h107 h108 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s42477 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,Z7481,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z4558,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1831 4),Z5239,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2632,Z6202,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3741,Z7713,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R Z4771 u76 76),Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R Z5392 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2769 u125 125),Z6893,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z3978 u76 76) u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1277 121),(R Z4920 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5508,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7093,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1650,(R (R Z5073 u84 84) u90 90),Z1650,Z1650⟩,⟨Z2458,Z5817,Z2458,Z2458⟩,⟨(R Z3315 u120 120),Z7265,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3563,(R Z7526 u28 28),(R u65 Z24 65)⟩,⟨(R Z913 u84 84),Z4642,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1893 u38 38),Z5285,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2655,Z6374,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z304 7),Z3784,(R Z7761 u28 28),(R u7 Z304 7)⟩,⟨Z1121,(R Z4803 u76 76),Z1121,Z1121⟩,⟨(R u102 Z2069 102),(R Z5408 u90 90),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2839,(R Z6936 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z453,(R Z4028 u76 76),Z453,Z453⟩,⟨(R u95 Z1372 95),(R Z4951 u90 90),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2319,Z5642,Z2319,Z2319⟩,⟨(R u121 Z3059 121),(R Z7131 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4244 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2497 108),Z5837,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3352,Z7301,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R Z7590 u28 28),(R u1 Z40 1)⟩,⟨Z958,(R (R Z4710 u56 56) u120 120),Z958,Z958⟩,⟨(R u102 Z1955 102),Z5302,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2675,Z6506,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z326 71),Z3854,Z7835,(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R Z4862 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z5465,Z2136,Z2136⟩,⟨(R Z2873 u120 120),Z7017,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z4083,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R u95 (R u93 Z1484 93) 95),(R (R Z5018 u56 56) u120 120),(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨(R u62 Z2364 62),(R (R Z5695 u56 56) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u62 Z3181 62),Z7170,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z770,(R (R (R Z4304 u56 56) u90 90) u120 120),Z770,Z770⟩,⟨(R u102 Z1750 102),(R Z5174 u84 84),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u121 Z2548 121),Z5858,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3390,Z7372,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3690,(R Z7645 u28 28),(R u4 Z156 4)⟩,⟨(R Z992 u28 28),(R Z4745 u76 76),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u102 Z1975 102),(R Z5344 u90 90),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6626,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),Z3879,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1208 u56 56),(R Z4893 u76 76),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2187,Z5490,Z2187,Z2187⟩,⟨(R u121 Z2949 121),Z7070,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4131 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u95 (R u93 Z1592 93) 95),(R (R Z5048 u56 56) u120 120),(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨(R Z2423 u43 43),(R (R Z5771 u56 56) u120 120),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨(R (R Z3235 u31 31) u64 64),Z7219,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R Z805 u76 76),Z4422,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1792,(R Z5198 u90 90),Z1792,Z1792⟩,⟨Z2590,Z6054,Z2590,Z2590⟩,⟨Z3451,Z7437,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,Z7496,(R u1 Z12 1)⟩,⟨Z859,(R (R Z4579 u56 56) u120 120),Z859,Z859⟩,⟨Z1845,Z5250,Z1845,Z1845⟩,⟨Z2639,Z6294,Z2639,Z2639⟩⟩,⟨⟨(R Z269 u38 38),Z3757,(R Z7741 u28 28),(R Z269 u38 38)⟩,⟨(R Z1097 u30 30),(R Z4778 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2021 71),(R Z5396 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2777 62),Z6898,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3988 u76 76) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z4931,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R (R Z5614 u56 56) u120 120),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u57 Z3020 57),Z7102,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z683,(R Z4191 u90 90),Z683,Z683⟩,⟨Z1659,(R (R Z5081 u84 84) u90 90),Z1659,Z1659⟩,⟨(R Z2478 u64 64),Z5822,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3321,Z7270,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3569,Z7541,(R u65 Z28 65)⟩,⟨Z917,(R (R Z4663 u56 56) u120 120),Z917,Z917⟩,⟨(R u102 Z1899 102),(R (R Z5289 u56 56) u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2659,Z6398,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z309 7),Z3803,Z7800,(R u7 Z309 7)⟩,⟨(R Z1127 u94 94),(R Z4809 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2089 57),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2848 u56 56),Z6952,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z473,(R (R (R Z4040 u56 56) u76 76) u120 120),Z473,Z473⟩,⟨(R u95 Z1378 95),(R (R Z4963 u56 56) u120 120),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2336,Z5652,Z2336,Z2336⟩,⟨(R (R Z3093 u28 28) u64 64),Z7145,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4266 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1720,(R Z5150 u84 84),Z1720,Z1720⟩,⟨Z2504,Z5842,Z2504,Z2504⟩,⟨Z3359,Z7325,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R Z7595 u28 28),(R u1 Z44 1)⟩,⟨(R Z968 u84 84),(R (R Z4722 u56 56) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u102 Z1960 102),Z5309,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2682,Z6530,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z330 71),Z3861,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z4866 u76 76),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2154,Z5469,Z2154,Z2154⟩,⟨Z2877,Z7045,Z2877,Z2877⟩⟩,⟨⟨(R u107 Z532 107),Z4096,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5032,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5703,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7182,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z777,Z4322,Z777,Z777⟩,⟨(R u102 Z1755 102),(R Z5179 u84 84),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2560,(R (R Z5863 u56 56) u120 120),Z2560,Z2560⟩,⟨Z3424,Z7390,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3696,(R Z7650 u28 28),(R u4 (R Z162 u3 3) 4)⟩,⟨(R Z1049 u29 29),(R Z4749 u76 76),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1984 7),(R Z5355 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2740,Z6666,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z363 71),Z3883,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z4902 u56 56) u76 76) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5494,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u121 Z2955 121),Z7075,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z632,(R Z4150 u84 84),Z632,Z632⟩,⟨Z1606,(R (R Z5054 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2429,Z5775,Z2429,Z2429⟩,⟨(R u95 Z3246 95),Z7225,(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4459 u56 56) u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u107 Z1799 107),(R Z5204 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2602,Z6074,Z2602,Z2602⟩,⟨Z3456,(R Z7447 u28 28),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3528,Z7504,(R u1 Z16 1)⟩,⟨Z879,Z4587,Z879,Z879⟩,⟨Z1850,Z5269,Z1850,Z1850⟩,⟨Z2644,(R Z6311 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u102 Z288 102),Z3762,(R Z7748 u28 28),(R u102 Z288 102)⟩,⟨Z1103,(R (R Z4784 u76 76) u90 90),Z1103,Z1103⟩,⟨Z2035,(R (R (R Z5400 u56 56) u90 90) u120 120),Z2035,Z2035⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6910,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4010 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,Z4936,Z1341,Z1341⟩,⟨(R u108 Z2282 108),(R (R Z5629 u56 56) u120 120),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u57 Z3033 57),Z7112,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4215,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1689 65),(R (R Z5086 u84 84) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2486 108),Z5827,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3327,Z7276,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z7566,(R u65 Z32 65)⟩,⟨Z926,(R (R Z4682 u56 56) u120 120),Z926,Z926⟩,⟨(R u102 Z1905 102),Z5293,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2663,Z6422,Z2663,Z2663⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3818,Z7809,(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1135 7),(R Z4832 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2862,Z6975,Z2862,Z2862⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4052 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1391,(R (R Z4988 u56 56) u120 120),Z1391,Z1391⟩,⟨(R Z2345 u125 125),(R (R Z5684 u56 56) u120 120),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u108 Z3105 108),Z7152,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4282 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1735 u38 38),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2518 57),Z5848,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3376,Z7337,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,Z7612,(R u65 Z68 65)⟩,⟨Z974,(R (R Z4727 u56 56) u120 120),Z974,Z974⟩,⟨(R u102 Z1965 102),(R Z5317 u90 90),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2695,(R Z6546 u28 28),Z2695,Z2695⟩⟩,⟨⟨Z334,Z3866,Z334,Z334⟩,⟨Z1183,(R Z4878 u76 76),Z1183,Z1183⟩,⟨Z2161,Z5481,Z2161,Z2161⟩,⟨(R u57 Z2941 57),Z7056,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z547,Z4114,Z547,Z547⟩,⟨(R u95 (R u93 Z1583 93) 95),Z5038,(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨(R u126 Z2390 126),Z5761,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3204 126),Z7195,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z783,Z4339,Z783,Z783⟩,⟨Z1762,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1762,Z1762⟩,⟨Z2576,(R (R Z5869 u56 56) u120 120),Z2576,Z2576⟩,⟨Z3430,(R Z7413 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3712,Z7668,(R u4 (R Z166 u3 3) 4)⟩,⟨Z1056,(R (R Z4755 u76 76) u84 84),Z1056,Z1056⟩,⟨(R u7 Z1992 7),(R Z5376 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2746,Z6884,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z370 71),(R Z3895 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4908 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5498,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u121 Z2962 121),Z7081,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z647,(R Z4160 u84 84),Z647,Z647⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5060 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),Z5779,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨(R u95 Z3257 95),Z7243,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u1 Z817 1),Z4490,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,Z5212,Z1818,Z1818⟩,⟨Z2611,(R Z6130 u28 28),Z2611,Z2611⟩,⟨Z3471,(R Z7452 u28 28),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,Z7515,(R u65 Z20 65)⟩,⟨Z897,Z4628,Z897,Z897⟩,⟨(R u108 Z1858 108),Z5273,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2648,Z6354,Z2648,Z2648⟩⟩,⟨⟨(R u102 Z292 102),Z3776,(R Z7753 u28 28),(R u102 Z292 102)⟩,⟨Z1112,(R (R Z4793 u76 76) u90 90),Z1112,Z1112⟩,⟨(R Z2055 u56 56),(R Z5404 u90 90),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6922 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z440,(R Z4019 u76 76),Z440,Z440⟩,⟨(R Z1365 u28 28),(R Z4945 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2297,Z5636,Z2297,Z2297⟩,⟨(R u121 Z3048 121),Z7123,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z704 u94 94),Z4227,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1698 65),(R (R (R Z5099 u56 56) u84 84) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2490,Z5833,Z2490,Z2490⟩,⟨Z3337,Z7290,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3615,Z7581,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z940 u3 3),(R (R Z4698 u56 56) u120 120),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u102 Z1951 102),Z5297,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2668,Z6450,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z321 71),Z3830,Z7824,(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R Z4845 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5446,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2866,(R Z6996 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z493,(R Z4060 u90 90),Z493,Z493⟩,⟨(R (R Z1443 u76 76) u90 90),Z5013,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 Z2351 62),Z5689,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3119,Z7158,Z3119,Z3119⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4294 u90 90),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u102 Z1743 102),(R Z5168 u84 84),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2541 121),Z5852,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3384,(R Z7356 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3663,Z7625,(R Z87 u68 68)⟩,⟨(R u4 Z982 4),(R Z4734 u76 76),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u102 Z1971 102),(R Z5323 u90 90),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6562 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),Z3875,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1196,(R Z4883 u76 76),Z1196,Z1196⟩,⟨Z2171,(R (R Z5485 u56 56) u120 120),Z2171,Z2171⟩,⟨(R u57 Z2945 57),Z7065,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4124 u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u95 Z1588 95),Z5043,(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨Z2401,(R (R Z5765 u56 56) u120 120),Z2401,Z2401⟩,⟨Z3211,Z7207,Z3211,Z3211⟩⟩,⟨⟨Z798,(R (R Z4359 u56 56) u120 120),Z798,Z798⟩,⟨(R Z1788 u3 3),(R (R (R Z5191 u56 56) u84 84) u120 120),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2584,(R Z5915 u28 28),Z2584,Z2584⟩,⟨Z3443,Z7421,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3735,(R Z7695 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1067 93),(R (R Z4762 u76 76) u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1997 7),(R Z5380 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2761,Z6888,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z392 1),Z3947,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),(R Z4915 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2232 107),Z5504,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7087,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z657,(R Z4167 u84 84),Z657,Z657⟩,⟨(R u95 Z1640 95),(R Z5066 u84 84),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u107 Z2444 107),Z5785,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨(R u126 Z3294 126),(R Z7252 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4503 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1824,Z5218,Z1824,Z1824⟩,⟨Z2620,Z6149,Z2620,Z2620⟩,⟨Z3495,Z7467,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,Z7490,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z4559,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u4 Z1834 4),Z5241,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2633,Z6206,Z2633,Z2633⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3750,Z7715,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z4774 u76 76),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z5393 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2770 u125 125),Z6894,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z3980 u76 76) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z4921 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5594,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7096,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1651,(R (R Z5075 u84 84) u90 90),Z1651,Z1651⟩,⟨Z2463,Z5819,Z2463,Z2463⟩,⟨Z3317,Z7266,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3564,(R Z7529 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4646,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1894 u38 38),Z5286,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2656,Z6390,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z305 7),Z3789,(R Z7766 u28 28),(R u7 Z305 7)⟩,⟨(R Z1123 u94 94),(R Z4805 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u102 Z2071 102),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2842,Z6938,Z2842,Z2842⟩⟩,⟨⟨Z456,(R Z4030 u76 76),Z456,Z456⟩,⟨(R u95 Z1373 95),Z4956,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2320,(R (R Z5647 u56 56) u120 120),Z2320,Z2320⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7132 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4250,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,(R Z5131 u84 84),Z1706,Z1706⟩,⟨(R u108 Z2498 108),Z5839,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3353,Z7314,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R Z7591 u28 28),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R (R Z4711 u56 56) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1956 102),(R (R Z5304 u56 56) u120 120),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2676,Z6510,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z327 71),Z3858,Z7846,(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R Z4863 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2141,Z5466,Z2141,Z2141⟩,⟨(R Z2874 u120 120),Z7020,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R (R Z517 u3 3) u43 43),Z4084,(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨(R u95 (R u93 Z1485 93) 95),Z5019,(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨(R u62 Z2367 62),Z5696,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u62 Z3182 62),Z7176,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z771,(R Z4306 u90 90),Z771,Z771⟩,⟨(R u102 Z1751 102),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u121 Z2550 121),Z5859,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3413,Z7375,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3691,(R Z7646 u28 28),(R u4 Z159 4)⟩,⟨Z1023,(R Z4746 u76 76),Z1023,Z1023⟩,⟨(R u102 Z1976 102),(R Z5345 u90 90),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2719,Z6634,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z343 7),Z3880,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,(R (R (R Z4895 u56 56) u76 76) u120 120),Z1210,Z1210⟩,⟨(R u108 (R u107 Z2216 107) 108),(R (R Z5491 u56 56) u120 120),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u121 Z2951 121),Z7071,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4138 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u95 (R u93 Z1594 93) 95),(R (R Z5051 u56 56) u120 120),(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨(R Z2426 u43 43),Z5772,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3243,Z7220,Z3243,Z3243⟩⟩,⟨⟨(R Z806 u76 76),Z4431,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1794,(R Z5200 u90 90),Z1794,Z1794⟩,⟨Z2596,Z6058,Z2596,Z2596⟩,⟨Z3452,Z7442,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3519,Z7499,(R u1 Z13 1)⟩,⟨Z864,(R (R Z4580 u56 56) u120 120),Z864,Z864⟩,⟨(R u108 Z1846 108),Z5251,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2640,Z6298,Z2640,Z2640⟩⟩,⟨⟨(R Z270 u38 38),Z3758,(R Z7743 u28 28),(R Z270 u38 38)⟩,⟨(R Z1098 u30 30),(R Z4780 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2022 71),(R Z5397 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2781 62),Z6899,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3990 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4933,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5615,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u57 Z3022 57),Z7104,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z689,Z4195,Z689,Z689⟩,⟨(R u1 Z1663 1),(R (R Z5082 u84 84) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u44 44) u64 64),Z5823,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3322,Z7272,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3570,Z7547,(R u65 Z29 65)⟩,⟨Z918,Z4667,Z918,Z918⟩,⟨(R u102 Z1900 102),Z5290,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2660,Z6406,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z314 7),Z3805,Z7801,(R u7 Z314 7)⟩,⟨(R Z1128 u94 94),(R (R (R Z4810 u56 56) u76 76) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2091 57),(R Z5413 u90 90),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2849 u56 56),(R Z6961 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z484,(R Z4042 u76 76),Z484,Z484⟩,⟨(R u95 Z1379 95),Z4965,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2339,Z5667,Z2339,Z2339⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7147,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4274 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,(R Z5151 u84 84),Z1726,Z1726⟩,⟨Z2507,Z5843,Z2507,Z2507⟩,⟨Z3372,Z7326,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R Z7596 u28 28),(R u1 Z45 1)⟩,⟨Z969,(R (R Z4723 u56 56) u120 120),Z969,Z969⟩,⟨(R u102 Z1961 102),(R (R Z5310 u56 56) u120 120),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2686,(R Z6538 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z331 71),Z3862,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R Z4867 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2157 u44 44),(R (R Z5470 u56 56) u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u57 Z2938 57),Z7046,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u107 Z535 107),Z4099,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u95 (R u93 Z1580 93) 95),(R (R Z5033 u56 56) u120 120),(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨(R u126 Z2384 126),Z5704,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3200 126),Z7183,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z778,Z4330,Z778,Z778⟩,⟨(R u102 Z1756 102),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2566,Z5865,Z2566,Z2566⟩,⟨Z3425,(R Z7401 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3707,(R Z7651 u28 28),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u93 Z1051 93),(R Z4750 u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1986 7),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2741,Z6682,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z364 71),Z3884,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4903 u76 76),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5495,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u121 Z2956 121),Z7077,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4151 u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z5055 u56 56) u120 120),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2430,(R (R Z5776 u56 56) u120 120),Z2430,Z2430⟩,⟨(R u95 Z3247 95),(R Z7238 u28 28),(R u95 Z3247 95),(R u95 Z3247 95)⟩⟩,⟨⟨(R Z810 u76 76),Z4467,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u107 Z1805 107),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2607,Z6094,Z2607,Z2607⟩,⟨Z3458,(R Z7448 u28 28),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3530,Z7505,(R u1 Z17 1)⟩,⟨Z882,Z4623,Z882,Z882⟩,⟨(R u108 Z1852 108),Z5270,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2645,Z6322,Z2645,Z2645⟩⟩,⟨⟨(R u102 Z289 102),Z3763,(R Z7749 u28 28),(R u102 Z289 102)⟩,⟨Z1105,(R (R Z4789 u76 76) u90 90),Z1105,Z1105⟩,⟨(R Z2052 u38 38),(R Z5401 u90 90),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z2807 126),Z6912,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4011 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z4937 u90 90),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u108 Z2285 108),Z5630,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u121 Z3045 121),(R Z7118 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z701 u94 94),Z4222,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1692 65),(R (R Z5087 u84 84) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2487 108),(R (R Z5829 u56 56) u120 120),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3328,Z7278,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3579,(R Z7568 u28 28),(R u65 Z33 65)⟩,⟨Z932,(R (R Z4683 u56 56) u120 120),Z932,Z932⟩,⟨Z1911,Z5294,Z1911,Z1911⟩,⟨Z2664,Z6426,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z318 71),Z3823,Z7810,(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R Z4834 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z5417 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2863,Z6976,Z2863,Z2863⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4055,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1427,Z4995,Z1427,Z1427⟩,⟨(R Z2346 u125 125),Z5685,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u108 Z3114 108),Z7153,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4283 u90 90),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R Z1738 u38 38),(R Z5155 u84 84),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u57 Z2521 57),Z5849,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3378,Z7346,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,Z7613,(R u65 Z69 65)⟩,⟨(R u4 Z976 4),(R (R Z4728 u56 56) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u102 Z1966 102),(R Z5319 u90 90),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2700,(R Z6550 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z3868,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1184,(R (R (R Z4880 u56 56) u76 76) u120 120),Z1184,Z1184⟩,⟨(R Z2162 u44 44),Z5482,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u57 Z2942 57),(R Z7058 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4116,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u95 Z1584 95),(R (R Z5039 u56 56) u120 120),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z5762,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨(R u126 Z3205 126),Z7197,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z787,Z4343,Z787,Z787⟩,⟨Z1765,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1765,Z1765⟩,⟨Z2579,(R (R Z5870 u56 56) u120 120),Z2579,Z2579⟩,⟨Z3433,Z7415,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z194,Z3713,(R Z7689 u28 28),Z194⟩,⟨(R u93 Z1058 93),(R (R Z4756 u76 76) u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1993 7),(R Z5377 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2755,Z6885,Z2755,Z2755⟩⟩,⟨⟨(R Z386 u68 68),(R Z3903 u84 84),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1235,(R Z4911 u84 84),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2225 107) 108),(R (R Z5500 u56 56) u120 120),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u121 Z2963 121),Z7082,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z652,(R Z4162 u84 84),Z652,Z652⟩,⟨(R u95 Z1637 95),(R Z5061 u84 84),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u107 Z2439 107),(R (R Z5780 u56 56) u120 120),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨(R Z3258 u125 125),Z7246,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u1 Z823 1),Z4494,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,Z5214,Z1819,Z1819⟩,⟨Z2612,(R Z6131 u28 28),Z2612,Z2612⟩,⟨Z3472,Z7461,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,Z7520,(R u65 Z21 65)⟩,⟨Z909,(R (R Z4638 u56 56) u120 120),Z909,Z909⟩,⟨(R u108 Z1861 108),(R (R Z5274 u56 56) u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2649,Z6358,Z2649,Z2649⟩⟩,⟨⟨(R u102 Z293 102),Z3778,(R Z7754 u28 28),(R u102 Z293 102)⟩,⟨Z1114,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z1114,Z1114⟩,⟨(R u102 Z2057 102),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z2825,Z6925,Z2825,Z2825⟩⟩,⟨⟨Z446,(R Z4022 u76 76),Z446,Z446⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z4946 u90 90),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2310,Z5638,Z2310,Z2310⟩,⟨(R u121 Z3055 121),Z7126,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z705,Z4231,Z705,Z705⟩,⟨(R u65 Z1700 65),(R Z5100 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2491 108),Z5834,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3339,Z7295,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3616,Z7583,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z942 u3 3),(R (R Z4699 u56 56) u120 120),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u102 Z1952 102),Z5299,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2669,Z6486,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z322 71),Z3833,Z7825,(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z4846 u56 56) u76 76) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5447,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z2868,(R Z6999 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z496,Z4071,Z496,Z496⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5014,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2354 62),(R (R Z5690 u56 56) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7160,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z758,(R Z4298 u90 90),Z758,Z758⟩,⟨(R u102 Z1744 102),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2542 121),(R (R Z5854 u56 56) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3385,(R Z7357 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3665,Z7632,(R u71 (R u65 Z125 65) 71)⟩,⟨Z983,(R (R Z4735 u76 76) u90 90),Z983,Z983⟩,⟨(R u102 Z1972 102),(R (R (R Z5324 u56 56) u90 90) u120 120),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6563 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z3876,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1203,(R (R (R Z4886 u56 56) u76 76) u120 120),Z1203,Z1203⟩,⟨(R u108 Z2173 108),Z5486,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u57 Z2946 57),Z7067,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,(R (R Z4126 u84 84) u90 90),Z599,Z599⟩,⟨(R u95 Z1589 95),(R (R Z5044 u56 56) u120 120),(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨Z2404,Z5766,Z2404,Z2404⟩,⟨(R Z3232 u64 64),Z7208,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z799,(R (R Z4360 u56 56) u120 120),Z799,Z799⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z5192 u84 84),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2585,Z6030,Z2585,Z2585⟩,⟨Z3445,(R Z7424 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3737,(R Z7696 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1072,(R (R Z4764 u76 76) u84 84),Z1072,Z1072⟩,⟨(R u71 Z2007 71),(R Z5381 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2764,Z6889,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z395 1),(R Z3974 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1251 57),(R Z4917 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u107 Z2233 107),Z5505,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7088,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z663,(R Z4170 u84 84),Z663,Z663⟩,⟨(R u95 Z1641 95),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u95 Z1641 95),(R u95 Z1641 95)⟩,⟨Z2451,(R (R Z5786 u56 56) u120 120),Z2451,Z2451⟩,⟨(R u126 Z3302 126),(R Z7254 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4504 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1825 4),(R (R Z5219 u56 56) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2623,Z6151,Z2623,Z2623⟩,⟨Z3498,Z7468,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3506,(R Z7491 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z4567,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1837 4),Z5243,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2634,Z6226,Z2634,Z2634⟩⟩,⟨⟨Z247,Z3754,Z7716,Z247⟩,⟨Z1088,(R Z4776 u76 76),Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2771 u125 125),Z6895,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3984 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z4927,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R (R Z5595 u56 56) u120 120),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3018,(R Z7097 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z679,(R Z4182 u84 84),Z679,Z679⟩,⟨Z1652,(R (R Z5078 u84 84) u90 90),Z1652,Z1652⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z5820 u56 56) u120 120),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3318,Z7267,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3566,(R Z7530 u28 28),(R u65 Z26 65)⟩,⟨(R Z915 u90 90),Z4647,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1897,Z5287,Z1897,Z1897⟩,⟨Z2657,Z6394,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z306 7),Z3799,(R Z7768 u28 28),(R u7 Z306 7)⟩,⟨(R Z1124 u94 94),(R Z4806 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2081 u120 120),(R Z5410 u90 90),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z2843,Z6939,Z2843,Z2843⟩⟩,⟨⟨Z459,(R (R (R Z4038 u56 56) u76 76) u120 120),Z459,Z459⟩,⟨Z1375,Z4958,Z1375,Z1375⟩,⟨Z2325,(R (R Z5650 u56 56) u120 120),Z2325,Z2325⟩,⟨Z3071,(R Z7134 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z720 7),(R Z4254 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1712,Z1712⟩,⟨(R u108 Z2499 108),(R (R Z5840 u56 56) u120 120),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3355,Z7320,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R Z7592 u28 28),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),Z4714,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1957 102),(R (R Z5307 u56 56) u120 120),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2680,Z6514,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z328 71),Z3859,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z4864 u76 76),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2143,Z5467,Z2143,Z2143⟩,⟨(R Z2875 u120 120),Z7040,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),Z4091,(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨(R u95 (R u93 Z1487 93) 95),Z5020,(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨(R u126 Z2377 126),(R (R Z5699 u56 56) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u62 Z3188 62),Z7180,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z772,(R Z4310 u90 90),Z772,Z772⟩,⟨Z1752,(R Z5176 u84 84),Z1752,Z1752⟩,⟨(R u121 Z2551 121),(R (R Z5860 u56 56) u120 120),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3415,Z7377,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3692,(R Z7647 u28 28),(R u4 Z160 4)⟩,⟨(R Z1044 u29 29),(R Z4747 u76 76),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1977,(R Z5346 u90 90),Z1977,Z1977⟩,⟨Z2731,Z6646,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z344 7),Z3881,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,(R (R (R Z4898 u56 56) u76 76) u120 120),Z1222,Z1222⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5492,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u121 Z2952 121),(R Z7072 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z629,(R Z4142 u84 84),Z629,Z629⟩,⟨(R u95 (R u93 Z1595 93) 95),Z5052,(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨(R Z2427 u43 43),Z5773,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨(R u95 Z3244 95),Z7222,(R u95 Z3244 95),(R u95 Z3244 95)⟩⟩,⟨⟨(R Z807 u76 76),Z4439,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u107 Z1796 107),(R Z5201 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2598,(R Z6062 u28 28),Z2598,Z2598⟩,⟨Z3454,(R Z7445 u28 28),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3521,Z7500,(R u1 Z14 1)⟩,⟨Z875,Z4582,Z875,Z875⟩,⟨Z1847,(R (R Z5255 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2642,(R Z6309 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u102 Z286 102),Z3759,(R Z7746 u28 28),(R u102 Z286 102)⟩,⟨(R Z1101 u30 30),(R (R (R Z4781 u56 56) u76 76) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2023 71),(R Z5398 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2790 62),Z6900,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3998 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1312 u28 28),(R (R Z4934 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 Z2279 108),Z5625,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u57 Z3029 57),Z7105,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z691,Z4207,Z691,Z691⟩,⟨(R u1 Z1666 1),(R (R Z5084 u84 84) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2482,Z5824,Z2482,Z2482⟩,⟨Z3323,Z7273,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,Z7550,(R u65 Z30 65)⟩,⟨Z919,Z4671,Z919,Z919⟩,⟨(R u102 Z1902 102),Z5291,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2661,(R Z6410 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z315 7),Z3806,Z7803,(R u7 Z315 7)⟩,⟨Z1129,(R Z4812 u76 76),Z1129,Z1129⟩,⟨(R u57 Z2093 57),(R Z5414 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2850 u56 56),Z6964,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4046 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u95 Z1384 95),Z4979,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R Z2342 u125 125),(R (R Z5669 u56 56) u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7149,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4275 u90 90),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1732,(R Z5152 u84 84),Z1732,Z1732⟩,⟨(R u57 Z2509 57),(R (R Z5844 u56 56) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3373,Z7332,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,Z7605,(R u65 Z66 65)⟩,⟨Z971,(R (R Z4724 u56 56) u120 120),Z971,Z971⟩,⟨(R u102 Z1962 102),(R (R Z5311 u56 56) u120 120),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2691 u56 56),(R Z6542 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),Z3863,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z4876 u76 76),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R Z2159 u44 44),Z5471,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 Z2939 57),Z7048,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4111 u56 56) u120 120),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u95 (R u93 Z1581 93) 95),Z5034,(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨(R u126 Z2386 126),(R (R Z5705 u56 56) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3201 126),(R Z7192 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z779,Z4331,Z779,Z779⟩,⟨(R u102 Z1757 102),(R Z5181 u84 84),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2567,(R (R Z5866 u56 56) u120 120),Z2567,Z2567⟩,⟨Z3427,Z7404,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3708,Z7660,(R u4 (R Z164 u3 3) 4)⟩,⟨Z1053,(R (R Z4751 u76 76) u84 84),Z1053,Z1053⟩,⟨(R u7 Z1987 7),(R Z5362 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2744,Z6702,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z368 71),Z3885,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1232 u120 120),(R Z4904 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R Z5496 u56 56) u120 120),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u121 Z2957 121),Z7079,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4152 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5056,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u107 Z2433 107),Z5777,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3254,Z7240,Z3254,Z3254⟩⟩,⟨⟨Z811,Z4474,Z811,Z811⟩,⟨(R u107 Z1808 107),(R Z5206 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2608,Z6111,Z2608,Z2608⟩,⟨Z3469,(R Z7450 u28 28),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3531,Z7506,(R (R u1 Z18 1) u3 3)⟩,⟨Z884,Z4626,Z884,Z884⟩,⟨(R u108 Z1855 108),Z5271,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2646,Z6342,Z2646,Z2646⟩⟩,⟨⟨Z290,Z3764,(R Z7751 u28 28),Z290⟩,⟨Z1108,(R (R Z4791 u76 76) u90 90),Z1108,Z1108⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5402 u90 90),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6918,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4012 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z4942 u90 90),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5632,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R u121 Z3046 121),Z7121,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z702 u94 94),Z4223,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),(R Z5092 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2488,Z5830,Z2488,Z2488⟩,⟨Z3331,Z7284,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7571,(R u65 Z34 65)⟩,⟨Z935,(R (R Z4684 u56 56) u120 120),Z935,Z935⟩,⟨Z1914,(R (R Z5295 u56 56) u120 120),Z1914,Z1914⟩,⟨Z2665,Z6430,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z319 71),Z3824,Z7815,(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z5437,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2864,Z6985,Z2864,Z2864⟩⟩,⟨⟨(R Z491 u90 90),(R Z4058 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z4998,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2347 u125 125),Z5686,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u108 Z3116 108),Z7155,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4290 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1739 102),(R Z5156 u84 84),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2535 121),(R (R Z5850 u56 56) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3380,Z7347,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,Z7615,(R u65 Z70 65)⟩,⟨Z977,Z4730,Z977,Z977⟩,⟨(R u102 Z1968 102),(R Z5320 u90 90),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2706,(R Z6551 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u7 Z336 7),Z3873,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1187,(R Z4881 u76 76),Z1187,Z1187⟩,⟨(R u108 Z2164 108),Z5483,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z2943 57),Z7062,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4119,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u95 Z1585 95),Z5040,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R u126 Z2393 126),Z5763,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3207 126),Z7200,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z788,Z4347,Z788,Z788⟩,⟨Z1771,(R Z5188 u84 84),Z1771,Z1771⟩,⟨Z2581,Z5871,Z2581,Z2581⟩,⟨Z3437,Z7416,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3715,(R Z7690 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1060 93),(R (R Z4758 u76 76) u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1995 7),(R Z5378 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2757,Z6886,Z2757,Z2757⟩⟩,⟨⟨Z387,(R Z3911 u90 90),Z387,Z387⟩,⟨(R u57 Z1239 57),(R Z4913 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2226 107),Z5502,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7084,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z653,(R Z4163 u84 84),Z653,Z653⟩,⟨(R u95 Z1638 95),(R Z5063 u84 84),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u107 Z2440 107),Z5782,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨(R u126 Z3291 126),(R Z7249 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u1 Z825 1),Z4498,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1821,Z5215,Z1821,Z1821⟩,⟨Z2613,Z6138,Z2613,Z2613⟩,⟨Z3475,Z7463,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R Z7523 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4639 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1867 u68 68),Z5275,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2651,(R Z6362 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z294,Z3780,(R Z7757 u28 28),Z294⟩,⟨Z1115,(R (R Z4797 u76 76) u90 90),Z1115,Z1115⟩,⟨(R u102 Z2058 102),(R Z5406 u90 90),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2836,Z6926,Z2836,Z2836⟩⟩,⟨⟨Z450,(R Z4023 u76 76),Z450,Z450⟩,⟨Z1369,(R (R (R Z4949 u56 56) u90 90) u120 120),Z1369,Z1369⟩,⟨Z2316,Z5639,Z2316,Z2316⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7129 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4239,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R Z5120 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 Z2493 108),(R (R Z5835 u56 56) u120 120),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3341,(R Z7297 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3618,Z7586,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z943 u3 3),(R (R Z4700 u56 56) u120 120),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u102 Z1953 102),(R (R Z5300 u56 56) u120 120),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2670,(R Z6494 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z324 71),Z3835,Z7830,(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R Z4848 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),(R (R Z5451 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2869,Z7009,Z2869,Z2869⟩⟩,⟨⟨Z499,Z4072,Z499,Z499⟩,⟨(R (R Z1445 u76 76) u84 84),Z5015,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2358 62),Z5692,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7164,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z761,(R Z4300 u90 90),Z761,Z761⟩,⟨Z1746,(R Z5170 u84 84),Z1746,Z1746⟩,⟨(R u121 Z2544 121),Z5856,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3386,(R Z7360 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3670,(R Z7633 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u4 Z986 4),(R Z4736 u76 76),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u102 Z1973 102),(R Z5325 u90 90),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2716 u84 84),Z6602,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z3877,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z1205 u56 56),(R Z4890 u76 76),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 Z2175 108),Z5487,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u57 Z2947 57),Z7068,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4127 u84 84) u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u95 (R u93 Z1590 93) 95),Z5045,(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨Z2409,Z5767,Z2409,Z2409⟩,⟨(R (R Z3233 u31 31) u64 64),Z7210,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z800,Z4362,Z800,Z800⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z5193 u90 90),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2586,Z6046,Z2586,Z2586⟩,⟨Z3446,Z7427,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3738,Z7705,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z1076,Z1076⟩,⟨(R u71 Z2010 71),(R Z5390 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2766 u125 125),Z6890,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z396 1),(R Z3975 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u107 Z2234 107),(R (R Z5506 u56 56) u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7090,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4172 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u95 Z1642 95),(R Z5071 u84 84),(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨Z2454,(R (R Z5787 u56 56) u120 120),Z2454,Z2454⟩,⟨(R u126 Z3303 126),(R Z7255 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4506,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u4 Z1828 4),Z5220,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2625,Z6162,Z2625,Z2625⟩,⟨Z3500,Z7469,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3512,Z7494,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R Z4578 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1839 u44 44),(R (R Z5244 u56 56) u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2635,Z6266,Z2635,Z2635⟩⟩,⟨⟨Z268,Z3756,Z7725,Z268⟩,⟨Z1089,(R Z4777 u76 76),Z1089,Z1089⟩,⟨(R u71 Z2019 71),(R Z5395 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2772,Z6896,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3986 u76 76) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1296,Z4929,Z1296,Z1296⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5609,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u57 Z3019 57),Z7100,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z680,(R Z4188 u84 84),Z680,Z680⟩,⟨(R Z1658 u94 94),(R (R Z5080 u84 84) u90 90),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2477 u44 44) u64 64),Z5821,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3319,Z7269,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3568,Z7539,(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4662 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1898 102),Z5288,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2658,Z6395,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z308 7),Z3801,Z7798,(R u7 Z308 7)⟩,⟨(R Z1126 u94 94),(R Z4807 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,(R Z5411 u90 90),Z2083,Z2083⟩,⟨(R Z2847 u56 56),Z6947,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨Z462,(R (R (R Z4039 u56 56) u76 76) u120 120),Z462,Z462⟩,⟨Z1376,Z4960,Z1376,Z1376⟩,⟨Z2334,(R (R Z5651 u56 56) u120 120),Z2334,Z2334⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7135 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4263 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1714,(R Z5149 u84 84),Z1714,Z1714⟩,⟨Z2500,Z5841,Z2500,Z2500⟩,⟨Z3357,(R Z7322 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R Z7594 u28 28),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),Z4716,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1959 102),Z5308,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2681,Z6526,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z329 71),Z3860,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2145,Z5468,Z2145,Z2145⟩,⟨(R Z2876 u120 120),(R Z7043 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z4095,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R u93 Z1490 93),Z5029,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 Z2380 126),(R (R Z5702 u56 56) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u62 Z3191 62),Z7181,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z774,(R Z4311 u90 90),Z774,Z774⟩,⟨Z1754,(R Z5178 u84 84),Z1754,Z1754⟩,⟨Z2556,(R (R Z5861 u56 56) u120 120),Z2556,Z2556⟩,⟨Z3422,Z7378,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3694,(R Z7649 u28 28),(R u4 Z161 4)⟩,⟨Z1046,(R (R (R Z4748 u56 56) u76 76) u120 120),Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2735,Z6650,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z362 71),Z3882,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z4901 u56 56) u76 76) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5493,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u121 Z2953 121),Z7074,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4144 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u95 Z1604 95),Z5053,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u107 Z2428 107),Z5774,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3245,Z7224,Z3245,Z3245⟩⟩,⟨⟨Z808,(R (R Z4458 u56 56) u120 120),Z808,Z808⟩,⟨Z1797,(R Z5202 u90 90),Z1797,Z1797⟩,⟨Z2599,(R Z6063 u28 28),Z2599,Z2599⟩,⟨Z3455,(R Z7446 u28 28),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3524,(R Z7502 u28 28),(R u1 Z15 1)⟩,⟨Z877,Z4586,Z877,Z877⟩,⟨(R u108 Z1849 108),Z5257,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2643,(R Z6310 u28 28),Z2643,Z2643⟩⟩,⟨⟨Z287,Z3760,(R Z7747 u28 28),Z287⟩,⟨(R Z1102 u30 30),(R Z4782 u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2030,(R Z5399 u90 90),Z2030,Z2030⟩,⟨(R u126 Z2803 126),Z6909,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4002 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z4935,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 Z2280 108),Z5626,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u57 Z3031 57),(R Z7108 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z693,Z4208,Z693,Z693⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2485 108),(R (R Z5825 u56 56) u120 120),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3326,Z7275,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,Z7559,(R u65 Z31 65)⟩,⟨Z922,Z4679,Z922,Z922⟩,⟨(R u102 Z1903 102),Z5292,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2662,Z6418,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z316 7),Z3809,Z7806,(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R Z4831 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2851,(R Z6972 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R Z488 u76 76),(R Z4047 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u95 Z1386 95),Z4985,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R Z2344 u125 125),Z5680,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3102,Z7150,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z740 71),(R Z4276 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1734 u38 38),(R Z5153 u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2512 57),(R (R Z5847 u56 56) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3375,(R Z7333 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,Z7607,(R u65 Z67 65)⟩,⟨(R u4 Z973 4),(R (R Z4726 u56 56) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 Z1963 102),Z5312,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2694,(R Z6543 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z333 71),Z3864,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,(R Z4877 u76 76),Z1182,Z1182⟩,⟨(R Z2160 u44 44),Z5472,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u57 Z2940 57),Z7050,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4112 u56 56) u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u95 (R u93 Z1582 93) 95),Z5036,(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R (R Z5706 u56 56) u120 120),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨(R u126 Z3202 126),Z7194,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z780,Z4338,Z780,Z780⟩,⟨Z1758,(R Z5182 u84 84),Z1758,Z1758⟩,⟨Z2570,(R (R Z5867 u56 56) u120 120),Z2570,Z2570⟩,⟨Z3428,Z7412,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3710,Z7667,(R u4 (R Z165 u3 3) 4)⟩,⟨(R u93 Z1054 93),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1990 7),(R Z5374 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2745,Z6710,Z2745,Z2745⟩⟩,⟨⟨(R u71 Z369 71),Z3886,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z4905 u84 84) u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5497,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u121 Z2961 121),Z7080,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4159 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z5058 u84 84),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2435,Z5778,Z2435,Z2435⟩,⟨(R u95 Z3255 95),Z7241,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R u1 Z814 1),Z4486,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R Z5207 u90 90),Z1814,Z1814⟩,⟨Z2610,Z6118,Z2610,Z2610⟩,⟨Z3470,(R Z7451 u28 28),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3534,(R Z7512 u28 28),(R u65 Z19 65)⟩,⟨Z887,Z4627,Z887,Z887⟩,⟨Z1856,Z5272,Z1856,Z1856⟩,⟨Z2647,Z6350,Z2647,Z2647⟩⟩,⟨⟨(R u102 Z291 102),Z3775,(R Z7752 u28 28),(R u102 Z291 102)⟩,⟨Z1109,(R (R Z4792 u76 76) u90 90),Z1109,Z1109⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5403 u90 90),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u126 Z2816 126),Z6920,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z436,(R Z4018 u76 76),Z436,Z436⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z4944 u90 90),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2295,(R (R Z5635 u56 56) u120 120),Z2295,Z2295⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7122,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z703 u94 94),Z4226,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5096 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2489,(R (R Z5832 u56 56) u120 120),Z2489,Z2489⟩,⟨Z3333,Z7285,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R Z7578 u28 28),Z35⟩,⟨(R Z938 u3 3),Z4696,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1923,Z5296,Z1923,Z1923⟩,⟨Z2666,Z6442,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z320 71),Z3825,Z7820,(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z4842 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5440 u56 56) u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2865,(R Z6994 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4059 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z4999 u56 56) u120 120),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2348,Z5688,Z2348,Z2348⟩,⟨(R u108 Z3117 108),Z7156,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4291 u90 90),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1741,(R Z5165 u84 84),Z1741,Z1741⟩,⟨(R u121 Z2538 121),(R (R Z5851 u56 56) u120 120),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3382,(R Z7355 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,Z7616,(R u65 Z71 65)⟩,⟨(R u4 Z980 4),(R (R Z4733 u76 76) u84 84),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u102 Z1969 102),(R Z5321 u90 90),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2713 u120 120),(R Z6558 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z337 7),Z3874,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1193,(R Z4882 u76 76),Z1193,Z1193⟩,⟨(R u108 Z2166 108),Z5484,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z2944 57),Z7063,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4123 u84 84),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u95 Z1586 95),Z5042,(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z5764,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7205 u28 28),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨Z794,(R (R Z4358 u56 56) u120 120),Z794,Z794⟩,⟨(R (R Z1787 u3 3) u43 43),(R (R (R Z5190 u56 56) u84 84) u120 120),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2582,(R (R Z5872 u56 56) u120 120),Z2582,Z2582⟩,⟨Z3441,Z7418,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3733,(R Z7692 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1064 93),(R (R Z4761 u76 76) u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1996 7),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2758,Z6887,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z389 1),Z3927,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),(R Z4914 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2230 107),(R (R Z5503 u56 56) u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7085 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z654,(R Z4166 u84 84),Z654,Z654⟩,⟨(R u95 Z1639 95),(R Z5065 u84 84),(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨Z2441,(R (R Z5783 u56 56) u120 120),Z2441,Z2441⟩,⟨(R u126 Z3293 126),(R Z7250 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4502 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1822 4),Z5216,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2619,Z6142,Z2619,Z2619⟩,⟨Z3489,Z7466,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R Z7524 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4640 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,Z5276,Z1871,Z1871⟩,⟨Z2652,Z6370,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z302 7),Z3782,(R Z7760 u28 28),(R u7 Z302 7)⟩,⟨Z1118,(R (R Z4798 u76 76) u90 90),Z1118,Z1118⟩,⟨(R u102 Z2067 102),(R Z5407 u90 90),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2838,Z6934,Z2838,Z2838⟩⟩,⟨⟨Z452,(R Z4026 u76 76),Z452,Z452⟩,⟨Z1370,(R Z4950 u90 90),Z1370,Z1370⟩,⟨Z2318,(R (R Z5640 u56 56) u120 120),Z2318,Z2318⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7130 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4243 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R Z5121 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2495,(R (R Z5836 u56 56) u120 120),Z2495,Z2495⟩,⟨Z3351,Z7300,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3619,(R Z7589 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨Z954,Z4702,Z954,Z954⟩,⟨(R u102 Z1954 102),Z5301,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2674,Z6502,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z325 71),Z3837,Z7834,(R u71 Z325 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z4860 u76 76),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u121 Z2128 121),Z5453,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2872 u120 120),Z7011,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R Z514 u3 3),Z4082,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5017,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2360 62),Z5693,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7165,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z768,(R (R (R Z4303 u56 56) u90 90) u120 120),Z768,Z768⟩,⟨(R u102 Z1749 102),(R Z5172 u84 84),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u121 Z2547 121),(R (R Z5857 u56 56) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3388,Z7370,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3689,Z7636,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u4 Z989 4),(R Z4739 u76 76),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u102 Z1974 102),(R Z5326 u90 90),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6622,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z3878,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R Z1207 u56 56),(R (R (R Z4891 u56 56) u76 76) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 Z2177 108),Z5488,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z2948 57),Z7069,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z621,(R (R Z4128 u84 84) u90 90),Z621,Z621⟩,⟨(R u95 (R u93 Z1591 93) 95),Z5046,(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨Z2411,Z5768,Z2411,Z2411⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7217 u28 28),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z804,Z4366,Z804,Z804⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z5195 u90 90),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2589,Z6050,Z2589,Z2589⟩,⟨Z3449,Z7436,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3739,Z7707,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R (R Z4768 u76 76) u90 90),Z1077,Z1077⟩,⟨(R u71 Z2012 71),(R Z5391 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2767 u125 125),(R Z6891 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3976 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z4919 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2241 107),(R (R Z5507 u56 56) u120 120),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7092,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4176 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1649,(R Z5072 u84 84),Z1649,Z1649⟩,⟨Z2456,Z5788,Z2456,Z2456⟩,⟨(R u126 Z3306 126),(R Z7256 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z849 65),Z4510,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,Z5221,Z1830,Z1830⟩,⟨Z2629,(R Z6194 u28 28),Z2629,Z2629⟩,⟨Z3501,Z7472,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42477 ok42477)
