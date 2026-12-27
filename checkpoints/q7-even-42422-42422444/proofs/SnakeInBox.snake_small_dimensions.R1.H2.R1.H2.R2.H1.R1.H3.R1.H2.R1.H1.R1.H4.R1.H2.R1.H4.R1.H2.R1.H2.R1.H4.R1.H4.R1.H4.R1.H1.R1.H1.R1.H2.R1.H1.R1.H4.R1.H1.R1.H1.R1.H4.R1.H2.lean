import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s41917 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 8781587012478017601562) (lf 57349)) (node (lf 11476983971) (lf 1117009264881107028) (lf 11476983971) (lf 11476983971)) (node (lf 14564253893) (lf 1035944469373550650) (lf 14564253893) (lf 14564253893)) (node (lf 1044961022799544484) (lf 138001461329958) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 614411) (lf 3539301) (lf 1044931881713664038) (lf 614411)) (node (lf 90673421238059478307651620) (lf 136347495776263) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198023) (lf 9150666030031676768320) (lf 13893198023) (lf 13893198023)) (node (lf 7584211051) (lf 1130517869235929162) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013707411) (lf 123154362794024) (lf 15570813112) (lf 12013707411)) (node (lf 3959873587) (lf 1026943867054456872) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068487) (lf 8855464099248444571744) (lf 135804653068487) (lf 135804653068487)) (node (lf 1728691) (lf 7453205258689818394636) (lf 1728691) (lf 1728691))) (node (node (lf 50031738740763) (lf 100064887128118) (lf 1071984268622544976) (lf 50031738740763)) (node (lf 105015575691422) (lf 1026915280154820652) (lf 105015575691422) (lf 105015575691422)) (node (lf 6376087631) (lf 1130512368053829652) (lf 6376087631) (lf 6376087631)) (node (lf 3293443) (lf 8191147084731138834454) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597573) (lf 3260741) (lf 828759099197227040) (lf 1597573)) (node (lf 1026915284114751620) (lf 1117010364392734806) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564335753) (lf 1117012562409111610) (lf 14564335753) (lf 14564335753)) (node (lf 131407143526599) (lf 1130525563669954602) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253959) (lf 3408241) (lf 1044957170481479718) (lf 253959)) (node (lf 1062946280693858444) (lf 1080958476085461032) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174948497) (lf 9150593983432754987092) (lf 16174948497) (lf 16174948497)) (node (lf 1080995317645164718) (lf 828747002958528520) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14295408773) (lf 136348502523944) (lf 1071971072872398928) (lf 14295408773)) (node (lf 65424633159703) (lf 8264961094718503436332) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549304248956297302) (lf 1117024657037197418) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16712130791) (lf 936849886958714892) (lf 16712130791) (lf 16712130791))) (node (node (lf 4093812749) (lf 123154631229498) (lf 4093812749) (lf 4093812749)) (node (lf 869299194036617376) (lf 1116992771199549494) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1008928926440472734) (lf 1130522263792844822) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244303) (lf 7969876227838769135638) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 127556100816928) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 1026943869403299936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119860593516738) (lf 8043735284817523802176) (lf 119860593516738) (lf 119860593516738)) (node (lf 16712016103) (lf 12752191605) (lf 16712016103) (lf 16712016103))) (node (node (lf 1433759) (lf 3506553) (lf 7969930282029413957674) (lf 1433759)) (node (lf 16040452263) (lf 7114014760) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 8412724221582542372950) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057856721) (lf 104465953783816) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805764245) (lf 1008900883591462956) (lf 127557309022288) (lf 10805764245)) (node (lf 9076653869361651826838) (lf 8043645201829859950636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950553) (lf 999873891919446024) (lf 16711950553) (lf 16711950553)) (node (lf 1153058410315055288) (lf 7674521155976508391444) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14966595743) (lf 981890280943468608) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 963870382929657910) (lf 15235326147) (lf 15235326147)) (node (lf 123709890961569) (lf 999883787524096026) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490077) (lf 855771900465643546) (lf 3490077) (lf 3490077)))) (node (node (node (lf 581639) (lf 3440987) (lf 828759099465662500) (lf 581639)) (node (lf 90068884532267569981440010) (lf 1080989263955099748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495254455284170764) (lf 981890278997311552) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 1941613) (lf 138002669486160) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 3506559) (lf 7674737344151785357360) (lf 10805715085)) (node (lf 91882494649641645491191824) (lf 1035944469373550632) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48934106587159) (lf 8486511200076538052698) (lf 48934106587159) (lf 48934106587159)) (node (lf 974947) (lf 7453160222693544607756) (lf 974947) (lf 974947))) (node (node (lf 12416458889) (lf 864791188308672523) (lf 8191291226307494019142) (lf 12416458889)) (node (lf 1414163272302936090) (lf 8265105209906579554348) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 120410684874907) (lf 104463000838156) (lf 120410684874907) (lf 120410684874907)) (node (lf 25636552798) (lf 1044919786011836438) (lf 25636552798) (lf 25636552798))) (node (node (lf 15100813471) (lf 1116998268757737483) (lf 15100813471) (lf 15100813471)) (node (lf 125908377182341) (lf 1080963973644107830) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504023779) (lf 138004279853088) (lf 15504023779) (lf 15504023779)) (node (lf 3244331) (lf 104465953931290) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548869) (lf 3473723) (lf 6125057710773940551712) (lf 548869)) (node (lf 15235113123) (lf 981902375839809622) (lf 15235113123) (lf 15235113123)) (node (lf 15638077639) (lf 981902372551442490) (lf 15638077639) (lf 15638077639)) (node (lf 65428391780423) (lf 1130522264866586662) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1663115) (lf 3457383) (lf 909828290939273254) (lf 1663115)) (node (lf 90673421238059478307602444) (lf 1117024657037197323) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040714439) (lf 8486466160781729382484) (lf 16040714439) (lf 16040714439)) (node (lf 7584211023) (lf 1130534361910591562) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 125353654517800) (lf 127556503666756) (lf 14161207443)) (node (lf 1466515) (lf 1035953265466703912) (lf 1466515) (lf 1466515)) (node (lf 8191327264458147414166) (lf 9150621011627589025888) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958549) (lf 1044925282898968588) (lf 958549) (lf 958549))) (node (node (lf 981871590588432522) (lf 1116992771199516683) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926223011888) (lf 8855473077860397006892) (lf 175926223011888) (lf 175926223011888)) (node (lf 105784551419033653416149022) (lf 1130488178931875862) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3482023) (lf 891813891356016662) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 3260743) (lf 1044931881311010848) (lf 1204363)) (node (lf 56628540153895) (lf 1008926172627337306) (lf 56628540153895) (lf 56628540153895)) (node (lf 972891882010476680) (lf 1080987063388209210) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 135805189808295) (lf 138001058758704) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370723245044590002182) (lf 3359091) (lf 7231916403891613597738) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1026920777309929512) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 9150611997831264501844) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 828750301493461000) (lf 1974385) (lf 1974385))) (node (node (lf 47830836371475) (lf 819749699509993516) (lf 127558248497246) (lf 47830836371475)) (node (lf 105015777091735) (lf 864785690750566444) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272279) (lf 1130485978969063432) (lf 15101272279) (lf 15101272279)) (node (lf 16577781943) (lf 909831587729326092) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279055281267048460) (lf 9329000506) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 1153027619828400288) (lf 8265006136212335362102) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 53332690018337) (lf 1130491477735243802) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195157) (lf 7674755344256643710998) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000343173) (lf 3375445) (lf 7674755349754201849888) (lf 10000343173)) (node (lf 26940786647049) (lf 1035951068926492768) (lf 26940786647049) (lf 26940786647049)) (node (lf 119860392116362) (lf 954868681233039424) (lf 119860392116362) (lf 119860392116362)) (node (lf 16712081641) (lf 138002669437008) (lf 16712081641) (lf 16712081641))) (node (node (lf 1187857) (lf 3375485) (lf 891813893100847152) (lf 1187857)) (node (lf 35737416622125) (lf 963875879145439272) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308436063486623812) (lf 9150593984532266614870) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132506789224625) (lf 936849886690279432) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805764233) (lf 1035922479140667403) (lf 130857454518382) (lf 10805764233)) (node (lf 16711622839) (lf 864785693569187884) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 1130484879725854732) (lf 1794139) (lf 1794139)) (node (lf 892989) (lf 6125039689778361270292) (lf 892989) (lf 892989))) (node (node (lf 12819095703) (lf 1008911876090232843) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 8412697182392592056374) (lf 14161633475) (lf 14161633475)) (node (lf 9445746397716005191888) (lf 1130493677161185312) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3277089) (lf 828753601236353050) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3162463) (lf 882806693040783396) (lf 1630343)) (node (lf 95668988559498) (lf 1117018059967332363) (lf 95668988559498) (lf 95668988559498)) (node (lf 6376005711) (lf 8486511185782886891584) (lf 6376005711) (lf 6376005711)) (node (lf 7315742765) (lf 16846225598) (lf 7315742765) (lf 7315742765))) (node (node (lf 11879456905) (lf 94560953106439) (lf 8781541988576371720240) (lf 11879456905)) (node (lf 132503030849709) (lf 981902372551442472) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641470535) (lf 8486529214475047567450) (lf 52232641470535) (lf 52232641470535)) (node (lf 811059) (lf 6272586616372495335436) (lf 811059) (lf 811059))) (node (node (lf 828750302433935496) (lf 963870385144250422) (lf 8781623065464292442182) (lf 828750302433935496)) (node (lf 4094124077) (lf 9150548925446248644652) (lf 4094124077) (lf 4094124077)) (node (lf 9224362949183415074970) (lf 1130517865075179532) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17249018049) (lf 855771900197208086) (lf 17249018049) (lf 17249018049))) (node (node (lf 15101075617) (lf 1008922873824018516) (lf 15101075617) (lf 15101075617)) (node (lf 12027736546106338197510) (lf 963875879145439290) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007331) (lf 1130500274499485732) (lf 15504007331) (lf 15504007331)) (node (lf 3375405) (lf 999900282681540634) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286739) (lf 3375425) (lf 6494001599448057430048) (lf 286739)) (node (lf 10773096719422698307588) (lf 1026938371845161046) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15637995657) (lf 117654858416186) (lf 15637995657) (lf 15637995657)) (node (lf 13208400238163494748198) (lf 1071947978631921702) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 79174300680324) (lf 3441003) (lf 127555698212902) (lf 79174300680324)) (node (lf 130303739125925) (lf 864785690750451752) (lf 130303739125925) (lf 130303739125925)) (node (lf 7584096337) (lf 8412697198885266473044) (lf 7584096337) (lf 7584096337)) (node (lf 7449960527) (lf 1071971068376105040) (lf 7449960527) (lf 7449960527))) (node (node (lf 1220629) (lf 7113867271) (lf 999907981276201030) (lf 1220629)) (node (lf 12013838485) (lf 1080990361923141672) (lf 12013838485) (lf 12013838485)) (node (lf 9076798001593970114710) (lf 8855473108646722584676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 7231889365801174908940) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214813717) (lf 105562444922938) (lf 2214813717) (lf 2214813717)) (node (lf 106115691389105) (lf 9150666019036560490540) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025162959) (lf 1130496975025029142) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178761) (lf 1071957876451164182) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3244363) (lf 936849888300892192) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 1035947770391609434) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1044953874766004360) (lf 1117018059967332410) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 9076843046387410583718) (lf 1130512369932877872) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433745) (lf 3506547) (lf 909828291207708714) (lf 1433745)) (node (lf 11879702699) (lf 1116992771199516712) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 1080980466318524500) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792662171696) (lf 6494001586253917896712) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 84023517546408279781031942) (lf 864785690750451723) (lf 972886383914582086) (lf 84023517546408279781031942)) (node (lf 105015642841239) (lf 1008900880973905964) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777879) (lf 1130496974085505032) (lf 1777879) (lf 1777879)) (node (lf 1693419988264583256) (lf 8781541968785162420236) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214846487) (lf 136347495383051) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 8265096208204882935862) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315872) (lf 1130500273828397082) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227927) (lf 8191327228716233981974) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 1044949473497317408) (lf 11074117765)) (node (lf 1333091880732491784) (lf 1080987064931844192) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436432397) (lf 8412679173491640680512) (lf 5436432397) (lf 5436432397)) (node (lf 61030076801067) (lf 15570763893) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 5435957261) (lf 3473789) (lf 999900284157935664) (lf 5435957261)) (node (lf 62125695672361) (lf 1035933474257109032) (lf 62125695672361) (lf 62125695672361)) (node (lf 117112149942421) (lf 9150611998930776129622) (lf 117112149942421) (lf 117112149942421)) (node (lf 8892402629997261095088) (lf 1071957875511640072) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14563860617) (lf 1080958476085461003) (lf 7969930296323065118788) (lf 14563860617)) (node (lf 1581241) (lf 8043735273822407524396) (lf 1581241) (lf 1581241)) (node (lf 1558297154224209946) (lf 1130491476795719692) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 2056413) (lf 7305703368091958116372) (lf 2056413) (lf 2056413))) (node (node (lf 1318945) (lf 1035933474257109003) (lf 1318945) (lf 1318945)) (node (lf 6778691653) (lf 8412724203990356328502) (lf 6778691653) (lf 6778691653)) (node (lf 9445746397715736690848) (lf 1130500274231050272) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3227943) (lf 7969759136447480545306) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740061023700435124228) (lf 3440993) (lf 1044949473765752868) (lf 9740061023700435124228)) (node (lf 26941055131661) (lf 1080990363466727526) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1026926275271098432) (lf 7449731147) (lf 7449731147)) (node (lf 893029) (lf 936857581996605510) (lf 893029) (lf 893029))) (node (node (lf 14027202705) (lf 100064886702120) (lf 8781623053369664536624) (lf 14027202705)) (node (lf 132503030833297) (lf 1080981565829988392) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215151126) (lf 1035947768177016922) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023651) (lf 7453178237092054122508) (lf 2023651) (lf 2023651))) (node (node (lf 972878685320429704) (lf 1008906378532012043) (lf 1044949476315889738) (lf 972878685320429704)) (node (lf 499757) (lf 981879283881033772) (lf 499757) (lf 499757)) (node (lf 15101305045) (lf 1130534357749841932) (lf 15101305045) (lf 15101305045)) (node (lf 3162371) (lf 1044923084546768918) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 1035944471588290644) (lf 2617548835) (lf 2617548835)) (node (lf 14430036163) (lf 1035933474257109050) (lf 14430036163) (lf 14430036163)) (node (lf 13134604257418382426148) (lf 1130514568150859812) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522861) (lf 7674728324857902694426) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 7674593220167616217120) (lf 1106053)) (node (lf 11611185285) (lf 117656804737110) (lf 11611185285) (lf 11611185285)) (node (lf 15638143173) (lf 1026940568519524410) (lf 15638143173) (lf 15638143173)) (node (lf 131407277777095) (lf 138001461362730) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 139275) (lf 3285391) (lf 127556100866086) (lf 139275)) (node (lf 792728653582860428) (lf 1008900880973791272) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16174948559) (lf 8412724220483030745172) (lf 16174948559) (lf 16174948559)) (node (lf 132507192058063) (lf 1130534363252768862) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1220755) (lf 131950455947304) (lf 127556906319946) (lf 1220755)) (node (lf 11946721428) (lf 1117024657037197352) (lf 11946721428) (lf 11946721428)) (node (lf 66526963769431) (lf 9150666049822886068324) (lf 66526963769431) (lf 66526963769431)) (node (lf 974903) (lf 828759097855049740) (lf 974903) (lf 974903))) (node (node (lf 4093861901) (lf 117653516009483) (lf 4093861901) (lf 4093861901)) (node (lf 141300197744801) (lf 1026920777309962294) (lf 141300197744801) (lf 141300197744801)) (node (lf 1008928926708973774) (lf 1130511268676403222) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293449) (lf 127556100734998) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3391821) (lf 1071957877122252832) (lf 872488965)) (node (lf 819750800901554310) (lf 1080983764853276683) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7181393995) (lf 131948912394298) (lf 7181393995) (lf 7181393995)) (node (lf 136904835916005) (lf 999895882152001584) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695883) (lf 3408249) (lf 7305793452179133595690) (lf 1695883)) (node (lf 11745452199) (lf 119852807700520) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 8412697199984778100822) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074449) (lf 8781397851398063046664) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429905047) (lf 963864884028997643) (lf 936859785918808138) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 1080958476085575724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272277) (lf 1130512367248523272) (lf 15101272277) (lf 15101272277)) (node (lf 136905775456473) (lf 8781587004781436207116) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6375596055) (lf 954868679756480523) (lf 6375596055) (lf 6375596055)) (node (lf 6644392003) (lf 8043744286519220420662) (lf 6644392003) (lf 6644392003)) (node (lf 123710025212065) (lf 1130512368456482842) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195163) (lf 1071984264730230806) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221798021) (lf 3277145) (lf 6494001601647080685604) (lf 13221798021)) (node (lf 58827831894059) (lf 1117015862219309152) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436383245) (lf 9150548936441364922432) (lf 5436383245) (lf 5436383245)) (node (lf 13355938164705535475754) (lf 138001864179780) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 3288604689) (lf 3383707) (lf 891817191635730480) (lf 3288604689)) (node (lf 62125695639569) (lf 963886874261880872) (lf 62125695639569) (lf 62125695639569)) (node (lf 972894631594852500) (lf 1080981565830152278) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 974965) (lf 1071984263790706696) (lf 974965) (lf 974965))) (node (node (lf 14563942549) (lf 1116987273641295883) (lf 7969903275824812474438) (lf 14563942549)) (node (lf 33539064422427) (lf 954857686116761644) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610379350171) (lf 792710508083281932) (lf 122610379350171) (lf 122610379350171)) (node (lf 140754267504860) (lf 1044949472692011028) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 6509830161) (lf 1080969472745799744) (lf 6509830161) (lf 6509830161)) (node (lf 125908377182403) (lf 1026920777712959542) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181475939) (lf 1130514567882424352) (lf 7181475939) (lf 7181475939)) (node (lf 3424553) (lf 7305703371390492999706) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1138699) (lf 3391845) (lf 1044928583178731558) (lf 1138699)) (node (lf 59926403964941) (lf 1117019159478976523) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448523) (lf 8855473088855513284672) (lf 14027448523) (lf 14027448523)) (node (lf 16175177901) (lf 127556637335622) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812111379) (lf 105557411561483) (lf 111063426596938) (lf 1812111379)) (node (lf 1080961229026328720) (lf 1035947767908483112) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441649815) (lf 1117012562409242714) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056403) (lf 6125039685380314759180) (lf 2056403) (lf 2056403))) (node (node (lf 3959644179) (lf 1026920779927552054) (lf 1044953874765119568) (lf 3959644179)) (node (lf 105565935550638) (lf 1008900881645305900) (lf 105565935550638) (lf 105565935550638)) (node (lf 6510338139) (lf 1130494775867523092) (lf 6510338139) (lf 6510338139)) (node (lf 3227907) (lf 828753600967917590) (lf 3227907) (lf 3227907))) (node (node (lf 11208532131) (lf 116557561544788) (lf 11208532131) (lf 11208532131)) (node (lf 15503909063) (lf 963886874261880890) (lf 15503909063) (lf 15503909063)) (node (lf 128108474179749) (lf 1130496976098770982) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326257) (lf 1044943975536443418) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 8191327230915257237530) (lf 90117)) (node (lf 12013854883) (lf 1117009263874179083) (lf 12013854883) (lf 12013854883)) (node (lf 15637995717) (lf 116555346772026) (lf 15637995717) (lf 15637995717)) (node (lf 1062975421309026468) (lf 1130512369261789222) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1155211) (lf 3359079) (lf 104465954029606) (lf 1155211)) (node (lf 90673421184014633310388236) (lf 136347495776267) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14966972619) (lf 8043744303011894837332) (lf 14966972619) (lf 14966972619)) (node (lf 7584211047) (lf 999910175803162698) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161191059) (lf 123151745089547) (lf 130854635896942) (lf 14161191059)) (node (lf 3959840787) (lf 1035951066443415592) (lf 3959840787) (lf 3959840787)) (node (lf 122609976533143) (lf 9150612004428334268512) (lf 122609976533143) (lf 122609976533143)) (node (lf 1126035161941164210) (lf 7674566187574735667212) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 85232590957989897410068490) (lf 1080963975187660854) (lf 8781650096957661364312) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 8855464070661142249516) (lf 1581121) (lf 1581121)) (node (lf 6376087583) (lf 1130514567077117972) (lf 6376087583) (lf 6376087583)) (node (lf 3318163) (lf 1044931880639922198) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 3162439) (lf 7231916398394055458848) (lf 1204359)) (node (lf 1368103) (lf 1117010363385823243) (lf 1368103) (lf 1368103)) (node (lf 15638077577) (lf 1026943867054456890) (lf 15638077577) (lf 15638077577)) (node (lf 127008828350631) (lf 138004279935018) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385055) (lf 3441009) (lf 1071984265803972646) (lf 385055)) (node (lf 1433647) (lf 1116987273641295912) (lf 1433647) (lf 1433647)) (node (lf 132506252353681) (lf 8486529211176512684116) (lf 132506252353681) (lf 132506252353681)) (node (lf 131957436039342) (lf 6051252706886319079432) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1745045) (lf 136347495235595) (lf 999917876880851032) (lf 1745045)) (node (lf 1396180759362289702) (lf 819749697295401004) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 123709622509781) (lf 137998776573974) (lf 123709622509781) (lf 123709622509781)) (node (lf 16712130775) (lf 972878683977744396) (lf 16712130775) (lf 16712130775))) (node (node (lf 1279039888104259596) (lf 125351036928011) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 1153027620231119024) (lf 7822284278442500816950) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1004422578034032798) (lf 1130525562327777302) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260687) (lf 8781532967083465801750) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 7453367399271520305184) (lf 2483134469)) (node (lf 26940786663461) (lf 1026943867054456843) (lf 26940786663461) (lf 26940786663461)) (node (lf 981897982089117834) (lf 8265096213702441074752) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803301) (lf 16845881528) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1695903) (lf 3539321) (lf 1044949474168406058) (lf 1695903)) (node (lf 16040583343) (lf 131948912001064) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 8486511197877514797142) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 882806691161735176) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10134659209) (lf 1008900880973791243) (lf 999917877283504216) (lf 10134659209)) (node (lf 9076653868811560468630) (lf 8265006130714777223212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843417) (lf 1130525561388253192) (lf 1843417) (lf 1843417)) (node (lf 1121531562716496056) (lf 8781325800401094754324) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10671579287) (lf 981890277923356683) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 8855401025763917086774) (lf 13624729795) (lf 13624729795)) (node (lf 123709890896033) (lf 1130525562596212762) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522845) (lf 7305631313796454940698) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122439) (lf 3473755) (lf 855780697229885476) (lf 1122439)) (node (lf 783720904639398026) (lf 1080989262411497483) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 8855419045659984740416) (lf 1695823) (lf 1695823)) (node (lf 7584194667) (lf 138003206357080) (lf 7584194667) (lf 7584194667))) (node (node (lf 11879456909) (lf 3539327) (lf 7969885249331675054128) (lf 11879456909)) (node (lf 91882494649641645491159056) (lf 116555346772008) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232775721031) (lf 1008926170412744794) (lf 52232775721031) (lf 52232775721031)) (node (lf 974931) (lf 7674521151578461880332) (lf 974931) (lf 974931))) (node (node (lf 14563942537) (lf 954863185621057590) (lf 1044949476047454278) (lf 14563942537)) (node (lf 11584825526706189451290) (lf 8412679162496524402732) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9224371956933029675210) (lf 138001461116940) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 25636487262) (lf 8781343815899115896854) (lf 25636487262) (lf 25636487262))) (node (node (lf 123708011454623) (lf 1116998270033264704) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026937276495052932) (lf 1116992771199942710) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369789635) (lf 1130534359092019232) (lf 15369789635) (lf 15369789635)) (node (lf 3260715) (lf 882806692369694746) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 286727) (lf 3506491) (lf 6493992592248802672672) (lf 286727)) (node (lf 8338730055520019054755) (lf 1008923973335646294) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027382921) (lf 1008923970718318650) (lf 14027382921) (lf 14027382921)) (node (lf 61029808136231) (lf 1130525563401519142) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 3539303) (lf 936849888703545382) (lf 1155085)) (node (lf 97318390292645) (lf 1117024658312331376) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 963886875604074580) (lf 16040845519) (lf 16040845519)) (node (lf 7584210991) (lf 999913474338046032) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 126452897726504) (lf 1071964475802632260) (lf 12013756563)) (node (lf 12282388643) (lf 1080989262411497512) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571222) (lf 1080987063388291168) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 828753600296828940) (lf 2023543) (lf 2023543))) (node (node (lf 119857371897994) (lf 1116992772475125814) (lf 119857371897994) (lf 119857371897994)) (node (lf 175926223011872) (lf 9150620983040286703660) (lf 175926223011872) (lf 175926223011872)) (node (lf 123710025195735) (lf 1130491477466808342) (lf 123710025195735) (lf 123710025195735)) (node (lf 3514795) (lf 936849887629803542) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3293511) (lf 8781442900588476366880) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 1026940568519524363) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1044949476048404616) (lf 1117015860944044090) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9076870068535266394310) (lf 104465416757296) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187979) (lf 3391859) (lf 1044931881982099498) (lf 1187979)) (node (lf 3154468903) (lf 1035927976698888232) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 1035944469642133588) (lf 6107603027) (lf 6107603027)) (node (lf 62129856946225) (lf 1044923083607244808) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10256632915856606773254) (lf 94561892663307) (lf 1071978769453793374) (lf 10256632915856606773254)) (node (lf 101717107859607) (lf 954857684640153644) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930391) (lf 1130488177992351752) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577650871) (lf 936853185493598220) (lf 16577650871) (lf 16577650871))) (node (node (lf 1279055281669701644) (lf 131948912001035) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 1597507) (lf 864791191127326774) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 1130493676758532122) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277077) (lf 7969903249436533407766) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 8781559994178788212768) (lf 11074084997)) (node (lf 10920688686960707141640) (lf 123154362876000) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 981897982089117834) (lf 8855392024062220468288) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117024664621465828) (lf 138003206307928) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1140957193) (lf 3391869) (lf 909828291610361904) (lf 1140957193)) (node (lf 35737416622121) (lf 981890277923356712) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308436063486623764) (lf 8486529212276024311894) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141303419117745) (lf 972878683709308936) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12416458903) (lf 1035922481624170540) (lf 7674737355146901635140) (lf 12416458903)) (node (lf 12953526455) (lf 8855301941074556616748) (lf 12953526455) (lf 12953526455)) (node (lf 52232909840411) (lf 1130485979237498892) (lf 52232909840411) (lf 52232909840411)) (node (lf 208914994790460) (lf 855771900062990356) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 14966579351) (lf 1026926277217255488) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 981884781439172662) (lf 15235375299) (lf 15235375299)) (node (lf 8302034753247350751392) (lf 1130494776672829472) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178789) (lf 828755800259641370) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3277151) (lf 936849888569327652) (lf 1122313)) (node (lf 1417261) (lf 1117018061242564708) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 1008911876761583680) (lf 7449747535) (lf 7449747535)) (node (lf 7584194661) (lf 138004682752110) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940553) (lf 94560953106443) (lf 7969930285327948841008) (lf 14026940553)) (node (lf 132504104607919) (lf 1008923970718318632) (lf 132504104607919) (lf 132504104607919)) (node (lf 65427317907527) (lf 1026940568922259546) (lf 65427317907527) (lf 65427317907527)) (node (lf 679987) (lf 828747003226963980) (lf 679987) (lf 679987))) (node (node (lf 972865490509791368) (lf 981884783385329718) (lf 8781650087062056714310) (lf 972865490509791368)) (node (lf 499771) (lf 8265123224305089069100) (lf 499771) (lf 499771)) (node (lf 9224371956382669815962) (lf 999876090942701580) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248952545) (lf 7674566193072293806102) (lf 17248952545) (lf 17248952545))) (node (node (lf 123708011454609) (lf 1008922874092453972) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736550504384708614) (lf 981890277923356730) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1035953273856082082) (lf 138001058660388) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391789) (lf 127555698114586) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548883) (lf 3408193) (lf 828753601639006240) (lf 548883)) (node (lf 11611185315) (lf 1026938372113596502) (lf 11611185315) (lf 11611185315)) (node (lf 14564335813) (lf 1080981565829988410) (lf 14564335813) (lf 14564335813)) (node (lf 131407277777123) (lf 1130534359494672422) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 774698310208405636) (lf 3457387) (lf 1071957877524906022) (lf 774698310208405636)) (node (lf 97318390243469) (lf 954857684640038952) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965201) (lf 8486484175180238897236) (lf 7583965201) (lf 7583965201)) (node (lf 7449960495) (lf 1130534362313244752) (lf 7449960495) (lf 7449960495))) (node (node (lf 5704425491) (lf 7113867275) (lf 127556637884486) (lf 5704425491)) (node (lf 12416491669) (lf 1117019159478976552) (lf 12416491669) (lf 12416491669)) (node (lf 1777753) (lf 9150621013826612281444) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 7305676342096147333132) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214813709) (lf 116557292929082) (lf 2214813709) (lf 2214813709)) (node (lf 106115691389089) (lf 864791188308705334) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025162911) (lf 1130500273559961622) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211529) (lf 936853186164686870) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3293515) (lf 972878685319921696) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 119853881704455) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 126450951569466) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 1130514568956166192) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695889) (lf 3539315) (lf 936849888971980842) (lf 1695889)) (node (lf 11879702695) (lf 105557411708968) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 1117009263874359380) (lf 14295916739) (lf 14295916739)) (node (lf 13577312605488510795824) (lf 828753600028393480) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14429642899) (lf 864785695783780396) (lf 999907981678854214) (lf 14429642899)) (node (lf 105015642742935) (lf 1026915279751823404) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885015) (lf 1130500272620437512) (lf 16711885015) (lf 16711885015)) (node (lf 206716307161204) (lf 7969930265536739541004) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6375612447) (lf 136348770959418) (lf 6375612447) (lf 6375612447)) (node (lf 5570617411) (lf 8412670160794827784246) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401457250336) (lf 138001058578458) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277079) (lf 1044953870872805398) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 8781587015776552484896) (lf 13221601413)) (node (lf 1400875) (lf 1080987063388209163) (lf 1400875) (lf 1400875)) (node (lf 5033730061) (lf 8486466149786613104704) (lf 5033730061) (lf 5033730061)) (node (lf 61030076604459) (lf 16846225592) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731785) (lf 3506557) (lf 127555698294832) (lf 2214731785)) (node (lf 62126769446957) (lf 105560230330408) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510330671253) (lf 1035945569153761366) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445818464107209818288) (lf 1044949471886704648) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14564139159) (lf 1080958477897957420) (lf 8781587035567761784900) (lf 14564139159)) (node (lf 16711688377) (lf 8265096202707324796972) (lf 16711688377) (lf 16711688377)) (node (lf 1558295504352788506) (lf 1130493675819008012) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2105581) (lf 104465953882132) (lf 2105581) (lf 2105581))) (node (node (lf 4362346527) (lf 105562176831552) (lf 4362346527) (lf 4362346527)) (node (lf 11953940565910645915652) (lf 8486511180285328752694) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9445746396616225063072) (lf 138001058627616) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3260711) (lf 8191120065332397817882) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1188972292932182022) (lf 3490145) (lf 1044957170347261988) (lf 1188972292932182022)) (node (lf 59926672416811) (lf 1080990361923141643) (lf 59926672416811) (lf 59926672416811)) (node (lf 6375989319) (lf 8855464081656258527296) (lf 6375989319) (lf 6375989319)) (node (lf 7315693613) (lf 1130517868967493702) (lf 7315693613) (lf 7315693613))) (node (node (lf 7674638256168252833928) (lf 9060171816) (lf 1071984266475061296) (lf 7674638256168252833928)) (node (lf 132504104607889) (lf 1117010363385823272) (lf 132504104607889) (lf 132504104607889)) (node (lf 103367511432038389123694614) (lf 8855473103149164445786) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023635) (lf 7674539165976971395084) (lf 2023635) (lf 2023635))) (node (node (lf 972878685320413320) (lf 1008906381418037302) (lf 8781587038866296668234) (lf 972878685320413320)) (node (lf 106115691372719) (lf 8855419034664868462636) (lf 106115691372719) (lf 106115691372719)) (node (lf 123160135155924) (lf 1130485979774369812) (lf 123160135155924) (lf 123160135155924)) (node (lf 3187075) (lf 8781370837496880168982) (lf 3187075) (lf 3187075))) (node (node (lf 2885984291) (lf 1035944469373550603) (lf 2885984291) (lf 2885984291)) (node (lf 15503777987) (lf 105560230330426) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076771388835266596) (lf 1130525563267301412) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178801) (lf 8781532969282489057306) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 7969741125347505913888) (lf 1138821)) (node (lf 15369347237) (lf 117654858416139) (lf 15369347237) (lf 15369347237)) (node (lf 14564237449) (lf 1035947767908483130) (lf 14564237449) (lf 14564237449)) (node (lf 131407277777063) (lf 1130512369530224682) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 253969) (lf 3309935) (lf 1071961176059789350) (lf 253969)) (node (lf 1062946280693907620) (lf 1026915279751708712) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353743) (lf 8486511196778003169364) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058031) (lf 138004683096174) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14295408787) (lf 131948911853579) (lf 972891881070067792) (lf 14295408787)) (node (lf 12349374612) (lf 819749694074175532) (lf 12349374612) (lf 12349374612)) (node (lf 66526963769429) (lf 1080990361923174502) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798679) (lf 7305703363693911605260) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214764557) (lf 119852807700491) (lf 2214764557) (lf 2214764557)) (node (lf 106115288670369) (lf 1035927976698921014) (lf 106115288670369) (lf 106115288670369)) (node (lf 8265145767599913156766) (lf 1130512368188047382) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326217) (lf 1071961174986047510) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3440973) (lf 936853186835775520) (lf 1409359877)) (node (lf 1035923583015338118) (lf 1117012563415990362) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979639883) (lf 136347495776314) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257893) (lf 1130525564072607792) (lf 15638257893) (lf 15638257893))) (node (node (lf 1302663) (lf 3424633) (lf 7674737340853250474026) (lf 1302663)) (node (lf 12819226795) (lf 123151745237032) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 8486484176279750525014) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074417) (lf 828755799051681800) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118208171532435) (lf 963864887586111532) (lf 972888582937837642) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 1116987273641410604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 1130514566271811592) (lf 16711885013) (lf 16711885013)) (node (lf 136904835801273) (lf 1044953870201716748) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805829787) (lf 954868683447631936) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 8265105215404137693238) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179345) (lf 1130514567479771162) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375389) (lf 6125039693076896153626) (lf 3375389) (lf 3375389)))) (node (node (node (lf 73735) (lf 3342681) (lf 828753601907441700) (lf 73735)) (node (lf 90067113590792198824411146) (lf 1035953265466703883) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7315431437) (lf 8265123235300205346880) (lf 7315431437) (lf 7315431437)) (node (lf 13355938164705535279146) (lf 138001998397510) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 5436088337) (lf 3408255) (lf 972881984928546864) (lf 5436088337)) (node (lf 62126769446929) (lf 981901273039798312) (lf 62126769446929) (lf 62126769446929)) (node (lf 990909030104334484) (lf 1117010363385987158) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 958563) (lf 855765302456254476) (lf 958563) (lf 958563))) (node (node (lf 12416360585) (lf 1116987274916986924) (lf 8191264204709729747014) (lf 12416360585)) (node (lf 32439015923739) (lf 8855392013067104190508) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066955) (lf 1130500272888872972) (lf 122610245066955) (lf 122610245066955)) (node (lf 7986864223) (lf 828747003898052630) (lf 7986864223) (lf 7986864223))) (node (node (lf 6510092321) (lf 1080969471201902603) (lf 6510092321) (lf 6510092321)) (node (lf 15369674949) (lf 8855464076158700388406) (lf 15369674949) (lf 15369674949)) (node (lf 6778806339) (lf 1130517866417356832) (lf 6778806339) (lf 6778806339)) (node (lf 3457321) (lf 7674638252865355120666) (lf 3457321) (lf 3457321)))) (node (node (node (lf 106507) (lf 3424613) (lf 828759099599880230) (lf 106507)) (node (lf 33538393350181) (lf 1117019160754192486) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027448519) (lf 9150620994035402981440) (lf 14027448519) (lf 14027448519)) (node (lf 15906676909) (lf 138004280164422) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 105562444922920) (lf 114361961480272) (lf 1812127763)) (node (lf 1080969475564880016) (lf 119853881704488) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122609976631495) (lf 9150666044325327929434) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 855771899526119436) (lf 2056371) (lf 2056371))) (node (node (lf 6107127827) (lf 1035927978913873974) (lf 8781623070961850581072) (lf 6107127827)) (node (lf 105565935550622) (lf 8855446056262632734764) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510338135) (lf 1130496974890811412) (lf 6510338135) (lf 6510338135)) (node (lf 3252619) (lf 855775198732140566) (lf 3252619) (lf 3252619))) (node (node (lf 11476967587) (lf 1080980467862077524) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 981901273039798330) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307497435301) (lf 1130500274633703462) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359031) (lf 8781541976481743814682) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 1044953871141240858) (lf 155653)) (node (lf 15235080355) (lf 1117009265149542484) (lf 15235080355) (lf 15235080355)) (node (lf 13356277897) (lf 1080980466318344250) (lf 13356277897) (lf 13356277897)) (node (lf 1062977070777794724) (lf 1130514568285077542) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1269899) (lf 3408231) (lf 882806693175001126) (lf 1269899)) (node (lf 90673421238059478307651596) (lf 136348770959466) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040714443) (lf 8265105231896812109908) (lf 16040714443) (lf 16040714443)) (node (lf 62129856897103) (lf 1130525565817438282) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10403111059) (lf 125353386082344) (lf 909834889216999492) (lf 10403111059)) (node (lf 1499315) (lf 1080987063388209192) (lf 1499315) (lf 1499315)) (node (lf 135804653068439) (lf 1035951066711900256) (lf 135804653068439) (lf 135804653068439)) (node (lf 991349) (lf 7969714092754625363980) (lf 991349) (lf 991349))) (node (node (lf 120407194820755) (lf 1080963975456096310) (lf 1071984269159415896) (lf 120407194820755)) (node (lf 35738221944865) (lf 9150611975841031946284) (lf 35738221944865) (lf 35738221944865)) (node (lf 6376054863) (lf 1130522263658627092) (lf 6376054863) (lf 6376054863)) (node (lf 3350935) (lf 8781442895090918227990) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3211591) (lf 7305703374689027883040) (lf 1335431)) (node (lf 30239321546787) (lf 1117010364661170262) (lf 30239321546787) (lf 30239321546787)) (node (lf 15638143113) (lf 1035951066443415610) (lf 15638143113) (lf 15638143113)) (node (lf 135805726941383) (lf 1130534359763107882) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647199) (lf 3457393) (lf 828759099868315690) (lf 647199)) (node (lf 3288719403) (lf 864791188308672552) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898670224) (lf 1026937270387376212) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1080995317645164718) (lf 6125039683181291503624) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14295408773) (lf 136348770959400) (lf 127557845844056) (lf 14295408773)) (node (lf 1396180759362289686) (lf 8855256905078282829868) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14564384981) (lf 16845881461) (lf 14564384981) (lf 14564384981)) (node (lf 16712130743) (lf 999900281742016524) (lf 16712130743) (lf 16712130743))) (node (node (lf 1279055281669750804) (lf 126450682773515) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 1153027620231119008) (lf 7896071254737473241142) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843297) (lf 138004279771158) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 1044943975268007958) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3260753) (lf 7674728328156437577760) (lf 4630683653)) (node (lf 22542605918217) (lf 1035951068658057312) (lf 22542605918217) (lf 22542605918217)) (node (lf 113263322349706) (lf 8412670166292385923136) (lf 113263322349706) (lf 113263322349706)) (node (lf 16175145189) (lf 138001998348358) (lf 16175145189) (lf 16175145189))) (node (node (lf 1695919) (lf 3187075) (lf 104465954111536) (lf 1695919)) (node (lf 8781505959783715651750) (lf 136347495383080) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 46734814781461) (lf 1008923971389489238) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057660081) (lf 891813890416492552) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416376981) (lf 1008900883859898412) (lf 127557845893208) (lf 12416376981)) (node (lf 12953526455) (lf 8412580083304722071596) (lf 12953526455) (lf 12953526455)) (node (lf 16711950553) (lf 138004279656456) (lf 16711950553) (lf 16711950553)) (node (lf 1153058409375531192) (lf 828747003763834900) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12819095707) (lf 981890281211904064) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 9150548930943806783542) (lf 14161600707) (lf 14161600707)) (node (lf 123709622460577) (lf 138004279803930) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178785) (lf 8191075029336124031002) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1237127) (lf 3490139) (lf 1044931881579446308) (lf 1237127)) (node (lf 95669055742090) (lf 1080989264223535204) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436465227) (lf 9150566950839874437184) (lf 5436465227) (lf 5436465227)) (node (lf 7315742821) (lf 122058542325854) (lf 7315742821) (lf 7315742821))) (node (node (lf 14026940557) (lf 100064886702087) (lf 8191246178216592326704) (lf 14026940557)) (node (lf 91882494649641645356941328) (lf 1080980466318344232) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 52232775720983) (lf 8855446081551400173658) (lf 52232775720983) (lf 52232775720983)) (node (lf 974899) (lf 1044917586317459468) (lf 974899) (lf 974899))) (node (node (lf 14564139169) (lf 954863185889493046) (lf 8781587036667273412678) (lf 14564139169)) (node (lf 1414162721943142426) (lf 8486466138791496826924) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224371956933029675162) (lf 1130512367516958732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018097) (lf 6125039690877872898070) (lf 17249018097) (lf 17249018097))) (node (node (lf 12953329809) (lf 963886877550231636) (lf 12953329809) (lf 12953329809)) (node (lf 1630279) (lf 9150666024534118629430) (lf 1630279) (lf 1630279)) (node (lf 15369789603) (lf 1130494776941264932) (lf 15369789603) (lf 15369789603)) (node (lf 3309867) (lf 909828290133966874) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 828752502127362080) (lf 155659)) (node (lf 1351717) (lf 1008923970718318603) (lf 1351717) (lf 1351717)) (node (lf 15638143175) (lf 1026938369496236090) (lf 15638143175) (lf 15638143175)) (node (lf 13208400242012121219142) (lf 127554489851942) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 368653) (lf 3359083) (lf 972878685722574886) (lf 368653)) (node (lf 97318390292621) (lf 819749693805658152) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297862) (lf 8855401042256591503444) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449960551) (lf 1130525566220091472) (lf 7449960551) (lf 7449960551))) (node (node (lf 14161240211) (lf 126450682626059) (lf 936857586492899398) (lf 14161240211)) (node (lf 12282388627) (lf 1117018059967332392) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 1117015860944126048) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 991351) (lf 855775198061051916) (lf 991351) (lf 991351))) (node (node (lf 119857170497674) (lf 105562176487482) (lf 119857170497674) (lf 119857170497674)) (node (lf 1441187618913386528) (lf 1080958476085968940) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123710025195727) (lf 1130493676490096662) (lf 123710025195727) (lf 123710025195727)) (node (lf 3547567) (lf 999900282413105174) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3342663) (lf 104465953980448) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 1035947770123173978) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044953874094915720) (lf 125351439925306) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 9076870068535266394278) (lf 138001461411888) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187975) (lf 3424627) (lf 104465954062378) (lf 1187975)) (node (lf 7449468971) (lf 100062672109608) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 8855473099850629562452) (lf 6107619411) (lf 6107619411)) (node (lf 62129856716849) (lf 828752500516749320) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256777031044682629126) (lf 94567328596012) (lf 130857454469230) (lf 10256777031044682629126)) (node (lf 135802102669479) (lf 963864884029112364) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272279) (lf 1130491476527284232) (lf 15101272279) (lf 15101272279)) (node (lf 1117028512710705334) (lf 7674737324360576057356) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1302559) (lf 131950724382778) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 9150449851752004452406) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 1130494776270176282) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162391) (lf 7969930271034297679894) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 7969930276531855818784) (lf 13221568645)) (node (lf 1333091880732508196) (lf 123152416636939) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5436432453) (lf 9150539929242110165056) (lf 5436432453) (lf 5436432453)) (node (lf 61030211084331) (lf 122058139672670) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 2214731789) (lf 3416479) (lf 936849889374634032) (lf 2214731789)) (node (lf 62126769446959) (lf 1008911876090232872) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308434414017740820) (lf 1026938369899003990) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445818464107210014928) (lf 999900281473581064) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14563942551) (lf 94565113888779) (lf 8781541999571487998020) (lf 14563942551)) (node (lf 136902151184567) (lf 9150449846254446313516) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275530) (lf 1130488178260787212) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2105595) (lf 828753600833699860) (lf 2105595) (lf 2105595))) (node (node (lf 14966841503) (lf 1026926274868150283) (lf 14966841503) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 8855419040162426601526) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746397716005191840) (lf 1130496975696117792) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162407) (lf 7305676349792728727578) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061023700435124228) (lf 3318163) (lf 999900283352629284) (lf 9740061023700435124228)) (node (lf 26941055131685) (lf 126450951569419) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 8855446067257749012544) (lf 5302214727) (lf 5302214727)) (node (lf 925805) (lf 1130525565414785092) (lf 925805) (lf 925805))) (node (node (lf 11879587985) (lf 94567328481320) (lf 1044949474571059248) (lf 11879587985)) (node (lf 106114751766673) (lf 1026938369496236072) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 8855464095949909688410) (lf 52232641372183) (lf 52232641372183)) (node (lf 13651122103079349665842) (lf 855768600991186956) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 972878685320429716) (lf 981884783653765174) (lf 1071984267951456326) (lf 972878685320429716)) (node (lf 4362575917) (lf 8412697176895033917484) (lf 4362575917) (lf 4362575917)) (node (lf 15101305051) (lf 1130525561656688652) (lf 15101305051) (lf 15101305051)) (node (lf 17248952513) (lf 7969714098252183502870) (lf 17248952513) (lf 17248952513))) (node (node (lf 1008911880453079184) (lf 1026937272333533268) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12027736550504854511622) (lf 1008911876090232890) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1876069) (lf 138001461313572) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 1071957876719599642) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548899) (lf 3440961) (lf 7305658338692754096160) (lf 548899)) (node (lf 125905692565667) (lf 1035945571099918422) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077637) (lf 1117010363385823290) (lf 15638077637) (lf 15638077637)) (node (lf 128108608643239) (lf 1130500274902138922) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 94567664820362) (lf 3506539) (lf 891817190964641830) (lf 94567664820362)) (node (lf 130304007577765) (lf 963864884028997672) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716473473078771728) (lf 8855419056655101018196) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7449927759) (lf 138004280361054) (lf 7449927759) (lf 7449927759))) (node (node (lf 5704425477) (lf 9329000488) (lf 1071965575314260038) (lf 5704425477)) (node (lf 12349489316) (lf 131948912394280) (lf 12349489316) (lf 12349489316)) (node (lf 53332287348821) (lf 1080989262411546724) (lf 53332287348821) (lf 53332287348821)) (node (lf 974951) (lf 7453250294686092181516) (lf 974951) (lf 974951))) (node (node (lf 1812111373) (lf 116553870163979) (lf 1812111373) (lf 1812111373)) (node (lf 106115691323553) (lf 981884780365168694) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610245099727) (lf 138001058545686) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227913) (lf 972881983183716374) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 999900283084193824) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 119853881704459) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107553867) (lf 1080990361923141690) (lf 6107553867) (lf 6107553867)) (node (lf 9076870067985174806694) (lf 1130517867491098672) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302667) (lf 3252619) (lf 127555698245674) (lf 1302667)) (node (lf 12819243183) (lf 116553870164008) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 9150666041026793046100) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792527724592) (lf 7969741112153366380552) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 12282224791) (lf 954857688062918700) (lf 127556637933638) (lf 12282224791)) (node (lf 135802505322663) (lf 1035922479140782124) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 138001058430984) (lf 15101272277) (lf 15101272277)) (node (lf 1693419988264583256) (lf 8191291194421656813580) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2080595991) (lf 954868679756480519) (lf 2080595991) (lf 2080595991)) (node (lf 6644359235) (lf 8486457137089800208438) (lf 6644359235) (lf 6644359235)) (node (lf 1585320401054597152) (lf 138001461231642) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293463) (lf 8781623039076013375510) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 8781623044573571514400) (lf 11074183301)) (node (lf 32438613270563) (lf 1117015861950873696) (lf 32438613270563) (lf 32438613270563)) (node (lf 7315480589) (lf 963875880487796800) (lf 7315480589) (lf 7315480589)) (node (lf 58830516477995) (lf 130854232694894) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288473609) (lf 3539325) (lf 1071957878195994672) (lf 3288473609)) (node (lf 35737416572945) (lf 1080969471201902632) (lf 35737416572945) (lf 35737416572945)) (node (lf 990910679573217476) (lf 8855473100950141190230) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9445818464106941382832) (lf 8781623031379431981064) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10805747849) (lf 1116987273641295879) (lf 8781623064364780814404) (lf 10805747849)) (node (lf 2039993) (lf 8412670155297269645356) (lf 2039993) (lf 2039993)) (node (lf 12765570287405265141786) (lf 1130494775330652172) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2105565) (lf 936849887495585812) (lf 2105565) (lf 2105565))) (node (node (lf 6509830175) (lf 105560230330379) (lf 6509830175) (lf 6509830175)) (node (lf 14295802051) (lf 8855446061760190873654) (lf 14295802051) (lf 14295802051)) (node (lf 1859683) (lf 138001461280800) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 1044928582373425178) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122437) (lf 3514795) (lf 1071984265669754916) (lf 1122437)) (node (lf 33538124898341) (lf 1080990363735162982) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449731143) (lf 9150611986836148224064) (lf 7449731143) (lf 7449731143)) (node (lf 892973) (lf 999907976779907142) (lf 892973) (lf 892973))) (node (node (lf 1204243) (lf 3892641803) (lf 107764891713604) (lf 1204243)) (node (lf 864788446912544912) (lf 1008926169741606952) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610110881991) (lf 9150621008329054142554) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 7969687071156861091852) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 1026920779659116598) (lf 1044953874362466378) (lf 1269787)) (node (lf 106115691372703) (lf 9150566939844758159404) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 1130488178797658132) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 6493992586751244533782) (lf 3195139) (lf 3195139))) (node (node (lf 2886000675) (lf 116557293109332) (lf 2886000675) (lf 2886000675)) (node (lf 14430101703) (lf 1080969471201902650) (lf 14430101703) (lf 14430101703)) (node (lf 13134604257418382180388) (lf 138004279885860) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3244337) (lf 7453376403172240179226) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 8191102054232423186464) (lf 1204357)) (node (lf 125905692565637) (lf 117657073172566) (lf 125905692565637) (lf 125905692565637)) (node (lf 15637979273) (lf 119853881704506) (lf 15637979273) (lf 15637979273)) (node (lf 135805324288167) (lf 1130514568553513002) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 385041) (lf 3342703) (lf 1044949473899970598) (lf 385041)) (node (lf 1062946280693907596) (lf 1035922479140667432) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16175079633) (lf 1008922871877861460) (lf 16175079633) (lf 16175079633)) (node (lf 131957436235982) (lf 6493920521460625080328) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14295408787) (lf 131950724382760) (lf 999913478834339920) (lf 14295408787)) (node (lf 1499191) (lf 7822239236948668891180) (lf 1499191) (lf 1499191)) (node (lf 1549291054346977364) (lf 1117019159479009382) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 7986798647) (lf 1044931879968833548) (lf 7986798647) (lf 7986798647))) (node (node (lf 4093911061) (lf 119856096297018) (lf 4093911061) (lf 4093911061)) (node (lf 141300197695649) (lf 100062672142390) (lf 141300197695649) (lf 141300197695649)) (node (lf 1008928926708973726) (lf 1130514567211335702) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162383) (lf 7453367393773962166294) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 972881983854805024) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1117012562409111563) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 1117024657037197370) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803303) (lf 138004279984176) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1433735) (lf 3449251) (lf 7969885246033140170794) (lf 1433735)) (node (lf 16040452267) (lf 125351036928040) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 981902373625217110) (lf 14698569923) (lf 14698569923)) (node (lf 141303419363505) (lf 828759097586614280) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 118209782145171) (lf 981879282806915083) (lf 972891881472720976) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 7822284272944942678060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777877) (lf 1130517864806744072) (lf 1777877) (lf 1777877)) (node (lf 1153058410315186392) (lf 8781623033578455236620) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10805829783) (lf 963875882433953856) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 8412679167994082541622) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 1130517866014703642) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391773) (lf 6493974574551758274586) (lf 3391773) (lf 3391773)))) (node (node (node (lf 188423) (lf 3359067) (lf 1044926384021225508) (lf 188423)) (node (lf 90068884478223274941366282) (lf 125351439925259) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495254455284219916) (lf 8412697187890150195264) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 13355929156955920744490) (lf 138002266832970) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 5436219409) (lf 3441023) (lf 127556100948016) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 1008922871206674472) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 990910679573102740) (lf 9150666042126304673878) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 958547) (lf 5682272791614206427148) (lf 958547) (lf 958547))) (node (node (lf 14563844233) (lf 100064618299446) (lf 1044946177512521798) (lf 14563844233)) (node (lf 1414163272303001642) (lf 9150539918246993887276) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 122610245066907) (lf 101164465954828) (lf 122610245066907) (lf 122610245066907)) (node (lf 210014640652382) (lf 855768601662275606) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10625756967207516225552) (lf 1080969473014235200) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14295801989) (lf 9150611981338590085174) (lf 14295801989) (lf 14295801989)) (node (lf 6778806307) (lf 999887086058979360) (lf 6778806307) (lf 6778806307)) (node (lf 3162411) (lf 7969786158045244817434) (lf 3162411) (lf 3162411)))) (node (node (node (lf 221195) (lf 3457381) (lf 7305703377987562766374) (lf 221195)) (node (lf 26941055082509) (lf 131948912394251) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 1080969471202246720) (lf 14966989007) (lf 14966989007)) (node (lf 1957999) (lf 1130534361642156102) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 116557292929064) (lf 118760007991384) (lf 10134659219)) (node (lf 1080969475564863632) (lf 1080983764853276712) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122609976631447) (lf 8486529217773582450784) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859795) (lf 7231844329804901122060) (lf 1859795) (lf 1859795))) (node (node (lf 6107389979) (lf 1035927979182309430) (lf 1044957173300052048) (lf 6107389979)) (node (lf 105565935485086) (lf 9150593961442522431532) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510338127) (lf 1130500273425743892) (lf 6510338127) (lf 6510338127)) (node (lf 3260675) (lf 855780696290361366) (lf 3260675) (lf 3260675))) (node (node (lf 12013838499) (lf 1080980466318344203) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 1008922871206674490) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1062977070778040516) (lf 101166210785318) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3408183) (lf 7674755346455666966554) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 8781623041275036631066) (lf 286725)) (node (lf 12013887651) (lf 981902375571374166) (lf 12013887651) (lf 12013887651)) (node (lf 14564335815) (lf 1117009263874179130) (lf 14564335815) (lf 14564335815)) (node (lf 1892455) (lf 1130517866820010022) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 3424615) (lf 891813892429758502) (lf 1400971)) (node (lf 90673421238057828838834188) (lf 1117024658043895920) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966972615) (lf 8412679184486756958292) (lf 14966972615) (lf 14966972615)) (node (lf 62129856897071) (lf 138004280197194) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013723795) (lf 125351036780555) (lf 999906881764573252) (lf 12013723795)) (node (lf 1466531) (lf 1117015860944044072) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061571270) (lf 8855473106447699329120) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958565) (lf 8781370831999322030092) (lf 958565) (lf 958565))) (node (node (lf 86871821664394) (lf 1116992772206690358) (lf 86871821664394) (lf 86871821664394)) (node (lf 1441187618913386528) (lf 1035922479409578028) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6376054815) (lf 1130525562193559572) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 104465953898518) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597575) (lf 3227975) (lf 7969786161343779700768) (lf 1597575)) (node (lf 30239724216359) (lf 1008926169741606923) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044953874766020804) (lf 123152416636986) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 131407143297191) (lf 101166881873968) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647215) (lf 3482023) (lf 855780697632538666) (lf 647215)) (node (lf 3288719399) (lf 1008906378532012072) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 8855464092651374805076) (lf 1728595) (lf 1728595)) (node (lf 131407076245678) (lf 6493974564656153624584) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1237015) (lf 819749693805658123) (lf 1071975470918910040) (lf 1237015)) (node (lf 105015777091751) (lf 9150404810258172526636) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384981) (lf 1130480481410842632) (lf 14564384981) (lf 14564384981)) (node (lf 16577781975) (lf 127555697999884) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279055281669750796) (lf 7114014731) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 1153027620231053472) (lf 8043645207327418089526) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 53332690018385) (lf 1130534358420930582) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326223) (lf 8781541974282720559126) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9463472261) (lf 3342673) (lf 8781532972581023940640) (lf 9463472261)) (node (lf 26940786663433) (lf 1035951066443415563) (lf 26940786663433) (lf 26940786663433)) (node (lf 119860593516682) (lf 8486457142587358347328) (lf 119860593516682) (lf 119860593516682)) (node (lf 16712016101) (lf 138002266783818) (lf 16712016101) (lf 16712016101))) (node (node (lf 7600842271574581133446) (lf 3219847) (lf 882806693846089776) (lf 7600842271574581133446)) (node (lf 1450033) (lf 954868679756480552) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 8855446079352376918102) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419314385) (lf 909828288926007304) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14563860629) (lf 1026915279751708683) (lf 1071975471321563224) (lf 14563860629)) (node (lf 1515703) (lf 8486367059599694495788) (lf 1515703) (lf 1515703)) (node (lf 2040025) (lf 1130534357481406472) (lf 2040025) (lf 2040025)) (node (lf 2056411) (lf 855768601528057876) (lf 2056411) (lf 2056411))) (node (node (lf 14966579355) (lf 1008911878707740736) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 8265123229802647207990) (lf 15235342531) (lf 15235342531)) (node (lf 141302345375905) (lf 1130534358689366042) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244321) (lf 8781370839695903424538) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3539291) (lf 104465954013220) (lf 1368199)) (node (lf 94569476931722) (lf 1117018060974129252) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436465223) (lf 8412724209487914467392) (lf 5436465223) (lf 5436465223)) (node (lf 893035) (lf 138003609010270) (lf 893035) (lf 893035))) (node (node (lf 10805715081) (lf 105562176487435) (lf 1044943977012838448) (lf 10805715081)) (node (lf 106114751783085) (lf 1117009263874179112) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106488855) (lf 9150593986731289870426) (lf 48934106488855) (lf 48934106488855)) (node (lf 811091) (lf 8781325796003048243212) (lf 811091) (lf 811091))) (node (node (lf 14564139145) (lf 963870384875814966) (lf 1044953874094030918) (lf 14564139145)) (node (lf 4362575931) (lf 8855401020266358947884) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956933029609626) (lf 1130514566540247052) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018081) (lf 828750302432985110) (lf 17249018081) (lf 17249018081))) (node (node (lf 15100813457) (lf 963886877818667092) (lf 15100813457) (lf 15100813457)) (node (lf 12027664488512300269574) (lf 954868679756480570) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15504007363) (lf 1130496975964553252) (lf 15504007363) (lf 15504007363)) (node (lf 3326251) (lf 936849887898239002) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 1044925284241145888) (lf 548875)) (node (lf 55528357437477) (lf 1008923973604081750) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564253833) (lf 1035945568885194810) (lf 14564253833) (lf 14564253833)) (node (lf 13208400242012121219110) (lf 138004279902246) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 774698310208405636) (lf 3391851) (lf 999900283486847014) (lf 774698310208405636)) (node (lf 95119232770189) (lf 94561892663336) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 9150548947436481200212) (lf 1712209) (lf 1712209)) (node (lf 61030076833871) (lf 138004280246352) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7748434236364146507923) (lf 126453166161960) (lf 972886383511928902) (lf 7748434236364146507923)) (node (lf 12416606373) (lf 126450951569448) (lf 12416606373) (lf 12416606373)) (node (lf 9076798002144061472918) (lf 9150666047623862812768) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 828755799320117260) (lf 8121147495) (lf 8121147495))) (node (node (lf 981871590588432522) (lf 105557411708939) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1441187618913386528) (lf 1116987273641803820) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123710025195679) (lf 1130494776001740822) (lf 123710025195679) (lf 123710025195679)) (node (lf 3383707) (lf 127555698081814) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3195211) (lf 891813892027105312) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 1035947767908483083) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044953874766020744) (lf 1080989262411497530) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 8781695141208057757862) (lf 1130511270421233712) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1302673) (lf 3473779) (lf 882806693443436586) (lf 1302673)) (node (lf 7449468967) (lf 1080963973643681832) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 9150621005030519259220) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662171728) (lf 1044925282630533128) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10256777044239291965446) (lf 864785695515344940) (lf 936856487383924804) (lf 10256777044239291965446)) (node (lf 105015642841255) (lf 981879282807029804) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885015) (lf 1130494775062216712) (lf 16711885015) (lf 16711885015)) (node (lf 2039929) (lf 1044943974596919308) (lf 2039929) (lf 2039929))) (node (node (lf 2214846491) (lf 136348502523962) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 8043735279319965663286) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457315920) (lf 1130496975293464602) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211543) (lf 8191291199919214952470) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000375941) (lf 3473749) (lf 8191291205416773091360) (lf 10000375941)) (node (lf 1333088032240467976) (lf 123154631311456) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7315529803) (lf 8265105220901695832128) (lf 7315529803) (lf 7315529803)) (node (lf 59930564976683) (lf 138003608961118) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 3288473613) (lf 3441021) (lf 972878686393663536) (lf 3288473613)) (node (lf 35737416605737) (lf 1026926274868150312) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308436063486509076) (lf 8855464093750886432854) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 9445818464107210014896) (lf 127555697967112) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12416376969) (lf 94567328989228) (lf 7969903274725300846660) (lf 12416376969)) (node (lf 16711622839) (lf 7896161321232462676012) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275482) (lf 720652914045222924) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 2056429) (lf 855780696156143636) (lf 2056429) (lf 2056429))) (node (node (lf 8191210140627843104918) (lf 1035933476472012864) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 9150566945342316298294) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005126304) (lf 792721503199559712) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211559) (lf 7674611231267590848538) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188959098322862084) (lf 3408225) (lf 127555698196516) (lf 1188959098322862084)) (node (lf 33538393350187) (lf 126453166194790) (lf 33538393350187) (lf 33538393350187)) (node (lf 6375989323) (lf 9150593972437638709312) (lf 6375989323) (lf 6375989323)) (node (lf 7584194605) (lf 1130514570432561222) (lf 7584194605) (lf 7584194605))) (node (node (lf 14027071633) (lf 100064618266664) (lf 1044953872617635888) (lf 14027071633)) (node (lf 132504104607917) (lf 1035945568885194792) (lf 132504104607917) (lf 132504104607917)) (node (lf 65427317907479) (lf 9150612001129799385178) (lf 65427317907479) (lf 65427317907479)) (node (lf 2056439) (lf 7305604284502109274124) (lf 2056439) (lf 2056439))) (node (node (lf 972878684649324680) (lf 1008906381149601846) (lf 8191291228506517274698) (lf 972878684649324680)) (node (lf 532541) (lf 8486484153190006341676) (lf 532541) (lf 532541)) (node (lf 14832853205) (lf 138004279689228) (lf 14832853205) (lf 14832853205)) (node (lf 17248821441) (lf 8191075027137100775446) (lf 17248821441) (lf 17248821441))) (node (node (lf 1335331) (lf 1026937269984591883) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 1026926274868150330) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134604257418382426180) (lf 1130512369127571492) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3506477) (lf 936853186433122330) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 7453232291282698944544) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 1035945571368353878) (lf 15369281699) (lf 15369281699)) (node (lf 14027366537) (lf 1008926169741606970) (lf 14027366537) (lf 14027366537)) (node (lf 135805726957799) (lf 138001058709546) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 94567463469188) (lf 3539307) (lf 972881984257458214) (lf 94567463469188)) (node (lf 130303739076749) (lf 981879282806915112) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206735) (lf 9150566961834990714964) (lf 15101206735) (lf 15101206735)) (node (lf 110620845065368920025317422) (lf 1071978764957499486) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1243039678052057092) (lf 131948911853575) (lf 999910180299456586) (lf 1243039678052057092)) (node (lf 12349489300) (lf 136347495776296) (lf 12349489300) (lf 12349489300)) (node (lf 66526426882133) (lf 1117018059967381604) (lf 66526426882133) (lf 66526426882133)) (node (lf 974935) (lf 1044928581433901068) (lf 974935) (lf 974935))) (node (node (lf 4093861909) (lf 117656804573242) (lf 4093861909) (lf 4093861909)) (node (lf 141300197744817) (lf 1008906378532044854) (lf 141300197744817) (lf 141300197744817)) (node (lf 122610245099679) (lf 138001461198870) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260681) (lf 999903580947988502) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3375437) (lf 127555698163744) (lf 1089541)) (node (lf 127005875364007) (lf 119856096428122) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107521091) (lf 1117019159478976570) (lf 6107521091) (lf 6107521091)) (node (lf 132506789404901) (lf 1130522265537675312) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1433739) (lf 3375481) (lf 972881984525893674) (lf 1433739)) (node (lf 16040468655) (lf 117653516009512) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 8265123247394833252438) (lf 14698602707) (lf 14698602707)) (node (lf 132507192107185) (lf 1044926382142177288) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429708439) (lf 954857688331354156) (lf 1071965575716913222) (lf 14429708439)) (node (lf 135802505322647) (lf 94565114003500) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930389) (lf 138001461084168) (lf 136904298930389) (lf 136904298930389)) (node (lf 206716307144792) (lf 1044949472155140108) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 6375596059) (lf 954868683179196480) (lf 6375596059) (lf 6375596059)) (node (lf 5570650179) (lf 9150539923744552026166) (lf 5570650179) (lf 5570650179)) (node (lf 123710025212113) (lf 1130511268944838682) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326231) (lf 8781650060673777647638) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221666949) (lf 3178841) (lf 8781650066171335786528) (lf 13221666949)) (node (lf 58827831877675) (lf 1117015860944044043) (lf 58827831877675) (lf 58827831877675)) (node (lf 7315529797) (lf 8855401031261475225664) (lf 7315529797) (lf 7315529797)) (node (lf 13355938164705535475786) (lf 138004682702958) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 5435957257) (lf 3359103) (lf 882809992380973104) (lf 5435957257)) (node (lf 62126769446953) (lf 1116998268757737512) (lf 62126769446953) (lf 62126769446953)) (node (lf 990910679573217428) (lf 9150621006130030886998) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9445818463007429755056) (lf 1044957168468213768) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12416458901) (lf 1116987274648551468) (lf 7674755370644922777670) (lf 12416458901)) (node (lf 16711688377) (lf 8486457131592242069548) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350219) (lf 1130496974353940492) (lf 122610379350219) (lf 122610379350219)) (node (lf 1941725) (lf 936853186030469140) (lf 1941725) (lf 1941725))) (node (node (lf 4362346513) (lf 105562445267008) (lf 4362346513) (lf 4362346513)) (node (lf 15369543875) (lf 9150593966940080570422) (lf 15369543875) (lf 15369543875)) (node (lf 6913040483) (lf 1130512368859136032) (lf 6913040483) (lf 6913040483)) (node (lf 3375401) (lf 8781415875692177211418) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1187977) (lf 3375461) (lf 828755801064947750) (lf 1187977)) (node (lf 24741897609229) (lf 1117019160485757030) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 1035933474525855808) (lf 7449862223) (lf 7449862223)) (node (lf 16175177957) (lf 1130525565549002822) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 105562176487464) (lf 108864403341382) (lf 1543675923)) (node (lf 1080969475564880044) (lf 1026940568519524392) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122610110881943) (lf 1080983764853407834) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056419) (lf 8781343810401557757964) (lf 2056419) (lf 2056419))) (node (node (lf 6107160603) (lf 1026920777309929483) (lf 8781623067663315697738) (lf 6107160603)) (node (lf 864796144030826654) (lf 8412724198492798189612) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690034775) (lf 1130491477332590612) (lf 53332690034775) (lf 53332690034775)) (node (lf 3219847) (lf 6494001593950499291158) (lf 3219847) (lf 3219847))) (node (node (lf 3422904355) (lf 116555346771979) (lf 3422904355) (lf 3422904355)) (node (lf 15503843527) (lf 1116998268757737530) (lf 15503843527) (lf 15503843527)) (node (lf 130307766132901) (lf 1130534359360454692) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309873) (lf 8191246166121964421146) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1044926383752790048) (lf 1335429)) (node (lf 15369281669) (lf 1080981567373705302) (lf 15369281669) (lf 15369281669)) (node (lf 15638143185) (lf 1080983764853276730) (lf 15638143185) (lf 15638143185)) (node (lf 128108608413863) (lf 1130517867088445482) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 647185) (lf 3375473) (lf 8781623047872106397734) (lf 647185)) (node (lf 1062944631225090188) (lf 94565113888808) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206673) (lf 8855446078252865290324) (lf 15101206673) (lf 15101206673)) (node (lf 131957436235950) (lf 6493929528659879837704) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1220741) (lf 136347495235591) (lf 127557308973136) (lf 1220741)) (node (lf 30239992635415) (lf 7896026213243641315372) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549304248486510676) (lf 9150666050922397696102) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 7986667575) (lf 104465953816588) (lf 7986667575) (lf 7986667575))) (node (node (lf 4093911053) (lf 123154362794042) (lf 4093911053) (lf 4093911053)) (node (lf 141300197630113) (lf 1080963973643714614) (lf 141300197630113) (lf 141300197630113)) (node (lf 1008928926708908190) (lf 1130517865746268182) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211535) (lf 7674728322658879438870) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 999903581619077152) (lf 4630585349)) (node (lf 1035927981531652230) (lf 1117012563684425818) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416439491) (lf 7896161332227578953792) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175145191) (lf 1130534360165761072) (lf 16175145191) (lf 16175145191))) (node (node (lf 1695879) (lf 3473785) (lf 1044943976610185258) (lf 1695879)) (node (lf 12819226791) (lf 126450682773544) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 9150566962934502342742) (lf 14698569875) (lf 14698569875)) (node (lf 132507191877809) (lf 1044931879700398088) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7896026205551422750854) (lf 981879286095626284) (lf 999913479236993104) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 7896071249239915102252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885013) (lf 1130522262853320712) (lf 16711885013) (lf 16711885013)) (node (lf 1153058410315186360) (lf 6493929535256949604372) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12819112095) (lf 963875879145439243) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 8486466144289054965814) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 1130522264061280282) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473693) (lf 828750302701420570) (lf 3473693) (lf 3473693)))) (node (node (node (lf 319495) (lf 3391835) (lf 1044928583044513828) (lf 319495)) (node (lf 90068884532267570048622602) (lf 125353654567012) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1495254454881517580) (lf 8486484164185122619456) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 13355938164155175485482) (lf 114361960931408) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 9731940489) (lf 3473791) (lf 1071961176730878000) (lf 9731940489)) (node (lf 91882494582086001678942224) (lf 1026937269984591912) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 8412724223781565628506) (lf 1761367) (lf 1761367)) (node (lf 958515) (lf 7231799293808627335180) (lf 958515) (lf 958515))) (node (node (lf 14564139157) (lf 864791193073483830) (lf 8781560015069509140550) (lf 14564139157)) (node (lf 1414163272303001626) (lf 8043744281021662281772) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 122610245001371) (lf 138001058463756) (lf 122610245001371) (lf 122610245001371)) (node (lf 25636552814) (lf 7674539171474529533974) (lf 25636552814) (lf 25636552814))) (node (node (lf 12953329823) (lf 1116998269764829248) (lf 12953329823) (lf 12953329823)) (node (lf 15369543813) (lf 9150620988537844842550) (lf 15369543813) (lf 15369543813)) (node (lf 7181492323) (lf 1130525562998865952) (lf 7181492323) (lf 7181492323)) (node (lf 3195179) (lf 1044931880908357658) (lf 3195179) (lf 3195179)))) (node (node (node (lf 352267) (lf 3506533) (lf 7969786164642314584102) (lf 352267)) (node (lf 90671650296583557193433100) (lf 131950724382826) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16040730831) (lf 1116998268758081600) (lf 16040730831) (lf 16040730831)) (node (lf 62129856929895) (lf 936859781019861066) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403094675) (lf 117656804573224) (lf 122058542874718) (lf 10403094675)) (node (lf 1466419) (lf 1117012562409111592) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 1026943867457142880) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859763) (lf 7305631306099873546252) (lf 1859763) (lf 1859763))) (node (node (lf 50029859659795) (lf 100062672109579) (lf 8781650092559614853200) (lf 50029859659795)) (node (lf 864796144030826654) (lf 8486529189186280128556) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376087639) (lf 138001461182484) (lf 6376087639) (lf 6376087639)) (node (lf 3285391) (lf 7231916392896497319958) (lf 3285391) (lf 3285391))) (node (node (lf 15235063971) (lf 1080980468130512980) (lf 15235063971) (lf 15235063971)) (node (lf 14027382981) (lf 1026937269984591930) (lf 14027382981) (lf 14027382981)) (node (lf 1062977070778040484) (lf 138001058676774) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3424567) (lf 1044949473094664218) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p41917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38a43bbd2a324e20afc0338747064e4a341c08239016a030c0d681cd038a00cc0f781f9089649443bb8dd11b62064c6ad477780ba4afc962877704da09c46a952c59bb2359c0c98dbaa57f355c6d781931b9949460e480b524e24b146c84b71857e019c95f81f916e20afc72b874d24a206b40e681c9038a06fc1d48379063a4ba2976d2d501511dfe3bf80a8a5d722d43d84c7998fa1a3463c52e981064af496c92c91c514b9e2768d94a5c72b4c3408ad4a5930aa46ca8dd31b66017407d80d902564b2496ac7b1255722d43d0477f8efe1e8a928c2bf24a24afc0fc8083257a019c72b874d06fa0e04063838307520c74199929725aa09ac96c823b25c636cc7148e530552118c30f92ab1b2a017407d92e701aa02a4722879d0f421dcc3bd87f30f620b8409886ad09da392423e8e4ea5cf017423187470df21bbc69c8d3125ce11e423e91d11a7614446a1865309da32f2973c2a925ae34f405486ad25cb1e9417087f78f061fda971cd95036a36ca970d2df1b8606e46c452df836a06dc6d152dd80120fa296dc2a90e8e0b7493487f30016017403087731b22366c3ee91f304ba194c6ce52d980fa01fc6d752d781ba035469e52d58df64b3c18b52d39b6206d46c952d19b5e06d46c852cf81064982961c8c50f594afe95f82bf00ce1bec9618238a59b01b4931c0a924c61e42965c4ed02614b266ca8e4f00ba11dc05452c7857e019c5b8c32704711dde156807f0e8e11c43298b7104ba1f7c3bb879f015203646d4854b1bbd4b16017928b00661d1c06181cd0392112c6c98d8d1b1236746d1826d0ca6152c5b852bf8df64afc961c327062949463a680af01c24942960ca9f0d1a2a7295fc01f0e9e0afc04192bd0536495c04952bd840209a295dc60707dd4ae61c892b7864e0de2642c4c719094ad618e8383254d1dfe3bf87b302554ace153805f015249a43d083830ef60de43e8831d04554ac694087cca55f06d409552ad857e0cfa955c6fb2553055418b52a785ba47b411552a5918a1f32951c74f053a0a8404382bb254307ec134529f918a208a94ec8c70f3d4a6e0df82b5072a0df294cd2630f894a5e3a39295810a062a949c381056a0ea292dc6fb0dde0194033833f24b54a4605782f4a51f1dcc3c8806ca51b06fc1c9837ca5170714926528980be091c095822b0f664a1e44c87d2a50b04ac03692838f5a4a064628790a4ff0d441bc47a9918e1ea272bd27f06a2395a93fc379068e395a93ec8d9115149c60439270a4f71e0c3ea527986ce1d2a93bc8db24eb233444752738faa02a43c187a4831f1d1c0c7527185760992937c32907260de2936c085031d028605180a124d707d4115418f820a063a934c2dd24cf02a4932c7f324c723143ce5261809e023a92fc74708e611bc92ece7d23e63a2292dc0bb017a0e0292cc52d0a15495e05780b10701495603382bf24a707e411c48a580ce0afc0fc823a8f131e24452525187520df28cfc70d0ebe467c8c3524f8ea21be41ed84d4a49b1d1c925c085031d468624385a286f71c348d0437986f603041bc480185861a9c061837c8f1b1e3440052498406081438152478c821cf23c5c78b11814916408838aa48704e419f524182fa069291fc70d0ec11e1e45d8787102a0e2291ec1d1075148ee1828316a4471d2c2d99223119548e639283490e8148de3928769069a1d0291ac819071548363b2920ca46704e4286523183fa00d23c7c78f102148be0fd8051044148b638c8760a45720443fdc8d90ff548a606285a0a44f07341bf522586aa0c5a911c8cd10dd48863c38814a43f0d4490ec123062d486e391853324331da490bc3530e8122b645686ec909b22f4426521581de0ea2909c31724230154110520f90ca21d4405485d91b22172906c63d0e79482e07682f4a413192439e52078f0e1ffc192485391b2214a902c2f305d6031a901c02f006217aa900c2b904c547fe29b87670e7947f63ae86af11ae236444f51fba30e16bc8fcc8bb117a21c28fbc5fd0eae13528fac719064547ce04484810786112a8f8c7670e8947be16f91ed8f9a23143f9400180120014000846709ce0f9c09691eb905247a644c87b2a3cf07042cf51e5817202fc01a51e38cd6478638385f523bf1d2c43d88bd119d07f60fe81ff0e05477636686d7056e476e24580c6a3b31bc437e850aa3af11f40e0859aa3ab1da43a251d38e421d0a8e8c549237a46fa434c8c510d1473e05680bb03d9473606081eca39703b41cd82faa393208c8e3c8c51081471608c82130069470e15b86a48a1f1bbc2858c108a13143c3798508a3831d343a885d28b8f171c2e18758a37f34ec2a58d428b3b0ffc284444381120ef422145998b3a030c2cc51bd838216fc8ddc47d0b3d110e23c8442a3731d2c1c488cb119a204a8dbc21f042e00d28dac8d9119146ce38287330be246c645c8879919a21e28d7c281235b1d2c3f688a711a146ae38086f30386071419e51a98b021554238875ca34f10e42a951a5892e127c06351a38e0a1c3431a867d23431ccc3af919f916e467646c88d6a3371d9c1a791998a8a1d020c4c10d0311465e8cb8c9f0a2e331a8cbc5190a3632328cac7050e261cd28c9c36f06d62fd28c8c36f06e22d2a8c7c4b3096a00d28c6c66f05a61ad28c5c30106ce0d728c4c577095a15328c3c7050e61) (q (ReplayFast.packedGroup 6 0x2a5c54f88eb11d24b0434086910c5a18d455091f30da6108c8e891bf257f498418b51d18302499c06a80d923a146fe6d786531b750b5616381eb05c2395c93f8dff048e34d472982c70dee1bbc3a6874f08461b4c72484110d5a18d496441eba4fe0b1c37d86ef0e9a0b0c16a838106fa0ea495f833f03d637fc12381491a6923b68df8d2a83d749c416a86ef0df60b0c1c0927f257e0cfc0c792d925961d34163837d07520e0c92d8747151e2a5c47688e926de1a9c35180c70c0e1aa406481eb261a167c2c0817d1b854dbe231848508fe122c9b6926901ba3a34740854b1b794db60c085831b854afe16182d5070249fc92d927106664db434f86a704761aa4231847f091600bc94592d925c20e04199837d0706365402e8e171c920a9406e92bea6db186c72953698e8e1d343a791bd09161b5c35142d5858649fc93882c70e8e1bbc3a686f9018606b40e281c9039a06fc35392d907524bfc31383790a220c749b48e451c9e0b5454b857f15290b5623982cb05aa36546d984ed26d703ec9a953698e8e2d0459f857f1c9d4d9e23f80c6a5970a941538df8a4a301747108e1b24a206e4965535588e611bc9aa536583920ca41c0531d81be4c72930c0ff251535de05780b524c135266bb93651a9206446a653658336064c6ba4d779aee36a40ca8d50a5671a7c35386a908c64afa8f7c2c3054e017c0fa92b308c61a9c35186070d5247bc982535fa6be0e029a1d3431b1206bc6c55363835a37340d781b11b5e063c6c85361825603ec07b8d748d2b017c3d187d301521a54119529d84ba02a494e87de8fbb23143ee527f868e49fa9afc34506f91dee3a38e1d23e6386a3b9c05f055202a43d0877b0fa21e743b987f3260a49ac18e837907061a0c171535d810e0aec132826904d607bc959535b83ea182c1195281815249be955926a9b0b22d43e8415383920ca4937837907020e0c06282bb02a6053c9a24153831e4b649408dcd031e36bc0a7814502a634c46bd8d85267e4d663e39351916a1e52940c18f26b2053c0a28d2b26a235d4940933ea6b3053c0a2815326a21dcc3c887c51b0a34b499f8d769b0b1d1c0ee81910b4a36142cf85a91b0d4d4602f82a90f3a1f34054847108ea4d34123869526094d363a38d3b23e634e299fc05f048e4cfa6bcc2e1269a07240c7926f1b5a372c0a281911af14d3617092f726a2363c9a681ad036a4a5c6d652f780f201f403f8dad1bf2071497b535181b24d446e5534d85c2363c9a6805d1cae4d5c15480a90f3a1e843b9877b0f8a1ec49ac8dcb07260de418e812aa6b34d3402e8747025604b418e84df06f20e0c0ee85a50b3215ec70553578e8e11c423a93559c0a47cc701535380ba02a496a8130a6a303540b08d2ea69b03d407d934ca69f2364401534da51636b29a5c0c307014d263a393478112111a9a2c0d901aa34b263cd2971b8931de63b868318f14d0e0d881b51b514d062728cbca67f00ec036533d8df61bbc0df928d067e0e0299dce050c1639ba933d26705bd4ce618e926aa66f1d1c6d68dbb0c1647cc6dc51b58dda1d2c8da88a8a66b1e743ee80a903020982999c76126631d2c8da88d6a65f467443b532d9ce64be474651d1a3a234b293ec5f10dda49f443b532b80a2023a994c0812656017c0e492f91c4206dc99480a924d21e841c1877b06f21f4418e8230a657036406a8dcd029234c2994c1c925f238840db808100be09ac99380a9019203540678d31263a355a993c26b00be1e843bd87d104620c7492b8381016e023404a8d56a64b09743e79323918e1f7a955d2ab0fa14be624392f8a643381469d930501aa47ba98fc05301254c760418047011d4c6e3408c32a60711e498152dd88e211d47374785905a02a43c287a68f071f343ea87730f061e4441592dca6331dec98bc7a101514b5e96b82a90e8e4b646d78e1b1c3e34c423a86ad19e630d40c0931581521e743d087730ef61e4441392dda5ba01c2989c0a907d21e84988c8b5104d4c360e4818f06fa0e041c1831d05c61fcc3b9879d0f9a02a4118930ca61f0a3c132530b80be01847014d1b80fe0aa43a3930b08d61ab468d8cf3186a095c16f87f30ee61e743e680a9260a4c360c08daca6171d1c7038e73260a11d43ea878310560fa41f683b109be3a0424185a2a61307bc13453079bbe49bc727530583ea08b2981c08326031d1c22352ff8e9a1bec377833f07520de297ec3b125f713b41f752f98e8e4bca97bd24d057600bc13452f580be08ac93581ef1c2a0aec13452f1863a4bc41bc52f38a06168a978c3931c514bbe3a3847108ea38cc8f98e30a5b7194c1d8854b0879063e042818ea5932e243468b8c96e301fc13880cf25b51dde8f98e7685c32dc495192711cae1ddc1708e16a4a303d407d928b1b5d0b8672b8b710eee0afc3a6807f24a20b841d4837906fa0c7419981ad039a071496452e981f61dfa170d2511cae2dc43bb92a3057e06fc1be8381063a0ccc1708d5ea5cb2c5412b8ac2a58b01b4002812aa57f4b9405442e19b2a019c95f81b501f60174067827107060ab403f92c525d2031c23180a90f3a1e843b9877b0fe61ec417081310d5a392423e847b1c9e13b472252e98e9e1d343a380b301de07ac3698e490b3e1ab47278b730af22dea962c089129e194c72352bfa52e36ca928ce5716e2) (ReplayFast.packedGroup 6 0x16c962886d0faa08ac008800725094bee97d92cea58b016c3cc87b525894f8623b925ea5574aac11853df9bc21aec6f153dd9bb247cc6eb52fb848a4bea6e4cdcd276a37229edc0af0182034c06580d71b9237846a88ddb05264ef636482f8a5f74bec0ba818b0376071c0e281ad0186030405a805b0e8e37546f680d3276a38649e788990f664ef409552fb82ea062c0dd81c7038a06b406180c1016a016c3a39385259e37547338247048a089c11480d31c5a37b473493b51c3201fc9ec838327b61a8c73584770ca602a472e87a123e6112c45a8e5b0756209c97d53db8d761b247358e6108ee4a662d580a9253207729ecd3b51c32030c05780c1016a1d1c17d86bb1cd6194c9ebc4471cb94e160e29384a7ab4f146a553d38e8e11bc2398d9d23e6366a967c1bb038a030405a805b0e8e4b3c6ea80d300da1e44462879d0f5a4b241558e1927a309a4017818ca59307140dd8dd501a6071c73381ad00b61d1c9648d7f01ee04b42768e5b23e63974040846f01514c069808e5ca79f0aac0fa807f0f461f4c05482330c0e1a3c353925f1d314dc615a93709bd337a470a92a1810e4a82194c32909dd4f3615b86a6a76b07ec9da53cb889638ca9e4c80f10594f1e15180e3278a37e41568e011c260e4435d82faa78b020c1468264a7871aec35153c18f3e02a28e3c0a9092a471c3ce53bf856e1b329b0c74726c204ac04293bd81ea06329ddc08727194ee69c8838ea76f064c9cb8d5ea76b021c1458266a58f07e496353b381f604aa9d8c4ad0aee153a474c06711d14ebe0e293ad856a0df29d5d245049b09349d4c7db117d49163829244a74f1a6437b86ef0e9a1d3c9d3526186da0b3c1c75221859e0b4463e418ba73202143a3818b24c11f6691087d8a74f18ac23d86cca74b0d9c1c453a3856209a2930c303273201ac1a3818f0df61bbc0b4926106794e8646d939f919a201224bc7510e8e1d342cc85a3092e174a4bfc7510dde1d3437c897ea73b36ac9cdc0e305260bd29ccc303068e36ca9cbc08301c60a4c9955395a53636c29c9c1e90ba54e469c48814a71f083418c538d84020ae41345381856608e29b7c733264b1d2c45c88cd11951f6e45387da9c131d343a885cd0dde1be42858d8f1b96382c70484e50b52331295fc1410749496635f86a28f171e2c42848e98566494a287d1f90b610e4e1218dec86070c0c1c944ef87220de2181c7470606307437c927f270e349409383551876491445b88d911ae48fc2ba857f0af23044287852d184d0c0e18188e909de2eaa922c70d0e6523a618184ef06f2390c9c381271a4a1c641aa8c7f248a15d491f88e911ad49163a38c610dde1be4733857f0af2315492c8c6a955b1bec95f497f8b5213942ba850b0b9a3312488cd791bf522ee1a8831490bf236c401c8cd10bd13be1a883938df62444721430387060d9c1bc93871a4a049c721830306020d7c401880d11b2207445b88e307260d54277473585ae0e22277d22d0e8e33e437786f90aea15fc2bc8cdb24b234321c9c7130e650c0e3a38bcb12fe0e4c1c18379270e049c69283670dde1be42778be30e1a2ab41af836103ee0c0c9228815103622f440e88bb11c61cd491f85130aea15fc2858bc0a48b01741c4838b059e0b2c0d8825d02564bac3f04aad8e1a0e0c1bc8d25100623a646c88b70e6513be1c1837906aa390a1c9cac109de07441c98ad306ce23a45568c79a582200c46c924491d313bc560839315a60d9c9b7812703a21bec37788e918f20cf2474c4ef11d206ec560839315a60d9c9b7812703a21bec377837d057e0cfc63cc38b10262334402938091d30e4c56984ef0e9a1d3c6da929b037e0de41be8db1063a0a8c15d82bf058636bc6d6932504d60b4c1388c79162a3534369930311d10e4e277938d1b6a0e4c6d9538d89de1d1c48a818b8376062a9c4c8bd11754dbe9c4936ea7171e940545389a4fe4e1e6da9385831e365a9c1c111062d4dbe6ca92bd831e36ca42ac85510ea2382425c8cd109513be277927f0df6244618b92611b6513be3a684ef058e2444569927986a20e92488cdb5031e2b0437d86ef06ce24449608aad27020cf2488cac106ce1e3a277cdd51b6a3494560874d074e38b456983851c8613bc135936f1c3209cc9c0880311b2232493c44ef9c5a390c1c280d91b6a063c6cb81b10e8e2bec48992bd1c320a949648d7f01ee4e044068911103a238c277538195824b041a38aac89df1d7c3b1871909de16049a952bd9b6a063c56089150df61bbc1298361101a207447189111cd61d7c15e8719257a0d0c5564911901a2074471886710062364464874715f6244423b84710ec21b8c2aa49118552349456089131222499c3559278a6ff112c72e537d84d23862992c05f1b5e4b640fa932524d54dee1c88db28f1f0e243c78802a6f31aa434f53778e2e15ec3b05375a69239729b9ce5d08e239aa9b7c08526dd4dc60e28380a6df099c132802f01824932986c1ef04cd47468e883a8831f070c0c752c9810a1d1c96452cf810a1d1c01d8d7f259303fc0c652c186020d7a8e8c0e1259d23a647488eb858611fc35c86a291d307ac93886fb1cae49fc18a831700aa49848df8daf122a09c46a680e501250b5646c88d7247d07ae93882c70e8e1bec37b86ef0e9a1d3c93f81eb1cae0b8415482d5151e))) (q (ReplayFast.packedGroup 6 0x3ec3478037024e030c060805b267a0de418e92851bb24a1c15382ab055e37446e68de3278a1a8c6a886bf08a2376a943c05b035a4f8c3dac7d510da1ed49d95285835a030c06080b50e8e47cc2258dd7006613b413481311b9a1ecc155928724d5392e733933d1bbd35e6135825a9aeb1b2417d47798f624eca347c037024e03046e5933d1c0100de94292cf006e1a3c3bc831d09de37fa3bcc68f250a4b3c01b81cd1c164b2497b8e9b1b5a034c0d680c30182016c9d987ad0f66064c46288991aaa1f143d193c503ba02a46fc85ab055a381c92c8e128d1f4b3c942803703a2049c06180c11bf64bfc6bc86a70d4618fc7074037839a034c74d81ad018602d402d87470d1e392c01b87c70f9222d444c87790f2a1e8c6ba806d048e089c1128db11c7601f407d80a9002e11bc1d593ca9aeb034c0d680c300b6000c3e98247044e38ec054846f269238ca3e9c0d30d0b016c03940379c961a3c06981ad00b607746ba87ad0f66231444c87910fe61e8c3e993ed00da00dc001800700724fe40d680c3015e030405a82a705ba0b8c054822d04d61aa4342808f0d4635c29fcc0af016a02446ad53ed839a034c74d81ad00b6091c1138db11c7638f403e85ab015238d497788eb1c7d35d60d680d303ba4fb43a6868f063a0de40e88e4b0752073474d80af016a016c6ba80fb032604b42bd8d6d1be601440484d759b56370c2bd812d01ee0c4c6ba53ed9c96034c74d81ad018202d402d824527f61e443ca88c5116a1eb43e387f503ba4fb46d882a705ba09ac13682651b5d4fb60e681ad01f606440c9812d0af638ec6b68d87054e0b741358d769c971a3c18e81cd01a63a6c0d6805b09de36cc72780fb27da37ac9fd87910f2a231445a87ad0f8e04b40ee84ed09ca16ac7228e4b080e39229f6ce9b276e36ca347ce9b035a1a549f68db11b660e4434753ed835a1a54069805b00fa4ecc3d687b30326231444c868f0f221e8c3e993fb27da0e449fc53fb80b6091401e806ca7f3357c9cb8deaa50b0e0c942831d06f24b3a9f9d26300e54f1e05780b5270b00dc01c80911ac54b3e74d92cf1b694df606080b503de07d49be52cf815e02d4962c191032635fc6b1804f01214a161c180d31d3606b402d868f1b5a01f49d987ad0f66231444c87910f46379c05492c51bca00f403682491c1e37ec6ff93c725094b1606980af016a016c962806d006e00e46aa9397011e37ec14792caa58b3a6c6d682cb1bf64e5c942c1931aa9379e96492ce8d1f3a6c0d680c3015e030405a87470d2a1a3c6d8818b1bce36ac9da82fb1b8a1aec6e38447237d379e0698e9b035a030c060805b048a07c494292c5055e21b46e387d527e51a3e0d686951bce034c02d807d27661eb43d988c511321e443d187d30d1e356c9f68039048a01b234ac0d3048e0a9c942468f80b606b49d987b311321f4c3d688c50f22379c06980c301821a3c34a928500da0abc003803d270a4fce1178df58c0e1a9a34ac0d3015e030402d824505f64fcc34a82af270a1aec71193b51be94fce06080b503de09a49cec1931aad1a5603e81ad0fa6030c06082330c0e1a9c34a93859c4a4ed46fb468f80b606b49d987b311321f8c3e987a300fa034c06180af018207d415580a90466181c17a86a704d609749e7868f039a39aa6f3c0d3035a02bc060805b270a01f49d987ad0f66231444c87910f461f4c3f1939d048e09149f693c505ea0bec9cd826b1bce37d40fa82ab0d76097405482330d1e37da9f6c1ad018603046f481f5055602a411992ef0c0e1a9c71f539d81a606b406180c100b64a1403682a705560abc003803d1bd208bc9e286070d4e38929c2c0d31d3606b40609385250a0a9c1558db1278a36ba9c2ce9b0182091c122939d1b614b3e70581cd1c013a6e0e292cf1c024e140dd81c7031e030c06080b50e8e4eec9f993ed24be3a6a9f6c7510e8e1bbc3a686f900fe01ec0408dcd1aae38743bd91f3260613b428885cf1c3e16ac5064e9ba776071470c93ed27e63a6c9c281c5035a030c06080bb016a016c3a3818d005e00c407a844b02561ecc44c87a3105202a4156823b1cba39ac303862725fa396a9f6c1bb00d6034c9a280cb27da37429fbc2a51c594fd61a3833ca7db05d40c581bb0186030406980d71bb6354498193ed1bb14fce0e381c51ccd4fc606180c108da11c473b8e9926ab189c3534e9b9d36071c18e92cf1c164eec71081750316030c06080bb016a1d1c11c8e9500664bec2258e990ca63a1274dd2cf038a3a6c70052c98e8e4d5274dc0c3018202d43a38e9b24bf11bc23b847324be1a9c31384471cdd3a6e9dd9385038a3a6c4138829116a22643d087b31c324b241568e6b27df4bec73453ed8ca649646f152bb818602d402d87471be247cc2258def075613b41f34e9b9d364fb2120c0c3018202ec05a87471cba47cc2258e5b00660eac27692bb04814fb618e81c50186030405d80b50e8e08e4019937e9d374eec18e938502ea062c06080bb00b63a6c329823f1c46181c30f92fd1c35494e06080bb24a53a6e18e9385018202ec02d823f0c0e4bf49f68e7d0c3e3a6a9f6c62725f639ea9f5c2491be94fa6303823aa7cf4bec6d253e58b56125297dc0c30182186c35352cf838a063c6cb92fb038a4b3c1238e2ca7c7030405a926b04564c269848dcca50b) (q (ReplayFast.packedGroup 6 0x499a942c1eb24bf4fbc01b4b71806e030c06080b50e8e497c2ba86a903a23a6c01b93bb25b206b406080bb00b62dc417081cf256e4a1412493d2a4271bec0fc823b047218dc1959212a7a74f4c6f65285a7764a140fc82390656390a5b8c57503a23a6c01b93bb25b206b402d92fb18ee2dc40e792b7250a4f4e721832b24a54ade9fb8e18a50b499c70c826d1bd92dc60e88575006e4bec63b8e9b27764b640d6805b250a4adc1c193d3054a2dc405453d3806e4f1e9dd8e22a50b00dc0e481d127761d341d48379063a4a141528e16a50b3a6c01b93bb25b206b402d80a90f4222d43d893e7276636ca932d3bb1c460a94054879d118a1fcc1718e6907064adc7294c77806e3a6c9f58e5324a60cac19381ce806f31dc0e480371c0136ae96c8daf03ea36625b8d26505c51e0671e86191c6100de94280c3018236ac353860718ee06f40e48b71006e06b402d93871baa4df4733807d01a64f0c6cc82470f014f0e3a3846f08e63974984d1f31cb54a166d58c7703924a1415387819c5a1e04734528598ee07247004dab98ee07246d58dc99cd60abc7004dab98ee07247358c7703922dc46d58e668eef1ddc7424daba50a31dc0e48dab1b924c2470080c1278e4f0c12382451bd14f1e0e4937ca78711dc0d6805b00fa02a43ce88c50fe607246cc80c1016a3864716826504d61a0c16f530998ee072474d8db49b9331dc0e48e9b261236d26d5c477250a3a6c0d680c3016a016c3a38dc9031636b46d592d91b5e46fc054865323e6112c3d093371b720eac45a939b904e0fa26d5ce9b035a030402d93c5276a35346d5807b00720914966528fa51e1e726e4c477250a31dc0de81ad00b601f4054879d118a1e44984939b1b964fec6e4539ba61231dc0e480c11c324f140c98d62a61311dc94281ad00b601f4054879f118e20bc3ef8c770392030c05a8747088e4c229c2c60b07d14c2603e84770e8e38049be8d251cba152c6b9c653183a097421e835906b61d6c6b9528598ee06f40e48d8d81a6375263bcb71006e3a6c0d680c1016a016c6c48d8f1b4601f434793d318ee3644134803303f6363412292851b4e0abc9848d9901aa032c9ea8d92a613030c05d86ef0df2181c3058d9b1b4a0ff4206850aa50b00dc74d8d8916e2368c05a80c30e8e030463b8d9104d200cc2258d9d0a96363c0fd8d8d048a4f4c347807d035a016c3a8874d0d4e1a8c30392851b320a9c6cb8d93267a1afc6c58d9f0b9e16ac57a4d99a4e608b263bc03716e2368c9e98d8f0d1e3a6c6c4807d035a030c060805b055631dc6d386a70d46181c6cc822d0faa21b43d280a9250b035406b8d930d7e367a6ccc2471b261e046d24c77806e363c1558b711b464f4c3478e9b1b1201f469181ad0182016c3a38c771b3a152c3298c1d0eb60d641ad8d97267a362c06980a90f3e231c3ef882f04ba10f46b9c675076e0ee48da4c778d1e3a6c6c4807d035a030c05a805b0e8e47cc2258d9b07560ef43058d99007e0fa44128827118e22d43ba87a1002e02a407c80d31ae6362c0ab8d9496e300dc0e687b58396365a3c0c0c301824f0a347c0c1016a07bc0fa82691b210e1e3a3847108ea4f72118d285046100de3478037024e3a6c06092cf1c961ed46ea8db500fa0e1c12382451c8638b41cd8780870f3a6c3da8db5006e3754347937d024e03049678e4b070e016c7218b7118ee39ac9c28e2d01aa4c229c2c0c301821a8c35387470dee1bbc35d93850c6131de74d8db500fa4df40d680c100b61d1c157847718ee38b49cd822d0faa21b43d2882b01524f1c0658e5d1ac6152c9e28c612797194c70c539b8e8e182c72d9385a3e639742a58aca98ef0abc02d80d501521e743d088c5116a1fcc3e882e3045a1aa433f860718ed2dc674d8db500fa4df40d680af018202d402d839b1c5a035415393091cd611dc934826b04ca38645b8932b84da358c9958deca6130a9c06180c10d4e1a8c30386a9045a4a168f682e28f6b03040938037259e392c1c3868f1d36030c99e8da90f6a4a1498482a705560abc6e88dcd1bc649c417786a2a6133a6c6d4807d035a030c06080b500b6374c1c88dd101aa4e146f186a70d46181c35482e30fea22d43e8822d260a4c229c2cdd108ee4d743b98dcc8f6b3a6c6d4807d035a02bc060805b048e09146e98dd11b9213bc1c887b4870f00dc0938e9b01824b3c1c38db5267a36a2967c1c1039a37521c3c07d07061a3c01b8127035a02bc060805b1c960e1c12382450f024cf41bc8dd11b921ed618e82fb27b60aac9ef847725d11e060d680af0182016c9be8e2d1bda39a417a82fb276a4e6c35d93d904d638646b18e6b0556032c23b929c870f030409380371c960e0c34780c3016a1d1c94292cf26fa03ec03e81ad00b60e1c73080d708d202a43ce879f118a231c3c887750f0200240384781815e02d402d9385002d0e1e3da8321063e4df407d805b0f0208b43ea886d10564f1c72e846f070d4f1e06180b50e8e47cc2258e5b075613b423983ee8f03030c06086070d4e39ac3058e690812396a1c3cd2500fa06b402d87a50f0202a406a836f278e0e1c00b8813076e0ee497bc8cd11561bb23dad37d035a016c97b87b504554bde06180c1016a1d1c967c2a705560abc7168e191cd609a49e286a30066358c35f844b1cc24a1e2288e5ca50b) (ReplayFast.packedGroup 6 0x37c4135803d03e6096c3f088b50f2a01ba21ac43524b935e63bd84711c49073e0e781cd006e4eec6d293ed039e072c6d2817d02f209cc74d803727764b640d6805b0e8e02a43ce879f118a231c3c887df0c3e35e48f9817d039a39ac9f48e9b006e4eec96c805b04c2001c0374d799bae06440c98d811aca4e5c6bb8d791bdd187e74d803727764b640d6805b01521e8445a87b102f2030405d8e1b1b224ecc18e823f0c3e388a0e7ce9b006e4eec96c827302f22dc40d6805b04824b6c0e792fb1cae0ab4054879f118e1f7c3a3817d2576361c73b52bb82fa3a6c01b93bb25b209cc0bc8b71035a016c12092db039e4bec72b82ad01521e8445a87b1104e1e7c46387df0e8e152c98a91f31bb236740c881931b06359c9cb8d7704d64aea98ac17b035a366c2bf93e2a5f709cc01b8e9b039e4ae40bc80c301824d5472252db82f207243bc4b71818603043a392db27c239dc9f88b70a5b71a8c9aa86bf1cee11a47394d879bbe47cc0c881931d0a361c6b686531aee09ac12f525d8e8e49726d2c179006e030c06092fb26aa39ea3bcc7471cb6399c8f9854b1cb909063bd854b1c4105e674d803727764b640d6805b1b4a4c540bc8dc71b5e4f9c15680a882f3369401b93bb0e8e05e43bc8c1d25b6073470c8e6b04824fa63298e5ca5b71d1c9f781790ef2307496d8da507ca3a6c37b86ef039e395c34686811836307c31f862a8ef34fbc96d93151b4a05ec3bc81cd27d64fa29f7d2db1b4a0f9401b93bb0e8e1bbc37c81d1037e07049678e191cd609046cb851109da3974329854b19794fb670c82ad1cd54fae01b93bb1d3606b406180b500b61d1c0e78e57055a364471084ed0a964f8c70e87b3089622641d5882907cd4b6e98a8da51d3600dc9dd92d9035a016c09381c90f6a386473582ad01521e7c463882f04824b6c72e42419d3600dc9dd92d9262a06b402d8da51cd6386415680a90186030405d80b50e8e4dfa0bccda507ca3a6c01b93bb25b2016c3a386ef0df205f40bc93eb03a206f40df81c1259e365c2888e191cd613b41568cbd0ca609029f5c779039a36943bc8e5703920f9401b93bb0e8e1bbc37c851127d20ab46c88e2109da1a4c65e53e98ef20724139803725724c5474d93bb25b206b402d80a90f4222d43d88d9527c613b47274779a62a36941398e9b006e4eec96c81ad00b638647358dd5055a06440c980a91afe358c3cf93971aee231c6f6826b0eea1f7c3bc52bb9d3600dc9dd92d904b6097c0f98df71be6194c95d53e7a62a369401b80c3018202ec05a874727aa4dfe9bf844a9af737340c88d7a9af307cc6bc53e380b604b29eec01f04754f6e33a91b4a7b313b46ce53d5806e4eec74d818b831646fe8df8dc6a7a7194c21e53c7815e02d4048537f8f4222d441383ab0066016c9f483e8a62b369423a92e59cae39aa6d2c2730186030405a87470d461afc6d2846d08ce111c74052658b56471a6d2c273006e3a6c6d28db5257236ca6d2c0c301821a9c303803725f606b473481c9039a36949328e94a59f4b3c73381bf1bbd4b8e95c8e4ea4cb03ec93252dda6a2210a932c05b24c909ce01b82731c5a0b8497d8e3ca4cb13b409691eb07d937869a48e6e85bf016c98a427384e600dc97d82df1bc209cc63bc03725f606fc734427385be3a6c01b93bb25b206b402d82e1256e4b3c6ea8db51a4a39ac70c8e67037a2fd46cb80a901f61e7c12088c70ca6152c3dc87df105e060c21e835b06b21d6c00a83b9076e09cc12e4bf588e21d1c1c3847708ea07043bb4b71a3e63a12139c273236909060d693c301521e8445a88270e8e397412091f3063a396c54fc4ed26a51de601b93bb1c323a6c96c80c3016a016c3a3803d03e6005c12e83ab0ca64dfa16fc0372776030c06080b50e8e1d343a781d105be1a8c17083a7256e2dc45fa877905ae39ac70c8e431cd231dc01981f908960a6c72e8653153d31de01b8e9b1b6a4eec96c81ad018202ec02d823b0472187c18e832b1cb6365c23a92e88ef30b7c01b80c301821a8c170874d03a20e9c5b88bf527764adc74d803727764b640d6805b1b6a39ac34480a90ef249a25fac0c301821a8c16982d125c639aa5b8c74d03a200dc06180c105be1a8c17083a727762dc463b8bf518fa095c70c4c77a7760b3c9728e1896e300dc9dd80c301820b7c35182e1256e030c7358b7108e24dd25b8ce9b1b6a00dc9dd92d9035a016c93380a90ef309243d08ded27a622d49298d970f620c749d942df9d3600dc9dd92d9035a030405d805b0e9a1d3c5b88c7705c21b4c36792b705be0a6c14e81f9260608ec11c861f063a484c05487a1116a36d43bc87b4a4274b7473e846d1d111ed63da8e6685bf1aa401b93bb05be484a92fd3bb1c310b7e02d803d049201b43ca88b50fea0b7c1368e18a427074401b8e9b2426072c6f68037018202ec37d86ef03f24fd411c5213818202ec0e792131be535be3ce80a898ef00dc97d8c7727d6394c1a3925298ef31dc92f82710e9a1d3c01b92fb0dae030c06086a70c4e1aa474d93bb25b206b402d8e7b24ca35bc23693031d0d4a169818e5ca4bf00dc97d93c698ef00dc97d93bb1c461d343a7803725f61b5c9dd9285053a4c0c5b886a903a20a9463b81cd24bd31de01b80c301821a9c31392fb1d364eec96c81ad00b631dc73b8e8508da)))) (q (q (ReplayFast.packedGroup 6 0x1d1c2bf83e707561122120c74702fe47cc0bc93e1036e01f401b86ef0df24b9416f93bb0482386415f83810c3e0c741998d910a2203ec276935302fa1a4c60842df82f24b949f081b700fa4a3c6b382a305760ac43bc8e011c5a182c06a824705bd359e9478d6702fd4c661c88dfe9acf1d1c0448d66a51f1d1c0bf91f302f24f840db807d00b638946fc8e19055e4a3c30f931927a94a3e0bf80890e8e4a3a9eac7b1006e0e0418e92511b224d9470b528f818a111a940cd5b260638d230fc089006e032406a80cb01ae187c1348025018e11e471a93c51ad1359e1348033089105fe2a5817927c206dc03e8e8902fe4a0470e8e5d057e0ad46b393d4a50305fc2a5928e9acf034c06a93e91bb105fe0bc854b1d1205fc70e82ad27c206dc03e805b1ace02a406980d51bb238cc94d8e5c9acf05e42a58e8902fe387415681b7006e016c3d088b50f621f4472e838106fa0c7473692811c0905fe0bc854b1d124f840db807d02fe03540658e33278a359a9eace051c664e6e1238772a51f0aec72e417f80b6021c0bf4e6d80b649ac1238e47072238ca0bfd38d04d238140fd82af1be202a4122803d251d05e63a3817902fd39ae242934882ff39ac9ea817f08fe39ac35186b91d2905fe73593d51cd63a14746846501ae00dc02d817f0d461aa47368e212736028c96f81af1cce377c1c0837d25360c7419983831c76382c8f6c24705c647b4935539b8d4e181c7358e85006e399c1c0939b27f24fee232805b07620fa29fcce770c323a5297dc05b07d139b635186a91cd63a3406b807d006e016c043938d04ca09a4705826b004a07ec0638df305e2091471d82a702ee499a0bfce6b1d0a3a3405c80b3091239dc1d88e6702fe388473692fb25bd4fae93587cd0f064d0646286070fe64d0434f4e6d806e0df47358e8501ae05f403e805b1cda0a9471d93e78722393a736c46501521e7c46387df1cd94e6e18e8e8508ca035c03e805b104e20a445a88990f421ecc05482ab1c164a0619993b31b0105fe01b8381063a3a3406b807d00b64e341348e0b03de07ec6f98245007a01c43c888c50ee2005c0bf92809cdb10e4226845104be39b46b6931f84d64c7a980c05b08e64c649804d5b81aa032c6ad530180b64e6a735ce6b0586031405b854b26014a261238d989cd7152c735847f0d461ae49a48e869cd71d1c9f5934727d61a9c351817d27ce152c0db80370ea21d3472e8e6b1d020df46c080fb25124a6c9f785cf1bb216ac4d05289806e0e0418e874d0e9e1b5c719861b054a38140fa9288a7df48141c8925aa7d705f49f3854b036e01f401b87510dde1d3437c8463091212147378e5d1cd63a041c085111b02035c18e80fb09da15e49a98c0b054a173c9f4d29b1c654f9e2a581b700fa1d1c9f386a3268e00dc72e8e811c3a0df406b8469010e4e341328e0505de38cc123935ca7cf01f405c8463090a39747408e1d01ae4e341348e0503f637c4122935d1c664f1494d93db9ace064c6ec4d8d810e09a4012874f010e099413480c703f636329eac2c31ccd4d0635482e2a62b009c06352fba6ca393a940ce8d00fa119497d8e2105564a0297dce8d08ca01f49ae8e3b278a11446b652c5a68e397274dc47f0dee1bbc16188eb07021a9c19986309cd7397416193651c8d363607282a084e7021c15e826900661d1c242844a839f11fc37b86ef010e4e3415e86a30d4e1ae431841798112121422340378182030c74d817901aa032c06b80371b6235346de930324b24f5201bc1cf037e070473392c50182030c01b817901aa035c13992851b1a4d240e781c1037e06f43a386ef0df2365c7358e5d0ca64bec28593411cc54bee0e781bf02f2035c1398e61080e396a962c037039e06fc92f52858d464d5471886bf1ce509ce0e781c1037e06f40bc80d7019600dc9dd82731b1a38646d2c6f90dde0f9428887471cce365c7358e611ac613b498193e9197936360e781c1037e05e406b80cb16e131de6b693031d192dc67338e611ac6152c942461f9c42355c70f854b26063872139cc77039f05e406a80d3006e37440e792b91ba5073e6c68179806e3a6c06180c10e8e05e40e78db923e64d549ea41cf82f209cc74d803727764b640d680c30182016c0e7861f037a06fc0e0843516e202a43cf88c70f721f7c4178e5b26aa1d1c72d91f31c3239ac6cb80fb03060dac1ad8d251cce397432993d3002a0edc1dc8d878eb64f6c12e461f9b4a361c0e680c30e8e187c96292dba3e64dca962d3492425187e30f8da50182030c01b81791b0e073421a81cf1d364eec96c81ad00b61d1c054879d0f3e23144638791105e39ac72d91f31cba4b6c9e9461f9b4a0304061803702f2361c0e6843503964eec6bc861e9b0f00dc9dd8d871b4a03040618179086a395c156827325774ae470b4d879b4a00dc139817916e2361c95c8e57258a4aec3a391f31d3600dc9dd92d9035a016c054879f118e20bc3ce88c50f22073c97d93d31c8d4bee02d92db801201ba962c1791c894aee01b8de3a776385a6c3c0af016a4b146ea4d838f4e02a20e7c179039e06fc0e087789b03368c2a58d9c97eb369c2388d9c886b497c1568e5b26aa39aa0e7c1cf1b4a10d45fa8de2886b00dc9dd81791af2029c0be82731d364b64061805b0322064c21a84712692360c6b393971aee) (q (ReplayFast.packedGroup 6 0x2a415182af27d118263548683257505ee0bc86f70dde1d343a7847d090e122c972817b1cb6502c3048e310da60b843568e030c6a091c398cb110d1a2c52304c037018a05e424393fd02f705e424592e5090e11f437b86ef0e9a1d3c0bd8e610c1238d436982e11c0e18d43058247161e1a045884609806e03140bc847d02f639841be83911c9105ee0bc848b25ca120c23e84630aea01f402d874d0e9e05ec15687310da64c641708e5d1a4a38b432986ad187206041ac80a90f4222d441393fb089e1824999531982f2122c23e874d0e9e1cc436992e502f60ab4241848708c601f40ba805b0dee1bbc31a8d1b0ca64b8c0548181262b4aec3418c389a3700dc02d8e331c0a4cec1238d1aa5c71e8445a88270f3a2314420805b0e8e0ec49fd83e70c16137c6fd85990d5a4b8a398c17909064c543988e5d2572391a398c17d262a05e424592e502f60ab4243847d08c602cc06280bf0aea01f402d874d0e9e0ec43299319186618243418c390d9a19143248c2d047630ec38381ef247e098499a88d70fc2231446c88b5108222dc41384950e6214641f353198dee1bbc303862b27f618fc41282f9118e09ac3ef825ea62b05e40bd8483018a00dc98a93191cba0df41c88e46a63305e424586ef090e1bdc31a92e5018a00dc3298c330c164c6298ac17909164b940bd82ad0906118c062807d006e016c0c080a90f4222d441387d127d207d430593fb04664c5472e417b82f2122c0bd936327760b8470c536382f2122c23e874d0e9e05ec36992e50906121c23180c5017205d437b86ef0c6a3554132826b0482060495d92d78c164db46fd52bba63630d2120cd7100fa016c1208e331c0a091c35692669ae30aa41578dfa9aab016c0358e151bf2091c30592d682f705ec9dd92bb1c3105ee0bc848b25ca120c2438463018a02e403e803700b61bdc37786351aaa5034228817b250238646fc929b055e35c49b1878482f7358c0bd929b035e3542a06ce1d26763974132931b06fa0bbc61a4d55818a00dc0c0940d08a205ec9408e1906fa0e4470b417b82f2122c972848308c6355c0bd8d54a81b05e424592e50906118c70e8e0502f70abc0bd540b88fa121c739540980ce0acc06354058e8e35a48de8d50a8031d1c6e891bd1c6937de37b86ef1bed4ffe3a6874f091e11ac92e928985824a24351535585824d529acd35903b94f9e16093550d4e186c73d53c585664d5435186bb1cf54e6e9968d9ea61f016c3038d99048e1e02983c6a30d7e1aec74752e38b4a1252944c6a70c361b5a447c88f119a3a6646d875c9bef0adc35186a70d7618c2223c089088d1f2e0448747088f120c223424180fa016c05487a1116a209c01b8747076209046fd8211018a168c26f83e68423021c3ce88c50f960994134826b03de07ec6f2803d04920842120c3b1010e016c05487a1116a209c01b87470c164fec1f784df0b46031423e82691c6a07bc944417b810e01f402d80a902f200dc15893b5250209a401281ef02f637bc1208e6e9bdf1d443a3874d090e168c2cf80c709ea03c46a9c0ed0ba509063cf88c70eea01f402d8def007a09020bdc07d00b602a43cf88c70eea354c01e8df11c0a0ec40bd4df180b6182c1228d989aa71e7c463877500fa016c6f88d53076200e40bd4d71806e016c3a383b10c160fbc9fd84df1c3e31de23e85a295830ec4043803700b61d1c1f3807109be00e401e85a31ae237dc062930e8c3f187c7378e1b08ca073c739461f87ca11b42338e1d039e3a020bfc74d0e9e0af435186a70c32363436b41798e8e05e40bf8ac123e639dc30f8c771cce37cc96f81af260d37ce74c8df3055a11d403e805b03ea2dc430592e31b3131de06580d718ed4db63a6874f091e1ab4369868d1871187e0bc817f1d321d1c56091f31cee11d4710861f05be399a30fc17f1c422b0406a861f056238ea971c2471c752b060bf8ac101a603546ef8e3b2536399a940c2b127892b060bc817f1d323a142388e6705be38843298ac11be7382c97182e0958305e40bf8e9905be388403e817516e238ec123877326da2b025b8c037056a4f9c1be42df80fa00dc02d8087271a0aec9388e0b04d20e041be826b055e07bc0fd831d070637cc122822b0faa1f3443688c50f4a1fcc05482dd035e38ec94d8dde848310dc0bdc17b002d05fe0bc803702fe4a0412080d30196035c5b882bf280a0b82120c24102f205fc94092e5055a4f840db807d00b602a43d088b5104e4e6c17082df0ef14e6e0bc93e100fa06dc120817f25024b94156805b01521e8445a882705664ffa9c2ce6125723922980c0b305f54a060bf94012602035406580d716e20ad4940530182f205fc120940125ca02243a380c508960eac15191f327c206dc03e805b01521e8445a8827270a0ad49cd93010c16501a9c2c17925ca016c3bc93851c0150060bf80372802034c06a80cb01ae2dc49409405a51e4a6c6ed5401848205e497282ad0e8e05fc8f993e1036e01f402d80a90f4222d4a0094052735501e4888dfea80b209c16f540388f2111a9cdd2e51cb6380c9cd8e30a80305e49f0807d036e090497282ad00b602a43d088b5104e05fc9ffc74723e600dc16f93fd9cb60df49fcc3911c894fa601b93199c024c641be5315863a0e02947c0890e8e11e40788d67a62a112a16fc05b0112) (ReplayFast.packedGroup 6 0x4b546b892db237a16ec0a991f325f24d0c97f89110ee60e1c9778bf501f61a549f1831d0f5a0de446283830f8a07723b9c07d00b602a43ce87a1118a22d43c887b1266a0aec9b682470ee601b46c8800502594db66c9935f81f64f8a99ac03726bd054e37786f91c06375c718850d035e054c72252db80fa00dc3a38e071c6a39cc9cd824723e606d474084710ee64d7470f52d58fc61d1c0bc803702f6168c37d86ef056a0df41c0839124851f8e130867d02ee1d1c72d92db25a909863c081770e8e05e401b817b0b3e168c972933504c210ec7038e35054e08c221dd2e5058600dc1be87470e9a46f49af83a884c305e40bd8747006e168c2cf8781266a05dc26f807d1c02396c71687f923e64be40bf92cb035e39746cb8e191d3610ec07d81f527c61ecc44c87e302fa098299ac7510e9a37dc15b860909ea1a8c35f85d28f0305dc0bd8781238e4b94235933505c238b41548e9aa66b05ec0bc8747006e168c2cf81770f02471c972846b2776123c26f807d0ea21d34159933507024a6c18e8333281e4dae2e984f51c36366c156936aa66b05ec0bb8781238e4b9423592e3886a3a6a8e3c48f006e1d343a782c126aa1a8c3538e5b0c360df49fc86d68f03123c0bb874702f200dc0bd859f0b4a168c26f87510e9a1d3c3c092e508d64b5495d86d31ae21cc497c84f50ba64b8c35691c7036a06046c782471585471e356846b00fa016c8e35319918a4bc64208494a5c701f40ba92d31b2603ec97893528e63123c3a6874f0da61bdc3778e031c6218d412386ad0e614b566e48e9aa5771d1c2cf85a30ea21bec377874d056a4a6c1be83810ba60e4427b833e9d3705dc0bc8747006e05ec2d184df00fa016c416ce5b25f2365c07d81b50f4f02a496a812c8f03123c0bb817b02f21d343a784410f4e0a8c35186a70dae18643c082a71c051e9e0bc817b0882123c0bb87470462396c3d391f308ca3972118c03700b61d343a782c306fa0e0435186a707060c7435486d70c0e18643c08e03048e08c23d3c17702f200dc03e805b1c02396c716824725f2365c0da93f28883123c3a380370b3e168c3a8874d1bee0adc27a86a30ba61aec94d8e6882ef05e43a3803702f6168c26f807d00b605dc22087a7105a4b9417084751c5a1fe415481af01521e743d088c5116a1e444138b0f80de00241f3482d87ca1d1c0bc80370b3e168c377874d0e9e1be416086a30d4e186c36b85bb0a1a3a6c73447a7888205dc1f2817b02f201f402d87470dee1bbc3d392e50c6a11d45878d71104e22d43d080a9035e0604a00882d237a372c3058247157d20b637783e50dee18d43a6874f1c0e1b4c30592ba8ff31d1c97147a782f60f940bb8441105a1e9c23681790e8e00dc2d184df0ff202dc16193d68ff30f94416803700b61bdc37786a30d4e1aa430386310d7239847038e3526320df412383eb07061fe2416c6f70dde0a8c35186a70c621ae470382a71c691fe641682e3101e1fe298cc3ab07624e8c74047a7888205dc1f281790e8e00dc0bd85a309be01f402d87a701521e743d088c5116a1e4441383e7075600241d893a300e238cc1238e048f4f05e43a381af0f4e0b0c971ce61237a37523d3c6f70dde1a8c353863f0c6111060bb874702f200dc0bd859f0b4a168c26f807d00b6119c22093bb25ae4b941708e191c5a0ab435684951086211c45a880f104e1e9c1f680a903024db296bc2c12669110623381770e8e05e401b817b0b3e16942d184df00fa016c6a992e51ae24b5c0c080a925c6110296bc6ef07ca1bdc31a92d72631354e233805b266a0a8c16182bd1c32380471681f5048e354c1f383ab07624e8c72e4d53904620ac462886d10821f5424a822d0d52181c34e417787ca1d1c0bc803702f6167c2d1807d00b61bbc37c817726920acc6a98609270a4b9490993fd055a503c054940b1cba4fa4740540f82ea06bc9a18dd5281b0ccc1c0540b8762137c02d87a1116a209c1f353fda7761d1c2cf85a30dde1be470f8e1927d316ec1c083330a194e1615986a30d7e4e126a9c177056600dc3a3817902f6167c9a493bb0b4a168c26f807d00b6119c99a92e51aa6397470e929b07020ab46ec831d066606bc9b58d9c9aa7016c0bd81790e8e00dc2d184df0b3e16940bb82b3266a4b94233848f00fa1d443a683b107ce208c41388c5116a21043d0849508721a2c0548181135250242948d52a66b119c35186a70d52472630391c88c131d1c8de929b1cc105de1f2817b1bee4b9423a807d006e182499a805b02f22c3c41388b50f4205dc0544b0f88ea0f943a380370b46137c02d8b0f07560ec49d1933b07d94e8e3a393638112112a99ac2a3055a0abc6e4837d1bf2381c1c8808701e24c6e92d80c6961f11d43a380370b46137c02d83e68c130f940bd8df725ca11d43a38179006e168c26f807d00b618242208b0f0c164c6c70082ad253602a40d78dca961f016c0bd81790e8e00dc2d184df0b3e16941f28df725ca182422084750dde1bdc31a807d161e4c6298dc3e50e8e4cec3058089089637e401993a2a63311d498d91c987da472424a444188ea0f943a387a1116a209c1f383ed0756110499d460987ca05ec6fb92e508ea1bbc37b86350e8e05e401b859f0b4a168c26f807d00b60ec41f38823104e231445a88410f4212543048b0f8302))) (q (ReplayFast.packedGroup 6 0x46d2724cb71070e054c03e803700b63a6c0da8dcb25ca365c2418e5d0762244441888b5104e392274dc38727762dc49f6815300fa016c0548e9b0f3e231c4178e6725ca120c72e83b112213a6e5b8838702a601f401b805b01521e8445a882725ca3a6c724ce491c853a6e2ba83e50e8e1bbc37c85111b2e13b4742ccbd0d1a0fb2724c2b300ce0cac9c0823f005e181c09f84df07d92dc624584891b962dc472d4dcb836e399a6afc48f0ea21d340e885ab0b9e357a5b8ce43090a122c059838705662dc46ea839b04c3098417d4b71891e0e1c9dd815300fa016c3a8874d03a2173c5b880a91abe16ac7334d5f8e8e305c67182591c312dc61c382b300ce016c3ce87a1118a22d442087b10882181c34f823f0d520c7419593e514634ecc6d144418f4222d441393fb1cb90e1e01b86fb0dde0e1c15a837d07020e4419f8a3108c62dc46af8df725f211026afc2b51cae4f8423a8471265a4a3c90992f91d092dc6231848f08ce4aec3bb4a31870e0ad401b837d0722496c0a987471abe2dc45188e0701e24a3c92c80c71c0a395c0438a370ca637e2518c38702a6357c5b88dcb1cae0ad401b837d0722496c3a38a311c8a39248f980f11c8e031c0438a371bd7194c70b4dcb856a00dc1be83911ae749647244a3196e2357c1c382b5006e0df41c8925b02a61d1c37b86ef07ca37dc72b86350c16392451880f1018d2dc66af8387056a00dc1be929b02a61d443a3874d091e4aec2e78b711b96382c2d58ce314524fbc3518ce50d02395a5b8d29b1ae60ad401b837d0722054c3a386ef0e9a2dc497286a30d764fbc39f8a3f06f71c141bd4d5f870e4a6c6af8deb035e35cc23e8dda9bd7357c1c382b5006e0df41c88deb1c8a11ec7244d5f81720e1c15a803706fa0e4492d929b1d36357c0d78d731bde375a6afce9b070e357c72b80b9056a00dc1be83911bfe0ad401b837d0722496c5b88def1c892dc66e98037056a0df41c1929916e10b7e16f8e209ba700dc15a837d07224a6c6e9529980fa016c15792989d370e1c01b82b506fa0e4494d8deb035e374a6f5cd5f070e395c15a803706fa0e446f58dfe99c3372c24787510e8e1d342e78e0b0b56338c3468ce09bd700dc1c382b507020c741be8391253601f402d82af0c163a6c1228dd3276e37aa6afc037070e0ad41be839108fe357c7244e9ba55602a26afc3872536122c6b98489056a00dc1be83911abe39126b9c1b7035e377a6afc387056a00dc1be83911bfe122c1c382b5006e0df41c88e4f070e121415a803706fa0e4403e8d730556391c15a803706fa0e442288e172502357a6b9c037056a0e0418e805b01521e743d088c5116a210441387d11ae64bec00a82329ae719f494d82b50c0e1a7c9ef86a927c90e1e0a980370e8e0e1c73080f11ae6118c92c9373145a4c226b9c3871cc203c40a9807d006e016c3a38d731cce1fe423e81af24b2168c6e48a2d09be02a472d87a125f222d46cb87b126bd35ce1c38e6101e23494700815300fa00dc02d8747036e3a6c92c8dc925ca02a43cf88c70fbe20bc5168e5b00d247cc72e92d5018e0ac470c81f51ae54b563a38087279628da516d2e51c021d1c37b86ef07ca182c31a8a2d146233c460d80c70d020ac46798e1905d2095c5b75259856e496274dc3871cc238040a987470dee1bbc23d847f1cb618d4972860b19e21a04679882d8d9239a234ac74708c64d1c909444188c61d1c6fb82b70d4647cc35f8e8d08de3a021c3c3870d2a118c233846b08ca110492e46959c020e1c0a9807d006e016c3a38e9b0b46167c22084df0b4a3724972882d0e8e1bdc37783e50d2a182c31a882319e2231434092f09d37054c03e84870916120c72d92e51cba182c1d893fb1222361e4128781918e20ba3b9c0870562031a34ac05b0d290e1e0a9807d00b61d1c1c387810eee399c72d81b723e639746c38dc925ca02a43cf88c7105e1dcc4884d87856e2fd613086a28eef1d1c23484650eed2c3e02d80a90f3a23143c88071000e3662178c2f1018d1e061c3815300fa016c3a384631cce349472d81b723e6122472e8dc925ca02a43cf88c70f721f7c4178911002600541db83b903060dac3c08e1906b6194c6c34911a7a61f8e70c878188a24a046b147738e8e47cc72e83af1cb2100c734438782a601f402d87470dee1bbc1f28467070e37dc6e486351cce380497281b70c1602a4678879d0f421a0446288b51082209c24a857b0d2b0f941f383ed07560ec49d1933b1d110e1e23383e502a601f402d87470dee1bbc7338e01036e0e1c9728dc90c6a182c0548cf10f3a1e8434088c5116a210441384950af60fb21c3c0c508ce01f402d84851cba05ec9fd86070d3e098635d8e6882f7209c45a87a10152114415581799ac64a0470c417780b62c3a0a9c03702f2054c06480d301aa032c06b87f92802501415a929b06fa020c6ed839108fa4c6a0a9c179006e1d340bd815304c205dc15f82e106fa0e0435383270c364da41d4417784c2054c9dd817702f61d1c72d91f326aa4adc9b98e9a84c3054c3c081770e8e05e401b817b0b3e168c03582b30c12098495c838106660e1c2dd8170870f1d443a68e7309ea174a130c2c702f605dc0a9878105664a149a4937325c5054e3c081770e8e05e401b817b0b3e16942d184df0aea05d4130867d0fc6) (q (ReplayFast.packedGroup 6 0xb947058e3b048e0a9c054926f12210b961c382e504a61a449658795855637ea348c2e5006e031421a8381063a0df41c18485070e01f402d80a90f4222d441387d10d221dc47368e048ee301f402d80a90f4222d4413879f118e20bc3ce88c51082054c1d893fb087a0f9c30384df0d3e4acc3548257092a169474d4691818a016c71983b107ce38a427693651b250b960628037086a0df41c1848501720e1c03e805b0d2209a413281ef03f609ac4888771054e38146f2803d049201c43c88795118a22d441187f527f60b9430393788ee303141c3807d00b637ec7198de9076200f412280710f222314411877107ce005c27684e301f2364c71b81471af9244606280b9006e0df41c1869104ca09ac242805b01521e8445a88270fa21a4c95992690c0e091c9fd8e048d2700dc0628381063a02e46fd8de9048a4bd2348c05b1c2a37e4153824701522c3c9a0879c886b031405c838700fa016c21a8e1904d207ec7008e2d1bda0a9c123803d259910d624280b3018a02e41c3807d00b64fdc05484410c0e1a7c3548e011cba38b4228844d048e499c6b1931f1cb10e1e0a980370e8e0b1c1c38067056610d4231860912224a1497284710d2603c40638691146d2446304846305660f942368693251e49649094693a6923a02304c46308ce11ac232925d26aa378221ac387056600dc21a8693281e4a6c3048dca8d2710d41c382b32776019c163815300fa00dc02d87470d26365494d8381063a0ccc48892851cae28c415680a90f4222d43d88d9d01e24a3c0638083146e194c9ed4a31806e387c6e680f1018e020c9ce491180fa016c4888a31055a02a43d088b50f62367423d8d9a9b3b016c9d98d9e9b2b1a4c21a83870566019c1638153006e35cc942875b9cc24b94078928f0eb6031a6b9ce6108f6396a518c7811d2611ec73e49119c3e11ec70d478188fe12247394693886a0e1c15993bb02a601f401b874707ca24441c092b9063a0ccc3c08d731cae365407d86932532168c9fe84df055a4d4a3c0c911070e00dc159838106660c7494d84352776054c03e805b1462395c6ca8693253211f42418e1f1d020ab43c0469387ca1bbc37c85750a221a4a6cac911070e00dc1598381066610d49dd815300fa016c6cf8d91251e0ab46ce878181524aec3c0879e8d2701f43a380fb09da32f4349935294630f9403e87510e8e1bbc3a686f9091611fc5b885cf0a22387c6cf8e9b01f613b465e825926a5244621a838705664eec0a9807d006e016c488930714612dc6245847f1d19244621a838705664eec0a9807d006e016c4888a31a7da02a43cf88c7105e386473092e5251e4aec72e491188fe398221ac3870566019c01b8911086a503c94d8e44886b2444247838705664eec03e80370ea21d1c3a6843525360e0418e833316e236548e38e571462168c2cf84df26d528c603e805b1c4228c415692ec9b2b2dc421a8387006e0acc1c08333063a0df495c929b1222123c9dd81530ea21d1c3a685751b2a173c97293550d46375c9f785ab14512dc621a8387006e0acc1c0833312221d1c37786f907ca378c5b88def1be6168c2cf85290a1937be95c8e491c9d2dc621a8de307ca0e1c01b82b307020ccc18e837d25724a6c488848f2776054c3a887470dde1d3437c85751b2a173c28892e51d361a8c9f782ef146e095c49f443592220e1c159806702a600dc3a38b71086a4f9c9728e671cb647cc6f7875ba5aa397221ac07d00b624441c382b316e210d4054879f118e20bc9dd81530e8e4a1c6928e1925ca396c8f9875b1cb94a1e48893c5070d2dc648883872776054c03e805b16e24a1c9f680a90f3e231c4178e1925ca4aec9ba5287870e399c724c03700b61d1c2d1859f09be169496b4b7192220e1c15993bb00ce054c03e805b0e8e2dc49f680a90f3e231c4178e1925ca4aec72e808926fd2dc6488838705664eec033815300fa00dc02d86a30d522dc46ea8e4581da031c0418089250e358a5b8c5751abe4992488c38705664eec01b891125360e0495c940f063a0ccc5b88dd91b2a395a6cdd3b31b3528c602d8a309b2b01f402d8e17055a02a43d088b50f624ecc6ca4dd9891239125b8c911070e00dc159838106660c741be83832536503c95c93bb02a601f402d87471c92395c5b892990906378c15680a90f3a1e7c3d088c5118e22d43e2882f104e1ec495584df0b32169495d81dd1bb14aee1d893d2a5570f9c00983b1026236726f1c3872572378a94ccdf31c412dc61f2815300fa016c37786f90aea2dc428882ad01521e8445a882725ce3a163a38e849c9324441c392b90916393c37c8911070e00dc159838106661bbc1f2848b0a22123c94d874d0ea2173ca0793bb02a601f402d874716e239240548e9b04b2496e671857b19793a6e3a38c170af63022724c48512220e1c01b82b307020ccc94d940f00b61e8445a87b11c92367407d84ed025939263d088b5104e24441c3803705660e04199837d016602e4033805b07624fec1f3860709da114434f93dd1a96024e177809296e31be437783e50a22123c3a687510b9e1d1c6e68d910b5613b465b49119c9224446e584871cb52446724838727762dc49f6815300fa016c3a380a90f3e231c4178d251c32396c97291f3090e3974733875b8ca6244460e83b707720d6c1ac875b089e) (ReplayFast.packedGroup 6 0x91c15392a6839f096c008838702a601f402d87470e62073c9dd92b701521e7c46387df105e1a4c3bb87b91cc24b9472d91f31cba4b5432993d3002a097413582711ac6039404a47b98eee1a4c008873100fa016c1c381cf27764adc054879f118e20bc0a987471cc24b9495d8e5d0f2b0224a014777a4be073a349c011039e0b04730847f0d4e186c73441cf8d260044398807d00b6073c6e480a90f3a23143c8825b1cc2396c70082470ee30ffc72c803f00e11a4e008873100fa016c0e78dc901521e8445a87d104b61a4c70092e5048e182c98246938dde073c37b83e50c6a3724008873104b6054c03e805b0e8e380470c92e5048e021c3058cf11b3207bc340826704d6499a108c0c50421073e0088731070e01f40e787810ee24fdc2208e0103ea4c3c349477180221cc40e78781070e00dc72d817f1c311cc60d787f91b95073e0e78441070e4fdc12d807d00b602a470087a1116a1f4423f805b048e4c1430386938d3a194635c8e68839f0f9422081cf1c3111060088e6084b70e1c120927f1c5108c615d8d8c80e70b846fd8e3f0e8e1bdc377874f07ca182c31a8cf118362be4122807304a6194c12b8e3316de4c0c14e40739c2a0aec6f44011870e1d1c247801108c6029c233846b08ca49749ff823100e6060e8f98e5c80e7119c23287770f9639ba008c48f070e054c3a3874d0e9e01cc369818305c2395c00886ad15fa08ae1239406802300441c3807303060b8472b87310d2201f40ba803700b637ec11580a9036e4b4c97c8e3a845700dc02d879f0f42231c45a882f0fa2096c70a8087057609a41c08de903de0c74122822a84b71d1c8f98e3302a601f49e983af1c5e100c71e4183891e0e1c3a6874f00e61b4c008815304821dc43498241091e0e1c3a6874f00e61b4c0088153006e1d1c0c1825b036a19446e5425b80e63724120848f070e1d343a786d30022054c03e805b25ca380412d86ad0882091c043860724ce3664135930c8d27090424783870e9a1d3c03986d30022054c3498771a776096e3a392e51cb6386435691f304b51a4e120848f070e1d343a780730da600440a98183090e372c3a38153002201cc24783870e9a1d3c3698241030647cc6e480c5017201f402d92e51c023974356824719ee499c329826b04ca38620c1c6f70dde39f431a844080e700442478387006e01cc161838103060b941938dd883070e1c0c180370d2608c496582a702fe380a349c03705860e0418e807d00b6122c2448e031cee091c15381b726ba02a49378e1a830700dc718848902fe4d5411887951c2901ce008848f070e060c03982e48307004401b874700e6060c0da8dcb1cb619469798d96830700441208073070e01f401b805b1cb638040bf8247054e38640fa930f0d4e1a7405b80b10d52499c1358271265501ce2448e5a8023123c1c381530e8e1bdc377874d0e9e0f9403986d300220b8472b863508821fd46fd860b0d0233c2008c48f070e1d343a780730da6060c0a9803700b61d1c71680111b964b942d1859f0d5a110426f85a523910046039865127764fb40a98387091e1d343a786d3002238b2328c48f070e1d343a780730da60f940a986f70dde18d49728e2d08831ab43fa40738306123c1c3874d0e9e01cc16183b38d461a9c31f86d680e70e1c247818305ca00dc3a380731b96168c2cf84df0b4a354a172c74d0e9e4a22039c38700fa016c17293f701521e74462879104823804123807285cb090417282a71c010b960c1807d00b602a470c8273057a37d42204241870e38b20c1c48f070e054c3a3874d0e9e09049dd82e505c21b4c71681831b964b9470c84830d5a096e72e865319ed060e0a9838704824eec17282e1091e1d343a786d31c5a4fb4008c07d00b61d1c054879d0f3e1e8446288c7116a1e443dc87df104e3864008835b06b24b9469286ad19ee1944326868d25f60fb438b83b3236900460a9807d00b61d1c0c18c1f000a004403882d104b50b9612080c5006e122c1728dcb281a4b7a172c485091609049dd80c507ca0e1c0a9803700b61d1c37786f905ca0df41c08383063a0c9c19985110d261dc41528823197a09646044771870e01f402d80a90f4222d441387b12556208c727877127b1208e71d84ed1b251a4e1f28e211c3a36441d8925109da1edc9e483e685cb121424580c5070e01f402d82e527ee02a43ce8441118a181c420869f0d52125473387a1116a209c02d8e5d076215ec1f342e5a4be09061f2848f070e054c0ba87470dee1bbc3a6874f05ca1b4c31a8691048206dc97287f50d5a38b46fd8e3b0d26182c2418cf10ca6346a3fac74719ee1a346794693818a016c6fd8de90d26182c122878284830e1c1728691018a01f401b805b015209043d088b50fa21fd41c08e57063a4d6ca0347f5870e0b943488e2d1c0201f41238b0f0c164b92348cdc91ae2395a120c387018a02e40ba848f05ca1fd4132826904d600cc1f2807d00b602a43ce87a1118a22d43c888270d22208c24682411c263a241238ac090471d1c22447f587ca1bbc37b86350e9a1d3c3698d551c491a466fd8de91c7e07c46f842e5818a0e1c01b805b09160b9405181b71b96382c71d837d0702091c1c1831d086a4fac7104435818a02e4134826503de09ac95342e5891603141c3807d006e016c21a8381063a))))) (q (q (q (ReplayFast.packedGroup 6 0x390c574822907de32ec0bd86992396062a01bc17f0292386401b8387064e0b7c97c83e502fe39743bc92e50ca610ee20584359cce37543a887470e9a173c73085ab19c50b7e37786f70c6a05fc0748e5d1c02396c9728a2d0c16194c16f4387a37e4e62193c17f029205fc193814f1c8d0c9e37780370dee386413092f90c6a380472d92e50c16194c171c22b05bf05f4619426184c20f9423d8e5d0e9a1d442e78e670e8e152c6b98dd525ca16ac3298ce284c33974733854b0456194c9724037806e05240bfc0111a6d00de04f82b700ca00441308d2b1b7a03a401b817f018d098601b8df725f209840088d43029e393a130d2f907ca1de404f874d0ea24be42e782b700ca00443a38d371cc2375407485ab1452031a120c1510a0d062e73080db1ba9060e0088d2d01b634f2038ce190556380201bc03700e102862a58e4e80e302cc15b8260806f1d341d28011029e34da008c037030601c400882bf07020ccc050929b04824d0a050c0a1002210ec0c140a18306004401b82bf07020c9c5568183002200dc15f838106664eec038874726864b840c5929b05bd004612080a101120e1c038809b0146060c00880370e8e36b46d882e31b5e0aec1be838104d20e0c18e8033086a112a171c387002236c46d682470e8e02848f98db9086601c4052809b0146060c02d82e31cae4cdc3c1930485c701c404d80a3030600dc161848506fa0e043518383063a1aa417140a184820282275c8990f5502861c380710136028c0c18011006e016c6d68db1048e02840439271057609a4135837d070207bc95a40a1848e00446dd80710136028c0c18037031636bc161837d07020e0c18e82e301421aa43ea86a30d3e21b423f84890c0e20ac6de93fb1b7111062458df6887739ac1704071806e4a5c01b8183088213ac120843b070e1d1c8f981830022016c37b86ef1b5a36e46d88247054e01c472b863508ea182c6d5890d26b910ee01b9297030610ec01b84eb857e0e0419380111b6510ee21d844184821102274d3af26e20e4419f444181aa034c0c18011272a36a221dc03708764a5c0c1803705460df40088dad054e4dec6d8443b84820e1c0c180111b6236ec6d6844108de11c42328dc3087636f2220c247002236ec0408183006e016c054935d0f42062c6d788b505861f4499c8380870f060c00880370df61bbc15a837d07020e4495e833e85bf122c8de82e484b7118c23693551cb501c63a391f3002200dc02d848504e64e8c01883bd249a36dc6d88db91b5a4b646d7803f01aa091c0388791118a1e743e680a9260a119c3038dbd0d3a1ae46e242318462369a120c037252d062e008818a8463194c6c841cf89d613a48da4183802200dc94b8db482ff021404180891a9a11446dd4153a53e1e4204fc47f24b101ce02d80810f0a4fea008c03702a6004406480d301aa035c04f817f1ab6374471a8083039e01cc0c18e30839f0b0c23f928d263505fe04f801101a6374a04fc01101aa38b403e81530022027c0e7817f25ca035c01b82310566019c3ad8d73019639849478e5d257620c445a882701a61fe46d283b11cce375402d83e7029a138c7314231839e054c00880cb01ae05fc7308d6325ca4c0c72e86530456004406b8e61081239a2115ce0125ca1d1c37b86ef0c6a396c3058cf08423207440d838e839f004406a8e2d0022032c0bc417f802203540bf847f24b238b20c1c4091c7905fe00880d71cc100460a98037070e073c23180a70306004472b82e10456096c23a9357046235e412382de8023060c0e7846300220e1c01b867d05860df41c086a307060c74354817f042223ac73587a5014e10ec12082e32592382a171c05b23d90906719846f1c7508461c38011039e060c0bf8463014a054c03e87471c6a0b94703824723de2ae412b8afa82ff19f42318037042205fc3498e6b1c3a11bc21d8e208307073c1208747030509060e7846304824d547358e5b08da3972120c4410482073c0528463006e016c3a382e3278638047338e5b048e168c28184df1b2e03ec9f187ad118a1e443b842e3839e118c3a3846d2589060e972847103061a5212dc1cf00221d1c74984710d2a47cc740422ba5de38fa0bfc46304e605fc30f42119c6a385415e8d8c839f0e1c0a9825b039e0b8c72b82e10d22084411582df80b601ac3a386f70dde2ae457d868d04ae194c3408af9264247cc31a4211870e073c17182e10d22395c12d801102a601f40ba803700b61d1c37b86ef0d2608441188df9048e2bec346868115f218d41f2877b26524b44054932724cd0846008825b039e1a4c1c382e305c21a4472b807d00b611f410880a9036e0b7a108c037039e03141c0831d06fa0e0c008825b0d2611ec23e838705c60b8434887a1116a4f54108843580b6091c21a46939c3e0aec34942e3839e096c0088387006e0b0c1c08731054a0b8c3bb88eb0f021e961938e528f03073c1618387002200dc1c0825b0e620a94171877711d6383a3bbc31d00fa381c19982e51b3e1e045b880fb036a2a7a171c25b0e620a9401b81cf05860e0418e837d0706004403e805b048e49ac3ea87cd10da23143d287f301520b8c0db86a916e21a8a398c037039e0b0c12d8011070e1a4c23f88eb0462388a349c03707020c741be838300b6387c043938d24e209a4703826b03de) (q (ReplayFast.packedGroup 6 0x27c0bf804280e300dc15a839106fa4a6c1949343016a054403881cd010205ec3298e57013e05fc0c58ddb08a235420bfc037056a0e440bf837c8317030c9a181cf04c2056c9b087b311321e8c9e78de7015105ee6d7815b1af505460088d2f1a620aac32981511a8d01c601b82b507220df40e680c3015e4a6c1949343039e0b1c04087471b1e36246c58d230d1e368c6c0846f05ea09ac0bd8d9100e20aac630825d183a0d9c3f087e506b60e2445a886d10261f4441988cd046610f44558715076e0ee4376417b806e0ca46c4929b1b164a040c98d4a80e302046c882310556027c3538d9f0c0e036c9398232806f390c008817b00e200dc0ba801104564eec95b93871a6e39746ea8e2d00ba06c40ad808101b235fc07b81671cc609940e38e6704b6062a132d297006d096e23793f0845701c401b818f02ea00440e793871a6e39747008dd51c5a06c40ad808101b20a9c6bf80f702ce398c94b81c71cce4f0c0c5c4e50f4d05e607b812a80e305e403880371cba390c0088d3700ce4eec70c8dd502ea4e1c159818f02ce398c0c5809f04564b94733865312fd062e0ba9387002234dc03380e902b635fc07b81671cc637540d8805d277638641598e61031611942d6825b06064e04329802f25ca493413280c3038e396c73384ed25ad096e02e831d069604ac17d87ad0d524c62115c085038e0602038c17900e107be0088d3480e300dc72e80850e8e01c415893d080e302046ea8175270e06c4700818f039e1bec3778343060601c470c86530c9e1954972809f1cc2062c23280a90f4222d43d88e430362004469b8d2502b6059c6bf8e6301ee04ac096831f064213840ce91b4839f017402f8d8e82a3020402f8011056e027c69e818308ca02a43d088b50fa2054411981ef03ea09a46984151856e0044303869f0d76351201bcdb51c8608ac1c28e5d006e4eec70c92d902a2073c97286531c5a1d343a3874f0da639843568c3902fa33da0e7c2c1039e11fc32886a2839f096c6ea81af1c5a03649dd92b704ca396c03080a90f4622644358e191a4a1d343a887471cc20b9424585cf1cce152c2d58435182e1624327865506b20d6c0e742e383f208820a8c03700220c9c69b8151105a0b8a0a8ce5d006e0c9c0088d3702a21d343a783931cc21b3420e844d1cb10b8e07482b30e9a0bec17183a4872703a415980670ea21d1c377874d0df20bec1d2834b029e059c11f85d30b320e1e1fc850c864f054401b82b309162fd2130c0db019a35a20a8c03727764b6400887470dde1be46e58d371cba38646ea8e6708de152c19392e527da194c519843504c2123c72d92bb106220bc45a88c7104e1e7c05480cd1b4a0544731850709c63a12193ce6708de004469b8dd52776027c1328e610316396c6af85ab00c202a43d1889910d6162427684e31b2e054473142e38566019c37b86ef0696108c205862b047d09962449354806f36d40bc8036845700440bdc1611a6d00de01b8e5d00fa37540d7822b26e60b8c73480111a6e108c7168dd501b2380402f82a725ca1d341d3874f0da639843568327010e05ec132826904d607ec1c9926682f70304062817a864f036402f82a701521e7c46387df1c3207d4329825d24422c52171ce5d002234dc733854b064e399c9728dd51c5a1d443a3874d0e9e1b4c73085cf0b561ab4672422b9c8638040088d3705c608ac1c343b3857a1a9a115c48b0e8e1bbc37c822b081610842cf8599039614321c3c48b0e9a1d3c0bd80c1076505ee3a887470e9a05ea171c2e3070b004469b8327884639a2171cdd5035e01f471680d900be0a9c733846f01521e8c44c886b0a9619f43a683a71a4a1d443a38e610b9e10d42d58c5b182e16241c287170ebe235c46d88d9119a232440282e323160d1c5e342e38c9e1d2a16fc4870c6908ae37b86ef0816108c24e822a84831e8c054422b8c621a720bdc59f0b4614b42e940379b6a004401b817b1a6d05fe02393c682f3004469b81611c85010e70f84511aad00de03e8037035a030c9858df72426372472e8e0125ca396c9be83b10c1605fc6cb80fb0456194c70c8179276a37b402180170eea231c3cf882501524bf406692ce84571bbc70080c31bee4b9472d860b0dee18d4171417f818637dc9728127037a1ed46ea854b0456194c0c98178806f36d40088d37006e05ee2088e68806f00dc1298179276a37b40218e0100be05fc9b992e51cba01f46e48087056209a40f78e5b0762182c0bd8d9701f606d400b8775118e1e7c41280a925fa034406687f91ccd05ee0088d37006e094c0bc8e5d010e0ac4134802502f606042288e60830303c423e80c682ff00dc04f82531cba1f8c730417b805e009437d86ef0df2053c19d8241027d00de37b86ef006e05ec1c381b51b9639747008e1925ca365c97c86530c6a396c115860b030230ca0bdcdb5036a372c6cb92f9088100de00887510e8e1d340bd83871c3200dc69b8e5d25ca194c721816102fe09842cf85a309ea102c2e94261802234dc1f28779087505fe2438260806f38640bd83870dde00dc00886f91a6e397497286530456152c7338e4302ce0584286849682f736d415b803702f6122435386191cd105ee04f82b70df61bbc1a192d90e8e1be49858df70882118c2888e5d1c02396c7338d971cc20ec4276854b1772) (ReplayFast.packedGroup 6 0xba41784911a7220e2a45ac66111692436169828491db19843ac48d980fa02042b6857111af28bc45689f291ab1df42b348d3a64a461a468c53b07dd233e0fd82629193020403d88c8919b020403f88b291974e2444848c989221172463c07d00f60dbc0ed81a6918b4e248c348bd88fa128c06348b5810201fc33b8a5b14da22ce2ec865c91631dbc3ac436586020d92457c65d14d922b625585529157020c07080c68893183c3a584489153014c04848a787d2054c036489d807e0fa444dc15300dd226678084592085224e0e18105030d06262ae81888ba3150c2e5c5d10eaa172a446c10b030d222625b856d0b160ca2443c0ff110706ec0c3487d84420c1c18b487b839a1682312c62508d211cc8ab4625a2de119c8ad46218c42189438143c7878e0f143814805809e201243ac39f0eb121ce06284a486ef02bc1bb486d860a0c52435c0f11ae92196243809e90b700e4037485988d21e82428c0650392031a423c655092920fe15b82f4907b0adc35d82f89073011c0484835809e0242419c2b5039a0602413c1cd104d20c61d683e6905f03f409f482d89162072413c2c323b5005e8f48016904b02c4057837c852f0a5c3ac4823868a0e0240fc1fd0441207616186a490370eec04f480f837e0dda406c31d26a5201607080908fff0eb41f447f988f6027a3fac66b0fbd1fce3cf85668fe3127436b47ed8cd6158a3f5c2c306f91f968ef85f28fc721742a647e181ca023a3efc5670fab1e7c1c543c187820efc38147d1836e1e821a0c7650e890ce619c86f506811f3602f8d9880e711b403947cb8a2625fa3c1c0610f051f2608f91c48f8711a49f247c181024f4a0bcc1b102f11ef60d893e28f73119c97d4011802223b2036c05b00d901be02d806e8be71c1c2f9425d80fe09721f5c06107d50fa603083e887cf01841f343ed80c20fb2117c05f045d08ce02f8232845b017c116413180ba04c2096c05d025904be02e812e8257017409544cf8e12133a266c7090999132e38484ca887b020421e47338e0a1cca39bc7050e6d132638484c884bf01fc12f45f58e0e17d22f7c7070bdd17c638385f08f6b22f445647b3917a221a3d8c8bd0ffd1eb645e887a8ac723342b147ab919a20e23d2c8cd0fd51e8e46687bc8f4323146b7479f903a206a3cec81d10191e0640e87f08efb20743e1477b90ea21ca3bcc87510c91dde43a88508eeb21d441f477190ea1f023adc8a711251d2e45388888e63229c41e46ed914e21f2222c8d908891a5646c888c8d2723644414691901e2272347c80f10b5195640788468ca321b444d464f913221aa30fc89910b115ae44c87c88883231c2204569918e207a2b3c8d50e951596469874a8ac7232c3a544ef91921d2a274c8d10e951386467874a892f22cc376444b91621bb2224c8af0dd9111645486ec802f1df400b44418eea005a21dc0fb086b017495743fd810e48021f7c7652411025e04180968473019c11c43b9811211121dbc089089108f6033823c8477019c11d423f80ce08fa134c08704d1098e043826284cf021c13343938e8e15921c2c7470acd0d6e3a3856886531d1c2b1413f80ca04fa048c0830121023e041808e812b020c04a4189810a06220c3c085030d0636042818c864f1d1c2b540438866010a190c01126990c0e390920c85cb00446a14265802234fa130c0111a75096e0088d3884b300446994231802234c2115c0111a5d073e0088d2c831f0044694418b8022349a0c1c0111a5505ee45387ec82a3035499f40a98a5e1c8c39e40a18b7e475a04fc06907f9024e2cf85a1096e15a2038c7550745010e01b86fb0dde010c0c784e8808700dc94d82b500860e041bc80c300e24a0493882ef0d46395c0a8818b0126060c9cc4093806e010c15a838101860de4038927105de1a8c94d928102a2062c72b817b006e0ad40218381039a13bc05440718086027c03880a1006e13bc15a838103921d1c5e581ef039a4a6c57d80931cae062c67882291c1233842108e0683171bdc377862d082218d2050c09f273200dc15a8043031501c604f9399006e0ad40218381039a0724277929b0ea21d1c377874d0df201c40508d490462057428585cd24b5028601b8381039a028204fc037008613bc0f7809f039e024e0238037056a0e0406180b506f2495c04986a2839f37ac72b409f806e010c2778db300861d4401b929b039e13bc15a8381039207bc0e680c306f21d3470b86531cae027c35185cf05de1bbc37c8d49046208ac0ae850a8463392c0c98d6c84571d1c74d825716d615ec5af41cf806e0ad40c5c381039a13bc05040a9814236ca021c0a90dde1bec021818b067d060e3a3818302fa4c520c5c6fb02860c5a0c1c7f50d0633c20bfc80f106905ee34087f4815307bc021c037253605fc01b82b507220df405780b5008602a40238090815300dc94d817a80870c740218037056a0e441be81cd015e4a6c1949343039e02040088d2f1a8634c423782ab03ea004417d82f504d609743ef8d45118e1b243cf8183015101c60088d2d00e24e62021c0372536010c0bfd28102a205ee0ad8d4882a300446958d2d00e3064c6934043806e0ad41c8837d039a030c05a929b06524d0c3a8874d02a201c402182ab0ca609646d68e0b1cae152c04f86a71bee173c1fc8e9a808700dc6fc82af1cae))) (q (ReplayFast.packedGroup 6 0x363e8d887329b1b0fc401a4d7b80ca35ea6c5c5d90be536061b682d3237135fe3588d7d8f1222fa44dc89b07cd217e42f854e8d1f1484347879a9af701a42844d798d221f9a6bac2b505e935ce3bd85649ae3021c15d80c69adf0afc11c4d6d898e14726b1c10b24951e9e02e87a69abf016401a4d5b8bce355e39487029aab070c082813e9aa70acc17c42fd8ef22384431875b0d02195c370875c85ef0bf405882f696e32dc48ca4d518a8617320cfc6f5033e48926a6c2b50701351628a90fc90930d5c3b4872503d20e941d482b5070207340e4884915d315148f8484983d20d5c39c8ae8903b12448fe419f833e044439287230e161bd41aa8123062a20741b588491a89352e11490829a8b08341aa874906de0dc45c98bed165215148f8821b15662fbc11485d71a9221dc349860f0d0619248c94849981a0dbc5f48d47109246742bd836f245a2e4a606c36f17cd207637a8355062a048c0cf81110e460dc41b5881d1a8a30345398b2c981b1c8c0cf835502461bd418a837106d620746a2820d0222086c53987230e921c2c6068d4910ee46743af868d182135262eb85f09a8f12a428a84ca9a8b08343a48bf91656086c5ff85d70be234ee43b8b99a33a4dda40ec36b06e21da437a8355062a0834091819f0e4a1d243858d45043620745ff8bfd0bae07a42f883a910ee0bbc8ce8d47180920763858725033e0d5437a8315041a1da41b583711a8a086c5cc8721042608f43918d3b181607a440e4b998e922e5c5cc81e90bae0ea42f882ef10ee2e7c8ce8d478d061d7a69dc1111a7535163b48b310a8a07a48f883a507520ad41c080af039a4ef42e54d3b895208341aa87490426086c11e881d03d22aec61182290bae17c443b887f233a1a4c3bb87610c22138c265481d8ed20e941d482b505de0e0406181cd0392207469d8abb185208a46a1c683212534fe307869310ed34ee2a28ae923e129ce2548a729797175c93e419f86d6067a5cdc77b11c129ce28a93770996213446e419f8e42067c0918c00833f1bd4912819f0e46303c2548725173604442658849233a48b43918c0f0de615d42bf857b183630942b683930ece221c2a085cc833f067c61b87250a260dbc5f8876906a61d145398c2503d20e941d482b5070207340e48ae98ba2108c0b8419f8dea1cbc5748c010a3630941b7837117e22cd41a881e90ede0c541d4821b05de4e5c3258f27033e40da574c6f515d129ce37a8a73186e146c6008ae986de487c5f84a738e46303c28a8c01024629ca53cc5710eb129ce37a831706a60dbc5f84a478ae213524e8c7250c861d9439f48d9896e0e4a464c0ff030d1176340875e8347068c53c8ae9179611743b38d3b13a2291a22ecae9119211745398d3b0ee201ec03e81a703a21de44e88a4711b228ba464c77100f601f40d381d10ef234ec4e88a4711b228bc69f445d95d21de43ba877100fa020403d81a703a223244e88a4711b2174c247845c93a31dc44e848c995d21dd446481a30a8a29e269fc66d14e527460d18a7900fa01ec0d4811113a22c3e37a922495d32ba45e5856510162f2c03e807f0dbe2c3a69ec4d50dfa17f269dc1a30a8e29e269cc4b109a923264648a469a6f0d9c1b04d3589161a924e8c1a314f2231c90c89d09a671c242744d318f5a2242697c7650eb134b669284ce9a57305c22f4d2989d21e2435a4d278dfe180a692c7770ac9307e3b3875894db15bc25884d68347068c52dc8b92489068e0d18a5b24ea29b4466c665119927ce42588790bde1b9c26448d787a2117a2aac57f0aa9196e331865a915f12c426d41a3a48a22e493a81a3010201fc3308677183e29ca0d1d2451172200c4578a4711b21eac9c481a30e0a020403d8ae909c2117c1e788d713e5346e10d831891af01f404086f90e8e136c46b48afa48a22e493a87ab1a362ba44574ce38c8a17f2457c3cf19c6020403d845d119229cc32285fd0baa22ba691c3510635346e92288b90f56020403d8ae908bd33c6395833c99c7020403f86610cee29cc53688c9182e196a65ec3db162b12bc26c4ae98cce29b2517c76b093a174a4d2c4e90eb6197245ac4af09ad1fa634a87e88347044403e807b116a1d240d181a892931cac09c833c83471eec9a788b50e9201f403f81a3145e020442e8b150aa522d65e581110e0a01f403d85650ee206a20d1c70515d2068c65e8a73116a19e43ad894906e213a20d1cae90346291c2b68747134a27ce3ac876f06de27424d2c70509de4d3c4f989a499c34e243994cbd8ea62ba40d18a470ada1c34040807f14da1a0432d88910eb649d49c488df11421d742ba86af230e123c28985c8983f29b432dc6810cb52ba633081a3148e15b43a3866d14e61dac3ac49f380fa01fc1b041a38222068c09189f30a36020403d8ae911724e7c3d5884b09961bac60f874908b9307e03e807f161d2ba60918ae913e5305e34a883698130f6c8fb41a38346048c4f94bf58af215425dcc8c510e1068e5dc81a297970dac4d24bc7909a132a5dcc5ab0a361c348c38b71916e46743b048af810201fc22b88ae962b1bac587c36313492ba628d87368347146c38681a3158322e48c341a3822201f403d87a303452ab63b68758953f21bc438884b2712132c371918694671244518c66d08b928b62f285e3006925fe34a84ee85e3) (q (ReplayFast.packedGroup 6 0x2d404282550a9205f42d18fe912d2095c2bf8a1c92d3021c0428fca84ab0d443b7825504ae02240428a370ada0d6c379919884ab02dc05a8087070242b200bc01706a2256c046825504ae2a1212ac083010e3c3a00dc01704aa0d4400d8de5147e3a044ad48f18c7617f2362c71d0bbe46d208ac7091be9006e00b825506a202e405588f1094a006c32289688037005c12a895b022a23c405c80ab094a2a1412b8675140a1c241b4830100361b144b682c7235d25b63b686cf0cee29ac1e885d906ba17cc3d688068d8b1db41a880b7016a1afc4b6401b802e2a1400b8a0512b60d44041802d0036021c12b8a290cee1b1453583e307a242a413e8f10945308344b48a098bfe262e37f831491e30d4400b825512b6296404388f1151625a43228e67150925a64928a0512b600b400d802b14d60f8c11083d1041e41a2478c08709222a1412b90b291a7083c2fa425592d2234c1a882551bce02e405a80851412166c478425586a209524b4c35112d2095690d825492d3234c1a8898b1bce25a24c5cde7141125ce2eb8707236925b61c083a292d315e450749378a5e37ca494c9291dc6113476f492988a2114c7cf48e58e421cfa469c4df06a202e405b80b511a6166c1c088e521fd23c60be8fe891cb15ec2bf8a2891a70d4426f825584aa09e63b4827884ab02e405a8089010a1bcc2d08326822b005c1a88089010a262c49483691bf604544b9825512da37944b287090aca1ddc90d896911a6351c2ba8111064e1c0418b48d39bf60da438485650eee1454254843703a2132c08881911c0d10de6b985b084f3151c3a0425582fa379c4b98549125237ec1b480b9016a02142cd8969276215dc3bc8dc10ac9045600b898b06a204540be88f1125105e62958df2822b1da41a880b9016e02d4044808512da15b4444838506b60e0437987411b6a0e9200bc351028a0224382893706d209e45278dfb12e63a144b2801712da22244b487110a2e234a00bc9651bf623941b48705010601e4043808502fa159c277877d10ba22b404684371dd23b740d481a704aa0454089801702f13a166f2896d1d0305f4478c083010a23c273bc1e902d939be45c87329cdb07a41d44a4f926e1c146fa8279149e1dbc1a880b7016a0e04735c1e9074939a68ce875e9cc71b9c18d81110999112e2258e458eee1322712c6770eb124fe21c918884f324dc1b4870506a2051413c893f1bf625942b384ef1bca1df442e896d02fa4ec44b48e2501060214293808d1de93896289808d0352069c0888e1d83a205b270cc17d258124fe1a889370e2616941b487050cea158c45c9187127e37d61808e24927f020c0428df51bca3874478c08d1dd509e649b83690e0a0d4470b851b04f223c438991871172158c334867314bd23c628d87051cc509e6043851b06d21c14041808511e224fc73491951172158c33086691c321db43ac8e451f9609e47754e69810e2604733c257216924fe1b48705127e398e6fd89458ac622e439b493f816e00ac11c83690e0a02148ca88b90ac619843348e190eda18dc3ac8a6f1c8a08a47e448f18a360da4382893f0ac622e48ca88f0927f19a448a4937925224fc49b493b8a62142a49bc713126e0dac73387051cba158c45c836b0e26398c8c3817d0a2e251449d4e678e0a146c8c388b91cba158a49fc3511bca24fc05b80b5010a05f41c08fe09cc71c14704ce090acd398654f85b09cbb199c4a74e318106021c33d8e309cb714d426a4e598106021c1778e369c9f1d5c14e4e4b8e261cca724c727070d391e2b88523116939161b4870513023874389856f0ada37d433a88d29bef02e405a8089010a37dc2d083849c871c149b74e3f8bb217c270bc0b7016a02241c080369bcb0224042856f09620d6a0a2c0b7016a0e040a24dd9824e0c920a2c1450106021470b8fe102823762309c6130e0505160a581451bc938ee27487890d5d38de33c829c9c6b13a437685ee9c670a7405b80ab05f538c610d829e92ff25fc32c4e2f8e260c041928e030e6538b6998875e9c4b0da46e54e2189d21e243594e1d82fa28da4a2c089127e22244a24e1b8dfe0c6270cce1914fe19bc4a74e198cc619a44a94e17810602146f04e159c2a19ac3328a7e9c2b297c3318a649c2737647f04de5810602146f1cde31bc938163898e049bc7378c7a581951df5383e9cf87fc9c17481c46e4de59bca3f02704c79d2581381e04180851f7e3bac0cd8f449c0b0c948c38e038f1a230a700c777118246526fdc669130137e62bc854e9bef022404284b706b537d64fc851b149d1e2e3c584ca9be71c8c3a04df18f6a23726f7c0b701560be26f6c78909d12f1e5e384e09a4b34942644deb8e0a234a6f4c1a103323d126f3c7230a661da43a04de59e8e066c7764de38322064c76d4de19fc23c7c0ca8f529bb33c7c0c9902c9bab0ae4100823a9ba70acc6de4dd180a6023a6e6c6690d1a158c46d8d9e9b9719a412b84ef269e0d72104c20704121c0a6e4c07f054a4e2a6dec1f9047536de2d080af0949361e6c3843c877f0efc257863b07c536d62de85a09b6703c42524db181da0e6c17a4dab81f61e9a6d4c11f0635369e22684591e513696071828d011d367e38a875e9b3b03b46cdc1bf018d36660768d978382031a6cac66b1a910b5616a88b69b2717648d94d918bea) (ReplayFast.packedGroup 6 0x4bc63738552a5df1d5c3a992e4a5db182c31a81a2a5cf12442d752e58a6a1722971c1f904714b868d68284a5bf149426a52db8a62142296bc20f0ce6352296ac2b3047d4b4e263811687370e6c0f652d183f208f2967c701067d20be3c8806e87d70eb41f546d5905e05ca350c0e5012908b624282bd0d41001e003822c83eb07d436a4c0d86d63032966d119225a194c85a52cb87a2362a68ac66d0cce19c468a52c98ae2135a962c0f101da172a95ec7290bc218aa95dc0e905f54ae63958503067d4ade1e88caea34313ec8d052b58b5a125241cc0df10714ace0fd8220a55f12c41c952ab838e2322953c5e900694a663b686d287fb08041fe50a9890642a294bc76506aa1cfa947c2f50cf20bea946c76b23891a7e0e4837e8d3b1a74062869ea5131a0c3af88dd0f621ecc943c3230dd2183a69fc5d71b2a1a0c69f5285856608ea3c2c07d00c2138c0db878510614a0633885ee94eb1c3c2eb8a750e6527a694089e90a322792940c51b0a2e282a93fc671236549f609687af0f52045a939c86f0b691e0e0f887829ae735cc2da52718abe492a937c5bb0b4149ae0d880d90f4d49a66bd8a0aa4bf01940348509017e02ec536859ea4bb15d416a525b8716496640a9251a7124912910c38f0b6a1dec40c521380ca05ba906c1b909da04b2904c11102dd481e03f81f50881480603480670e4e18c2008c575017e02ec034806500c6009c01186f90dde1d1c0c793a3249a14442768011140d47de3c4879f0d621d241c451f184ae462a306c6830c1947be3418d9ea3db1c448c351db81aa091c15387a10f4e1e44002806ca3af13b412388fe9f7f3efc47f51cb89da282a8e4c9b705a627ea16ac2d52489471633c87588f07090c3c1425980c6471412c51c7836207728e2c0bf00ce018c01393a30087010c13051bf90524c448f49317001a04b28dac5d90cca17c28d7c5e10bfd3afe37e86f10a193ade75f8eb6a313076c4ef46338bae17ba317c6330de218ba863c247218d456e386875ca223137c2d050a98abe167a84dc0bf004e0ee26d5c1b51b55229e2b78758802b212c43785b0800f005400388a6a13319dc2fe48d38ce6234a84bc2ef075121ae2a3886a9f3f3e7c47e50618e4a0d344b44f298cf61d62435cf2910d53d2e25484c890d721ac1aa912290d721ac247806900c63d2c480842f0c92124448c4f4ba12e0d4c3b487410e421bd46f99069243e41847a28f4b0a2a3e7a84bc06500c60d548e78170a0d31c941a48e8ca0c3019c794908ea0870b5c1c7489d875a22727dfc9bd05ae287a788c0bf017601a403285a11e22167a7cfc9f10452258a7a5c96f045229127a3c96f148a08a4480486b86aa151c794806500d214240339123223a44447c6908f09ce21ac39087251e8b28544b3822911fd21ae8918069222201947c684e70a1202f43a0874307de1da450f89bd10d623fc16b90d09e5302fc05d806900ca16842cf87231e2312dc2864f0180c63b2277dd1110c1644aa77ad22d1dbf0e2476ec79f11c53afe1218ebe9db7019c0318eb320f6092482d4ed3848e09148304e9b8cf6086c69383149d1b019c0328305067d3a2633d86049d0b091476947cd8bc218c20bbc797105205da3c1c2a70f9908b63c1822c9d030afca064e67816602c43534e07877a4d8a067c2a9019e4c5a6fdd249047104c60da80fb026137d61e587029bcf157c8f946d5855608ca368c6d10ea61b526e0c84d102936d63818d71890a0f2c1dc4a8b89d21d6c32b48638eb6218a53ac8b910f217ba524c72b0e051fe621687f90861285e2ec85ee93ff0d1c91d488f837e35c217ec6630af20bf437386e30a9b223c32b42fd8af2198c17e854c898b1b9c26285f293030dc44c048f18bc223c24c2c77510fd260633a808d12fb13a4398846092f31cac283411d8612047418c454d8af215324b2c67f0bbe195a48ac3d707be00d2487c67306da083c1678288909314e4536473980a6025a015c01706a202e405b80b5122a2614015890f07021a9c13cc683220500ae1a88017122a26143b4802b12fa09e44bc87390bae19ac6ca85ef041a0c5437a83d10e8214ec4b2473986a2005c48a8985005609e44bc866b12fa26043b4887911420d4405b80b507020e8c16386b084f338c400b402b8056245405b8351017202d46f38a1704f221241c085a1149215ec87f402b84520d4448a8279002e396405c80b70d420d4448a8985005608e40a280b5005a1c8c04f838121321ce47bd909b212a425c33f84e71439261672c89851c6239645328a750ed229fc2ef8e15151621dc6a485ef041a0c5437a83d10e8214ec4ff4a8b94ea29fc2ef871d123a08a43498a6f8d1a183a48ac0171cb22454718864a949f41dc84486532125245605b802b0472005c72c8351122a261448e8a2914e9245600b8e5906a2293c48780b9016e2454350867f2259293e00b8e5906a202e405b8089010e293c85a91190d4229bc329912c949f02dc00b8e5906a202e435080b7005608e4514912d130319fc4c04a29845242424b6c72112d31da439f494f89221ad24a5c3cf09b124b61ed842c802f005c05b8351125a02d4041808d07023c7a12ad0b51e4e09c4869401b889a421200bc35100361dbc00b82550a8a1d044a780b9016e02d4390894b0d4e0e04346910284ab0d443b781790172)))) (q (q (ReplayFast.packedGroup 6 0x1c5c256857f10bf217c3b043ef8a8e0fba6b3c0891acd524e3d68d94a9230b3c56e54558c925152054c64101514f4e3b2872506924f4aa47c111271d5236391852f07dd522e02a82e29ae712446b9548985ae1ac2a43c20d06294bce297874284f71764358826f04f64bcca42c5d90cb1477e8ef8a1691030a1c3c08880a907177c38e867f290308a4307547f8906166aa3ec03309814ebe9d784e0a73b199c9ce547b9682083c5655479878e027aa3bc70726d551d697885f49c8b0f4472254738a161434243859ea8e30b046fd546f897246daa36c647015151ae16982d1158d51a608883189c430b4c1b68e208b5f21bc46d85aea8cf0b4c1688acaa8cb191ca2a546385a21ac2a30c4b90e05517e3409410a8bb0d2491d545b90ba153aa2cc85d2861515e10f83188b5f1c5c2bd85aea8ab151c1abc35723a9514e2bd932aa8a30b5c54b544f85ae2a72359c4910d65513648a85fca8970d3c3a1544987be1802a23c2d3288d3bd61678ef4a88f0b4456654458d021c643ae4e998ac63a62a21c4830771510645f874b0c1d50de2f0943699c719dc671543fa6e650f61608238a8770fe421754398bc21802a1bc3f926e54dee33b937aa86b19dc30254338cea199c5ac54318956469aa17c6810d5d355e2f08d569bf312ac6fc542d8cce19d45bc52898e324a222cec1410b3950ae1678388a853120c2d0542789523492a12c4832835508e2ef867f0cb144fea11913f0b5a40faa11c5a90b4e40eaa10d03d227a16ac8a1541f818a02cc17c541d8562098aa0dc3bd07715066340915a85fb10e417e4b8d8cce2e32974c05d25d1505e67b866916e5501ea0386690cc62e42a0ac6670cea2e3aa09d117220e114c7924edf9dbe1d7aa08cd7f2489503e34086570dc21d7aa06c54723a5005628a8014a8170f2c2fe54079a4219bc5c74b8d8cda19d45c643b7877a0edaa02c7290bd21c0aa01c57f0af23322a00c11103514ffe33b85e10c6e17f29fec7270e054f9633293e4a46b1dc491a53f987163b7491653f7859e46e297dc67925f54a3e366928f0da14ede33e82c70da54d5e9ab85069b1f19946c78a16a4ef4edc93b93eca7e719cc2b14e45942e21fe722887ea7e312ac9e5c4a9197d16be3ae93cb0b5d4fbe33883d11a494fb634687150eb94fae1e889f2a7d3083c8d953e78eca19243a253e58cd22d129f1c4850d994f863d68d48a7bf12742e853dd8c92151c3a253db895211129bfd37f10fd4f662bd875ca7af175c38791b2a77f4efc36b53cda79a1b5a9eac729067d4bfe2bd92fe9a4b1c2469253d38c7a1cfa9e8c72b027224ea9e7c72707f2141a4c2c45f130a17ca9e5c48f0cfa1b329e3c70f0e654f160288096a78719f49a24df5879237d29dec17507254ee628b851b19814ede2ef868d0cad4ece24e86cca75f1eb46e3539d8ce219d45c0539ba35a0a1a9ccc08d0aca1dd422f53958c8a17fa9c8c05101214e360ed87dea70f0b1c14d538588f217229c0c0e501214dfe3bb84cea6fb18fc317537b8bc218dc2ff537988f20ee29bac08b054129d63388a74802b15ec00a8d46a6e71c9c3155371878612041dc536f884e0134217536d8e1a1c546894cc58a2e33129b5c5d90cca4da68ef85f0951717643328a8aa6cb1c9c31a53618e2e15fc999535f81860dfa5dccbb90b61231638688c4a6bb22443d68a16943f29442bd8a1e86c7483c1b1535b856209a29abc6fd0c554d5625c8034a69b4ee48c348b38cca22ca9a4c13925b54d1638c875ea6871c9c2835341a41e22b299fc4cd25e31ddc43f49a5934a1b6c36e865d10c6154a4d2c4ef134a2174978533d87960ef42fe533ba6564ce692888dca66f12ec01a53358dfa1bc428353218c721784990532d83b606aa995c7150d061d72994cd950d62090c3074cab995632c2993c7230a5e141a992c0f105f54c86390862a99571a0c655531fa19a40842d590d0a637151c21353198d021a3468353158d021a34656530f89761c0a986c57905a94c2e686857919f14c268ce922ca60f199463353058a36133a981c6d502e11fce01280bd04d10e363f9838c9b2719946c951f9a3f21cda32fc5df0d1a197a97fd377173616c26e0cdc11a8d24464889194a5fb087430152fb85de4a6252dc56314b54be63358566a5eb176496c52f39a6217c2976c70d1c854b6638691b29197232c32d52078e0e481a969c2b904d14b2e20486350c95497e38a822925114936340837aa4834e843af52078cca17644d24b718e322dc2854c04525a53a0606b92b49cb712141dc478588e61e12306c7150c1905de06b8176819f01ec0674db788fa36da039c0d700e51f2e09387ca873703b41cd4dc78cca4b2a6ddc36b248136be02f920685fb1a0417e4d9d856a36722aac4ad0aa91fc63b587f08f87036c3e147c188e21f026d6c5711cb5362e0e390a89aa7071c93849659c8e497a406c76d212d09ce3328d8a84c30724740425b8cc6259212cc0e91aa508ae03e8747010236ec8f98db900fe36bc9dd8dad04e6371c37b86ef25d9060e3a3818d00624a540619363038a00da008c025017a09a401180bb249a4b640328063031e060c07d806904b6009c3a380bf26c60984236825900ce08ac153801105ca168c26f81b5006e4cf49a2880d070105e63b381789cbb19d472e4189838e0622003c60b000d) (q (ReplayFast.packedGroup 6 0x4aba93dd27b04654ec676e94f2a12b1cec4ef886b0e4615ec4de4a4b9e96292c2da4f7b80d2019496d89669e8f440c30590f69afb05f49d84a558bae49fa528c53d14d9292e1e7848f0851281e39d857b0af2281a520c3db19c5282e28d8bb8938f35f4399499f89ca139c8b549419d66182c762444585fe1112480c6831f4d1cee480894114aa41a439d894114aa192494b899f0e76250452a948d141621ac05e80bb00d2019c032872106fe3d1c84a84ed1ef5267e39d894128aa29524a0c941138e267c1b38a40948b13b444d4a418e76292c3228a4114a22914387873327121c1433884e0a7d30c0419149418e76292c3228a410ce2250433c8a51148a175c38780ad003246cc10680912a0125065288a450e76292c3228a410bae1c3c4a0867327d151b633c876d05de1b3a525ca4b27db4974034806525b5292e5288a450e1e1ccc45b919d017e02f403480651416292c353868d27da3ee4276916c94a3294439d51cb9172212c7a54a5180d2019c31f95070c5d25be3948e8c8e771cec05f80bd0d451cee39d8a5112de29544359553148a1a0c3b4806900ca555c520864728da3ee48e5916caaaf554c52287152aab1a0c8f793298bae19ac46d88dd11be21e43d987892651554e03480670c8218ba4b7ca5112de49a45224eb985a219bca08496f94a2019c034870d248a22dc8ce87fb1d724d9450586350e521cec3b0899f12de02f405d806906020e0419284ed06a243da75cc70d00ce01a4317863b148219ac03185d52366292c34094110492090c75c473b94a2271c16b873b00ce01a4317863b148219ac3208a5528221a045255551879e10a239dca51138e02b405e82fb148a1cec52a92698e1e1ccc45b8f85a33a47ba39dc2d72aa201a4032886b0aea1a0c87490d51f0a13b439d9268aaa301a403390f321ce182c840554f8cee0f6c478554d89be27a4500851514a908261048268aa97189ca704d3f8e2a34fa0bbc46702ed1f2e0e887caaa7f1c8ca9f46258aea1892a5bc665296d285e3328a16aa4319eca904d398ade34e28cdc725233539f63a38e7d1cae47cc01b477f80ba1dfa8dfc05d237d55260d89502aa8f00fc037489b82ee47a43de8013000a226a6d5c07d1b554fce38393f2aa8b2e6c3b0554387f214c421755418e0e158aa9fc52b0e7954f61fc92daaa770b5c8dc536781de4d9aa9cc5392591366615b8d98aa6f076c2d853cda79a1b32a9ac6670cda3482173c2a1053e0b9c13455338af248b2a98c0c101861a8aa97c13d067d4c3ea71930e821f1bcc37a810eaa5b178c1ec85fcaa571cac2865529a53600daa93c6ff0de20cf2a92c4ab0999548e3948630aa43179410a85fea9bb1a6c1345403a8065374673551f9d82091c841551da1060914760551ba68e00daa8cc5e52729545e25c83cca8c31caca30551583f2490a6adc3051ab5544e8378f2704ee42d2259c3d90966136a9cac677272954260449508aa2311f42d0550f815602dc17a550d815a02f417a5291818a54326bac0c1252120964128d74aa1b02cc17a426783f6099aa85c1c5249554261de8034aa0f19f41bd550595ba08a464d550381ee04b2a80c2ef054153fe16183808c4b11bc31254fd857609a2a37c65304b94e8e9d18036949351bc52454e986da53a2a37d30f28dd50ae1b6942aa19f3b2c8678247211952ae05794aaa9f704e49218cf129f30afc11d5429a8520d6aa7bc2c30d4d53d62768daaa9e70d9c1c554f186ce4b02524c305149153be1b492c0a9db04cc0b553cba94a4f2c64b54eb8e52538c3814ed38cea0a2275ec7091b99382e38c8e0b24593ab675e8ead1da6416aa74c2cf04fd539e19f81090e054c3e395930ea9cb0c1c1848034928b1c144a254e38616538aa6cc1cb02e13af6a6c8ebca9c70c3401a54e1858208ea8edc05f23b5537e87d85ad205953762bd8cbea7430d9c3b093a106c1536e08e8319060e00d2a68d22d29a21d82a6cc24904863aca488c3671221535e2bd82d4a9ab3b3c86982472121534e10d82a0a4871cac92154d18e2a2f7a75ed07b1da63af2a67d0ff0a963f82a66c7b111b9040608081030e0552be38694aea99707042d054c9837e0df2a63c99f0af6265a8fac301045247d2a62c1070a19530e58382291a11530615b82faa67319b4721515ba672456a40eca87130e295438c866d1039009e00c802700c601a4a5fc3e3085152f600c802700c601a41f1842ca97712aca5854b982aa10a21bbc0b106ed52de2ec86569acf12146b354b58e5218b2a59c543145d52c6a2d84eea95f1c5c38c8bc48fd31fa414254ad9dba1d7a923c7210ece150492354ab8166168aa54d33123dd529e46d875ea94b12ac2568c8ea7ef0db49fb486390c6469aa51c5df0cb1528628c8c86a93f1c9c38192a78bce4a9a42ad405006913c642a84f0918b4ddc46288dca93b146428d8b4e9deb0db477a51b18cca46c2a4dc52511694f6e9ed8876a90b0fe421354598f4a204a9fec4b90bce4ff29b5c4b91ab538fe3398665171d1e2e3c5873684f7516443b42758ce61c1c13a856309de4dac45086950d6209b4a42427584f6228443c92751c7e09d4a42535da6ba52129d7c707275d46c68c391b11c7d523e43c884b1c7e523c2654dc7a5e2371a3f1c7e310ed39a6734889ea93309043278588a92f0d2432091d2a92b) (ReplayFast.packedGroup 6 0x591e1a396472c8959262f383fb0c55591e02a804b02dd591601a811913fd590e33684e09e2f0c141a392429e130fe43e64d9783ce1742138c0890906365a136c2711e3a3c241368f16ac831d4c1d1563f8e520cf2a3fc1c728fd58f63798701067958ee17783a2ac730f641f084d329b54e661b8867527314e6e1b88675011a4e6aa11c663284558de1ed84d90dfa338ab1ac67b0c054c2698488b699c3338440a563384ae0c041b4835cac23145c264c4a907a213229f9c36d27e552ee10c8125063142ae38494baa0cb1bfc378833a9b370b0c6cd505f81fe492a13bc0d92c6509c613890ab04ee4192138c27d04e2417a42cc0db10b1530628c851b187d0ac61589610a5ab1aeca6041f1a6464b52036c1f1007a01b2924d2490475577e1d895deac670aa498b563188ce06c42739631001e57eab18c1b109ce46fa3ffc4670ffd58be2af85a2ac5b120c2af9362a9eb11cca7a562b82160434b14c6230c521c0ab13c1b324c9589623a860b07d1588e34187c2ac43034c037546f855a51ba8dfd1bf07cd587e27395faac37586c2e9561da5061a123c7c3670f1d586e3ab86d6ac331edc9e483ecac2f47ac097561589da0fb2b09c9ff25c5584614582f8ac1f072409f560d868e23a2958c3b107d101b6958806c81e701dc079526588d24992b05c06301d2031a937c47f24dd357e1e08d5eac1302c405986a49af3035c036425d855a09746bc8696ac0f120c2ad46138c2e184a7b7cc670a3631127b5cf6b0b4e3dbab02cb3d1686146c5a64cf1a9c633c2b01c72b0a15580695b8d12abff06c4273812ea56b119c95a55fd80b20f8a96ec0d7092a4b74037522186de4882afdc7a7237e57e600983e6abef41bc84882451d9d29168459013211e3de48438eb308d22912afac1e10b9515660e38559252957ce2cf8df7018d562633a82869b97155cac449918ca61d7a499c9911265283e1b383011b9527ae338866714bd279e4f385170a36283a4f3c9e70a3227aa4ebc4910b6927162548517099526464eb89c51322095c77455f18cee29e2774c0890106021c042808d1e2a3ba421c817d135129e63b58a78abdf14d451755ed87b64b7aaf5c35525e557a63a3856d0eb12a2e3838a8aa41f483c2a955e78dea1bfc3154d818cde3602af2c083010e38da4d9c2571365578e05b837d816a0df251bc4ad0a9d0e360ed838c933b267412b8a36abc315b41ad528f816e02ac94755dfa6220fa2aeec4b7064d3ae63408eb8abb71bd418a55d98cce158a3f9c29f05421dce3f98772a5fb19ec1f092fcabaf0a7c0718090abab198c6f554ada95a53caae9c2ef16a957461b88562ab9f17243ab86ccab9b0f4450b55cb8cd61ac2ae4c5290b161722ae3ce59002d571607b81b90259570e1fa850c845f502431641f183e2091411755c18cd63642445c78d111556fe94f885682a7054caa955bd87ca141aaddc5d71c69551e06b9546a3bf19948ef55b993d22882adbc489085d25f6338897c9b33366436655b589421b5aad9c3f926c956c638c836b1c594cbe22e932f2369520638e9480ab5f4e1496a86cea67b4cf41dc55ad869227429c3c0ff1aa5462e1b3918b0712094c9c355ab86ce46e2101c203062956a615f8dfa8ab70f242ad93629583040401a49f393e62b02ad3c7030c6a492415f832f047156960278096ab470c1c18a530f8cf6086c8d750818cf617fa82ed30f006936662458d989c071c4c75b8e0324893ade11493e89d5f417475b8eaea0bb4174123824520c9417682e824921012d6e54982d716b556865a391ef1695090602d80d5054a0902919c72b2465229e3a388a689e312a438b93770af6145427847e180a21f823f1c4ab0bb20f4494084390fc5135602b84d4ab3f0c041ae559d89165642acdc0ff02060e4a96fc4af25bd4d9e04382bd26cd3f5603f807d1fa956660fc83331add001e23a8006ab2f0af413453318cc6565c3ad8657281e1b6c998559791be13a436c875e8f1f1e3c8c555958e12158a4e3c9c70d69564e01e806eab230b0c351432d847e08ec1969248ab1f0d440b8558d81f604b2ac5c4830abe381aac4c4831c0d561e1d8846d07d15616084813eab0711e4a0d558180fe01f4774557f88d611d4796557d8cf617f2a10c7670ba546ee0e591baa27f44fca1042b98bc218e42ff420184020ae411c557b81d20acc17d557989020f0c04f557785c655d6182834500aa0c5a8fbc68323de0b5c46f91f711c555ce15b9301238555c633c829aa70b0b0411f458d8b1a4e14194556f827205c2ab6c5770b6154fe3b3953ea5e71c8c979556ba9ca55ac01a52e58ae212743b592e4aad7046418b478b8952145c3c55515868e0c14a8a87e6aad3048c29e84d887971bf41c9835b0796510a6f8cdf10ec1559e2419362aacb0dbc1c555638e021bd428555618e96237aaafc67d25f5557625d850caa1347bc9978d94a9f70d1491d53c186d6158a52dc70506d6296a991c34510d90e9e177876d074d472e02c95088fcf0d1ca7d47c18ece150439e4691a41e153a227c51723961cda1acc60b2225097e3388d1680171ab406e8653055a119403e800b278205fc34893230f821a5c12f844f0a961c541ac933280171f9c6c1800b04b9556e0dc84e52a0555662398830aaaf021c15c80c6aaa711b41d883e6a8ab04146a952af8ade))) (q (ReplayFast.packedGroup 6 0x9962928cbc84c319e4a80423180f656020e1c1c324d907ae0df80ef0e8e0b0c6b388eb0022366c74380851b8a46f474a854b253638f4041874f26ce0a740f5899d1c45073e07288a8831f1bdc31f86ef0c561d3c3a686cd081618b49d38747268e00dc130849d07f2166417286cf2a52073c1f283211cfa4eec1188653080e09943e5818e903b21ac40e444b8e12112aa68d23f29a1539e18694e69c8b199472253af8ce24ebaa07c663281d38863378e20930b19c44c2540586ce0d7a9aec66526b90c2e1859404acdf113487c566d8b4e43eab35c0e1115151fe2af947ea4630154918558d836a5632967c6f3259d2a363b48a8ca71f4e3c2fa49f387a2146c4f956698246526a910c1db2441599e3d88322accb15eca6f4b9b8af64ddc5cd9536a0c3190c83055b58eda0bcc33b86452b69598e0e8850eacc315d45dc53218af64cca287c50f23d91f3639093210f9a46bc16092e292db19044b6515b8cfa456aa6fc1db29bd597e09083dd09b13b5e3368ed6acbb1c54b2dc68326524caab2cc709178d3b7638b93a51dba1d82a58c17d296135fe6bf8732ac7706cc5bf56058e4e4d5e1fc93568d571aac1c452178e42485aadec6832903175ca404d9b88fe366aad4c36f2a7516762ce8a46ab43194434b54dfa45a522e76e9564a81b1904a0653d98eda58ea94ec63920c14a1e9438d1f0d1a3482943c6810d063472924c7270a1948ae3328673169146b61a3956b023e48ea537c5df14dd0a261b8808d235a0a2290cc5e904d139a633a95d09b3339a43574d959b321b5a5bfc07f25392d6ea6f90fc8b3b17242ce85cc8c1f1a0c8f795610c1d2d5e3218b4e96ab0cf419f82bf24912d3e33b85fe963b0ad417c80af1a992a761a4886c951b0d4c524c3150dea1d02431c43910c6195a4a4c6831dad1d762eb964c8c1b0c1452442118eba08443068515153a25243238b6292932a3454e921b163a252258fd22b06452c76323864123ee2dfa546c515152a2a3490d8a90953b0d5454e85ed0a261aa46f9876905ee2c74436945d29163c5a58ec37921892a763358515152a0d543208b650bae1a0c35888a1114621e43d98d95290208344368b1e951b2a343208a9c929319045ad8b468c1b08443ae85130c8e19045aa8a9316ae175c33587150d064ca435893d92656228c5a785750af21ecc3918b510c1a12dcade42118eba4864108870d0e6622fc3c495a10d69084690c851b12922cf4386875d0e9219ac5aa863b16ae1a0c399915b118616a410849498cda486428d875d12922c7494395a18b4e0b524a4d21912925272943c713138d48662d292192c0a2d74384875d250e18ec5c591f715454a1e5c2866b2b562cea90ccb5d0a2a2da44a48b270e1256824a4c94926463c5c1b995770c7636f23aec5a50eba146c28a921912ae256c5b492872c0a56a45938949264653ec78b83052aea0dcc0f581191b7a07e49b58034ab531d7490c87090a36568659d8b8f0d021aa4a0395b0a89f0c0497b52878eba146c90c82d71545486632085150a264a1c5b2864716c62a5416b8b3f246e486458f86f5045234fc10688baa50f486c943944f168d4a1e5ad82d7151b191c54d83550cd61c243419287151a568445088db0d5e169c99555a190f23654a43c20d10d94a1e341866b268a236c1b7856296b7486c3548647168a2a4438a8683265256825acc8a30f6652023aec2c70a261aa45498b5b167a1d74323864116aa2d5c91b8b1d0e3a486c5a794530d064ca23aec75d16ba2d5c3878733116e1fec45f874b293a2a4c6a18b1d04522d6433e92869a8754549914b5996ae2a4c18e822916b24b4411e830711752d661a88d428ebb2d74a4e863b16aa19ac5ac83511e2e2c743898e4b117222fc45b88790f1246743ae95b30baa1bfca4385f08ebb19f435785a70eb92d6631d8b550cd62d74a4e872707f2144c5ac835111760c6c99187010df656a4286814107412d665aa820d2aee2c7438991b30bb22d62b2bd23b291621b297fc51525fd528e34694a2a0cb419431656038a3247b29c2c5150991226e233889a8d6f1af435b8758892f175c38d84969b1b186c9c24979ac0625e409e8d8c96870dc41b78b42acab0dc41b58b3a9a5b1c246965653830e06340e383289f3b24a47ce513988b2114c89c563981c202529c0c4730b52138c1f395bf0a394d8e8f9842908f24d8a9aac46f0b52162284bc2572845040e08193549d6f1dac1a881e9212d222e75b888b290121561828d5b10a9229e33c88a6a14728b410d963491ab0dac46a8dbaa093013c9c04f03a092114c78150a181fe06ec925509d85fe4e3a839c21b1a4f1d5cb1c8d27063141c625f84bd236d402ea7293a30e050e1e2988386a01319d43388b6c9d4f19d45ba4ea5890a381a751cea31d4a3a9c12290109d4b09241218ea49d47402c75182472011407e017801d0441403e1b58dea9daf12443574eaba14641d41228ed89d0b3a1480790730b5641c2742ce851d56091480f85ab21413aae75585ab1dad3a16742909c849b1ccc16b824c8e87151c3928742a7531db433c82ef0dad093e39993a9049d594632395db0e85593ea7283189c37386c300564d87a24a02a2bc70128ad51262f0863b289155d6aba932292930c141a38948ac8f04e42968f17046a592cb2384b907f61432b25c34710d9) (q (ReplayFast.packedGroup 6 0x108c771835107460c5c038876f0b421c0444683931f353b9e8c795689dc7018c02581f91bc208e405b84b9018a030430a84110846002c7d78ee31dce05847a0c5a30ba13b9e0fc8239018a02dc18b956b0e024d1c1e64ee39f5e16940fc8239018a030405b9255009623a46f0861b0c2a187430384110846018c3a384bd0e06402c187888d075620e47be8ee71f623b8c7af81951e813b9e7a18ee7032a3d8a7d8c0dd08d639ec421931107d23e227d7c063009607e46f08239016e12e406280c111d2186c30a864100ee18fc30e842508463e6c3a381ed02da0c3c25fc703097b12fc25e44b9870e12e499b4f9b8b363e067d88faf1f023fe47db4f959f263df47ca8ff91f3512f625e80349bc307e4acc8143029e27fc18b823910723782685d19316b6342ca3b8d009f53146c5724de1818222346f04d5b8792356a78dc3f327463c6a7cec2d71db93c6e1f9962b00693b863a78e8fa7760a726ebc031021a402a494c9291f3a3b8422c8fa880171074005412b9d1e04aa6e1d0251fb2064c78d4db98a2e146c5754d658f6e4f241f48dd71aca064c6dc4dbf887604bc6df84e51b85179e39481f90c56179c8d650c382c24aa285fc36f0fbd40f6233846b08ca457a77acc5715e22f0c77a8b669b9340f48a38f9508d6036c02e81b1217e438c8ac90bd1b92194cad050bf8362017406d90db227642dcaef937ea08338f487450058ba257842d14fff95ae2b545638ad31592145c34091469fdf474c3a192d09eb356347f74f2f88ea58640974e7996322a8c1698ad68017002c797800b13fe002c73c92d11eb21014af383169ff31ab47b94f59a4aa053c7cc4f2f8582584a73dc46b0d5a125273cce7b1cf24954820816122013a3e27396189cf7101420d8e7b1cf207e411c92550546451471e91349cf706c4005841b080a105c0fc8f5922f2458c07b84e71cf208044748239218643b415182c100fe03643d38475230139e64ff800b823259dcb3a831d2ce2106c202841703f2018c8e5800b0e8e3a3c73d80372a16119ca7c86071ff1002e03181f9239659dcb3a831d2ce2106c20284170016597c04280b71b7a181c73c916322e211b47fc4e799e5e01e4042815b2cee59d418e96710836101406d8e7922253cbe05b8dbd0c0e020c04296772cea0c74b38841b080a105c0538ff91e5e458a7fccff9105247a4aff843b20093fe61f692b109ce45d2797cf2f08a2457279bc083010a3cdc0c98ffe9cf306c42338e3d0efe03ec802400bacea012c0ad806303f2472cb3896770362017420d8405082e1bd439483352c3a375411d94e1016e03041518915006a0b8c1d5826b1192447c87391411cf245b485f915d00163fe2873d0ef21cd59de0a183131f1d59d6b38841b080a105c0fc823924aa050c151815b1f32450488950efa1da38f48775141a28238f48a2567182aa056c81b565f8622357a8a4d1492c7f4b1c8965631860a1ca495e85e1078e0122b0ecdd3028658faa5cc56d0ece12dc0bc87230b1658c428551978ba607042e44fc1945e1274a5c44a389461b4a7b9d1971a1e337428a8cb49ed338f47ee4f5dac3a04b27aacf55036a06c47e04f559eba06bc7b44f219e423dcc0d78f629e4306d40d88fc69b5f18ec95e47d180fa1f42595c4e52b192b060e2888c91b3115c22686568093018c0248ac0830b06142cb88d8910712dc2854151a25a0d6484840f986e22caa028cf551106224c7f3831b00a243349cb965e80a30c5c18d8883247605144498fe700ca3d5487d805104324954a72908b075603e47aa80411e4259c49c840f981f20654790828f216636bc3c9815110723b22028c88306363d544498fe700a2597e0ca8f20a41303849c84883a412220c07093910635220e7908f55241206547f3888302160c5a028c0512ce2023a904cf551f1640c40cd8f212412446cb2f8168ace70fcc31a5671816202bc91d838121f5597e212911ea41320e4289812724114dfe03f82a5262d087633d8645043a548448a52ab87a24dfcb26455983124aac2ac84d6aca71bd437f862c9c7f38fc5c286691a2d218e256817d10c548d633684ee963f2c7c1c551df8e0e19ac9e04e0fa582383c8fa4bc78e0e477a2a7d39f10060d7c375854e91ab12ac0be90ab178e16a446a4dbba46a36ea8d7c63b235d59263338cb096ff0a9406c8b7e843b08742fe563d8cca4bb2ac0c72b2b0158c60a585cc843b28b410e8604a89b5484a26469182fa12ac34892c0ac2b01a421755818a1a5266b1e82bf259d33c605b94e319e14ab603e854b08de5262678c72b255a33c29a9c47126a555c62779333269e1b94a02555983b65592aabc1db29e554068ce8d9ea8af43ec86286ad22054fae623868d18914c1e0ed94ac98d74c1c6354e0b8aea049c70553678c06100c2ff52b5a27e102c0b5529b8dea1432937c41307fe3afa104c6f50df61c04104526d820e583a917d2ab1106172a90bd65306b546f608d812100693a5633893ea9b3703bc6cd4a6f8e2a29ba1c3c727070d3a1e0e6926e9cfb11ccb0a4e3d81b658c2711c1b1025d371606d92b4848301fc120458d8ada16326cbc53d2cbd359e3b49216893f127c6cb48a78eda229a3a1c34f0e8532f62338830824b0494a2b499d8e4e5922475c28f245d216e065885a8f970bbcab8432189c65562172c0672aad) (ReplayFast.packedGroup 6 0x4c7465b842709ba32141fc83f32c52375c260810d1bc5375e6fb9070996f059c0c74c878cf21fc2642c7a9091e07e400584250096109caa58c870eae1d5447886cd10720b8cabd8c84990f002c3d4848f03f2063c0b0804b145e174cabd875311e20b8c41c8c85a5a60a72609c5350ae2137255bc18f258e01c40938ee28f53063c0fc800b084a4b1c0388127009608340318167068e0d441aa820111d208e492980b7018a12e477387a908162adc9ff849d0b420b8c33c829d0116304c642899d189e321c61f4c85982626746428c0b17f2321e28d9144990b0d9c6428c8728ee322a642c3670e0a25f41b393b9199a467c85b864d128925f61e8897c982726746478c1518b2334466d8367275d2ade3d4840b00c6012c0fc800b084a063c1a38239016e3b9c038812709724b1c474835506a2059c0b0822300d632143ecc24b049e1f5ea5787d7133a15d43b088dd0f621f645fb93e917591f663ec82d7158a4fa455847d997ca4fa461e47d7a4ba2672127d0db09ce4362125c20d044632dca5787d904962b2456c8ab70e1219b4ad5424b8496093c3eb8bc5182a1fec9f447d998ae2bc460993a50fb2092a65bc1f904720b0410682231b9252bc65b8d1518ae304c66e83671c8532de65b8aed15b22bcc1e895c09b93083447885e104361d4c3ab862b1aa21c2c2ba8ef5196e3ffc1698a94996f0b5c1278c58990b07e40c783470f5208e4062899f80ee12923d7c3ad06f91ea6031804b03f2002c212818f068e08e405b8071024e12e4062925302ce0c3c96384270c52188c78d84bf227a168c3d484e522f910964ff84248d97518482e4425831e07e4025830f0c36185431f86410c3a10942088423258e058403881270016018c474823924a602dc06282a309723b9c25f85a30ba232dc36587af190a36844cf80dd226e38f42338dab1f8d3686820902a990b3dcc3568da1227e3d3c64290d69b43139c27290e48f5f1ea427384e522c11ea67ac87af0f523d5c07b90a9225d32de6eb924a8d97186c30e818f258e494c0fc8239018a018c0258071024e02dc25c830f0c2a12fc2d1842302c20a8c4748201084a1044303913d0d96415480390f122d2460c06c8c8d80fa53d2365c425024e4d1c6e486ad21b5063e0c783170e02186c208842300e2049c00584250c7e27fc4749255070e55a4365499d933a13b42729130933b44cc27391428d973d4c87e90f528ae43dc27384c71919063e0fc804b00c60c5c1828239016e0b04365407183f2012c0318071031e050c0a78cb7062e041c1828239028a55ac06082c1133a04fa0c7c07103f2063ca7c8f98925327fc96846cbabce0fcca72418f80e2063c7cc437d80c211d4989418f831e07e400580710096018c9639255065e0c5c0aa837d08160fccab58083011224a21bec5e7010a020c7728f7103263d820c7c37d001601c40c786270582109c207c47f0d450df60fc8071081e05740b386ca831f01c40fc818f0842103c0ae816706fa1b2e18b89ff287a579a1bec1f9250a5384368418f80e2002c0fc804b00c60df4205818f1d7e426417186cb2a2a4b42365c4b926e61afcaf2418f801601c41be840b093212740fc804b00c636849ff82e30cf238dc9639255066a21ec91d812320923d8c35f86cb031e179c31587591ebe021437e83270ae53d8e33c81f92bca0a74a6e85e69c6f07e46d08ee311d208e41608e369dc71ca46c44e37801636849ff837d081601c402582e30cf2018caf285e70402378641c829c9b47131c9c04da1801601c40fc804b250a4b446ea94f9068e549c41c90991c6e0b8a1bec071001607e40258063084e552c3688dd311d20acc9ff862907e60b8c6c4964525f60df26c4c30527e932de968814313fd01c603892d1196e27fa660c4c7008a0f4a65bc1f900e253e40a1815b1f0d01c603b84250822108c005804b03f2018c30e863f0c8218ec30a861b1bc201c411b89ff02aa04640918da30aea4b6c2e88ee3196e3eb46d08fa11ebe11347d54cb7860a3dcc65b8a59097e500a65bc575068e0c1419e870513ce46b425f8f4115d633043358cb72b52313a65bccb706ea542c60580c702fa12346c48d5a9e83138c7c44ee38aea3b8c2d48f6a9dc73b8c7d64da380e237840fc804b0c76187418289ff02460554171861b0c2a190431f84250846002c0318f411b46020c14984b9097e16647c048d586d623527afc0891ab646b26d1c1f90096187430a8de100e20c140318f5f011246b425f8d5b088e368a7afcde10846002c4944f41860a17448e087031e824e5cb0389289e870daca3b4f419e82021c0418e4f053a1d4c2e94f41a382018c8d68d5b107224a2038cde1009607e430d86150c8218fc30e84250846002c03188e90472495405b80c1018a12e4773807102aa0c447a184bf1e823e6a25fc747097d3d0e2ba8f5e9dc716ac7b6407180c6012c0fc800b047202dc7738de109720a8c060861b24aa23a430a86410c7e181c212841108463b8c2ba80711e86430c7afc5d11f293d0e03b84250846012c03194e5061e0eac0b681ed111a16947c98f431ef901c62ba81f90472031406080b724aa23a41a883172ad601c4380888d079a0e4c9a34f4381ba3ec47d38fb51ec61e147d14ee380c6012c0fc800b047202dc7738de109720314060925511d2186c320863f084a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15d42e8812725b606e46f1825913ba01741be84931ee6375a12cc6250c0e06e44a98611046303ec27685e6831300b404184c11c9e0e12097c1f90096092c04c94f90c760b8c31f807711d60ac41488e8e813301c409380991bee375204cc24b0846059c0aa80cd0aea17442088071024e056c311820d013218ec31f861b1dc623a487d83a1025e342c88a86ad219104be23481b909da08c43bf40998496104403880cd0372108c0b3815b0c46055400581f9250a4b4411d94e1063a0304464809908d20174276877f025e037406d87b7204e1f5c811405d80ba03744d4405d88d206e402e855b1ff609647e18fcd0d5a01fc9324099a24243348868477037213b43bf812f013203643db92eb209a4f2417240cd84961044211816702b6188c0aa8071001607e421280cd250a4b446ea823b29f206241e690cd01b240c21e6c3cd221a446c23a84e70eff57ec00791be879b06c481d418982b6049cac09499018a030405b867d02aa012c0c4809b03623d541e6903f047303fc938418982b605540c4823181ba036c810418982b605540939581018a0304235831d0ab6017441c88c9046209643d086ad108212542d285a11f8a400c6e28ff6819b092c0b3804b03f2018c30e861502320c4449484250cfa012c005807102ce0554311824b08461044303861d0c2a07e41888839019a11ac093818903620f2406d815b00c60fa418e8239016e030406284b9097e168ca0943e980ba156c3d78d830efe4f2400983e91fea114477747af80f60204778455b80fa4ba21e4c16703f2012c125863b10720c4417186150c3a1044211862302aa01c4031808900921f2425f81831dc2111c9a3848d11d1062603181891132022425c8049097e47042cc8dde8093022438183c900910626228844d1df903360668ddb208a413c38196071e0503360d880cd1e5a55fc79a8f331ad2139c2f3870301f6062477940cd836201ec066855b22a2452c23a961e8ab701ec22987af22c239cc8ab96070e05109612584110846188c0b3815500e2002c212861d0c2a186c188883913f23a4c8bf917b22ca414c8a98f390e06139c0d883ad019a114c8df917308c6156a4fcc9f9143a38f4532d15508b23cf250ed14d08b23cc24fcd04708b23c1a212c24b0822108c0b3815b0c46055403881270016012c0fc928525a2375411d94f929c202dc06080c52932560489089f9224e037418e815b079a109407f924b0abe415c71e916a884b03740938f55084a28742339114943b01743bf931701f64bac7fd95ff1f8d109603f807d1fad0f360ad81272a4e0c7403183cd207a00d407a80ff1eaa40143bf85a10849277618e812703f2181c30e86150c360c4477182e10e063d7c4d6903d1e4227e406e89dd22ee457c71e904a93f3368487849dd810201746c1877f279203ecac38ffa891b0eac18e8607091a356c6b28dbe935b02148d584bf20bd26a606d90248c2318448a549539fe23bcc2298ffc9253021425f818c8bcf5864096442580fe01f47e942e580ba11d4273883104ee411212ccfd91ed23ef2125c16702b6092c0fc94f92201092e0b38623001607e402580630232092c17182590cf20b9405a80c1006a4b8c1f985e7084e1afca6e8de085cb012c12582e304b219e40b381f90016046403b862300c6109401a83f3084e126417294091bc110960b381550096092c171815b04b2203418880b72bca4b8c9d6961c84b3012c125816703f2002c08c812302b6188c7f7811100e2049c106806304b21ca4771842501723854ac8963f125229944d68f4314fd24a63408a8513f226a4382870d06d61e2c9998a1d0aea54f23eccfeb206e064c79347d7a7920c823d4d0351e4a064c7f446cb9a0633445398ca88c5305f4a4a4425a54e00d41f984270c5611fcac842598096059c0fc800b0232048c0ad862300ee0554038812700d6018c11c80b7018a12e401a83f3084e12947f788e924aa0e8411187d88497059c0fc800b0232048c0ad862300ee05540388127009601ac03188f127fe086c3a982590752109411c80b7097200d41f981f904720b049ff80c5084e12947f792550446092c3eb8dc8849f1a04998424b9fde07e411c80c5084e129492a824f0495109600593ff03f2086c12c816702b605544788753075220e43a780770c4601c40938ee30c52552c2059631010a4524365842513ba24741678952884b1ab479b84248d9740a478e81931fbd18a647887570ea64ffc2138daf08fe1294ace8d508c4705740b346119e5a114c8ab44258d5a4142187c6930c21063e395850d1d7e1be438086ca82cf24a40c78351031e07e400584252c1a1ea4247830f258e058403881270096018c65b8ab70472494c05b80c50582059c1aa84b90da2109c64286290c4612fc2d18d0f256a31ba687d2b5160e33246158d0f28063e72772c2cf05ae2e4271bc7070e1232a26fbcee3040132de0c78167196d378e03f807b01023c5265bccb7084a063c96391449baf034406d8f04996f063c0fc800b084a0c3c3d4848f0a26109c02592c707ee0fcc9d196292a9632dc17180631072375c26e918f0eae1d5404380b7251e4aec14e4dd79072002c21287a9091e144c21383f707f207e4642818f258e0584025806313ce3c6c6f14cb78f52123c0c7800b084a0c3c963816100c623c410d874f0eae) (q (ReplayFast.packedGroup 6 0x12a451d8a210b164b6a3bfc38b00d2018c409881710961e2426683cf0852123c24e8a87231a0f444ab8e9b14cd1afe003873b015218540328063239e46241b7861d02d20e2c51081111b81185630a873b0c4b150c031806502e218941b780a88c4b074492d80a88c2b02a40ed86150a3616943128e8d0e1618c450546158a3602a430a86230c4a0fa48c388c30f3e53cc4cb4631815201a4033806500c6473c7b3902f20263aa41b791d72699189628d806900ca14c496d82e10aea0444730462383b602a230ec06500c614c40b846158952146c8f688b91096132c08885a5017602b4032806303da05a229dc20d13e224d49eb821b13d910ee47f89c511f9001e834800685b71c843a04007815210ec3208649017a02ec1bf82db017e1a9405682fb000d0b6e033898314e2352c48c400780d2019c03190c5220643dc760908305ae0b3416d8006887702f405d837f220102a629d89cf0c3a277c387843b0c2a192c4ec88f7017a02b417d80a900d2019c0318ead043624bc33782d1219241ec3058d7e8c3b185405e843b015a0bec47b853b139e276405490690c8e257c4e582291db6083469f4615887602a405e80ad00ce018c47b82fb29a914ee21d80a9017a02ec056806700c623dc17d896f06fe547c862448d80ce018c756443b891a273c31f853b041a23dc24689cf00ce01a431f862f13a610ec38680a900c65354a8686bf261e10bc4e58513236114ee054806700c657dc47b448d891a23dc21d80a9131a21b4701895e891b123432289cb0876083429d46118ed6156e24e86d28a771c3c52a448d81521234034806702a113469e385d728811236303848c892715c42e4448d817e02f4353443b93be1d94054864915d2425439f42d98cca523a054c49301520b64246853113790b6639d82d9087626f216cc06900ca35ec75f85751e22134484a40a989260b644de852901510b662a1855b092614ec4ef86a9017e02f403480650c220b6430386830d4a45a42768fb485b316142c3870d139e0b6433e861485b301a403282d91f6613b48b342d9939e461c45f878911ce01a403380630c76272c47b866b2b961abc16c848f08520f3cae0878304923ad230ac06900ce018c31788f70c76272c335861528223b54123909e8c2b1a044e946118ab6124c29d89df0e1a461c45b919d0c2914ee35480bf017a01a403292470a82273c35280a90e2a1a0c4de91691f6a13b429d91848ab7124c35480bf017a01a40328513015226f430889df248e156c4e786a509c6139448046118926144c05489bd0a2e26dc308871700d2019439988b7233a18542bf84e309ca27047d288491a72055c20a85ca8c2b124ca0c89d28c23124c28980a9137a02fc05d85750b46156c4ef8517136e182609188488ab7124c28980a9137a1aa405f80bd248e273c35286830e2e01a4032853b22da139c7dc453b8c8e272cb2d88f6815301a40328d7b1d7e15d426889df2a7e1d9c054864711ee273cb2e89ca89a3130499d89ce898301a4033915b26c9124e4ec84c1137a52344ef870d09a21cec249848f0a6235ec2ba91fb0a3626dc26cc12312c9124e298948d13be01a4031849289a352344ef806900c6127429484928983276424684c1093a018c32485412c2913064ef849d00d2018c2a18493ac2a10a4322863f079e272c53a89ce891b1cec21dc57b10d6535c4ef44258ae257ba1f4c7110e26259a1e6c6ff0dea1bec380863128e2579a1e4c53d057f487c37f86f50df61c0409183512476136417082bf016e05146fd802b02de1074202863085c3018c90942bfa43e1c041a882bf05c1082615d8208866b14f40b742e586e22c6a170cd972ad60f5477342bf860e487a158c64707b614ec39e87530eaa34f2156c67f11b21aba149c6f10de614ec60442598a7a58da0c4c10109a248c20b3c5e503f217fa097d49d16c2145c5a9412b942e34c4a5b40cd8ca6432a053c56d0ae2130204cc701063101c667785791a050176a66922c809311ac23b847122dd002e41c8063009607e40b3815b0496104402482a31b7a4b8c30e86150c3604641888071024e3b8c0c4862300ee108c31f8099063a181c05380a302aa002c02e80cd14ca04bc07d812b143904be7f984591ded033605380a3055a0aa4066812f04b2139c79742599fb20ac47e6412f81f604ac6e182b11e26116485c40cd825e10ec3db93c9019a370c15890bc83134a2c4d695a6825f3f741588fd0819b1ffcac3914e81330c7430380a7014607e404c95a7135a062415682a9025e0ac487090eb019a3f6a0c4d00122f603348b2412fa1823f3c85d80cd81f604aa04cd3bb1cae0ab470f405d80920a8c6de824b0c36029c05183c88093092c208842300ee188c0b3815500e207e40258063019a15d40dc8099057e4954a7c831d0c0e18ec31f861b05c60464024957b05260dd40c3805d025e02247af87c9018e39cc304848c825f01c4066809924aa0c740fc94f90c0e01740b3804b049618ec08c863f009255ec1ba818705c60a4c21181550372104400586250c220fa406880db1dfd01760dc84ed2c2e39f2024c12f02ce07e4025824b013253e431d811902460b8c30d861502b649541978335084605540668575082201c409392db0c46002c03182e12b4e01244d681890f920eac41c81230c3618fca068607063a) (ReplayFast.packedGroup 6 0x5534adc48eb83a2001c032806311d60d440b448eb83a2239c0af8f0100c6107c76748e7800e0194031958e91b301a403288d925b51856003806700ca0d2c967861491b31dfc05f80bb0b3e12dc011909b242d22be1b594b08d230dac34848158602089c19145778aee0c623bfc77f0f0f0d4400347839c4a08823bfc5430c611a3e2a28631800e019403181e902e1188eaa68f4a8b3719dc3c186c1297915de38092c8898315bc457424d88ce0f9a0d2c70109b5055e03480651af63afc2ba84c081531094311409980d2019496d85752675001e0038347000e18c40d28099041a15dc2cd87050e260c4c10d868f01520f6c4738156815302a4034806711fa27ec49a88d9049a19bc6bf8f9f0cfa18ec317468f8152096447e89350cea4fda2cdc577034a166c3bf86450f0e28022cdc1a5000e23ac2bb80990c62001c29e87870c76191c53b868f062625922bbc099041a069400380a900320094110831306aa20545008a670a7a055c536896511ce0f3c2bb8a8706de478a2bbca211476004405f80bd017601a4032867914f21cec2cd857706fe26747cb48158032009404c8221000e0c4c10681a50c621c4c40a88f713da1ccc45c8879236a27d247bc679002214f4536896514f2281c47b450f8a32143a47bc71326121cca40ac6310e2602640038313041a20540ab88e7079e23dc53086711b2123de38980a90cda0dbc72148e79826473a40ac6310e2602a400c802501320884135820d034a01a4033806313da23f44fd866b1c960b5cae0853b1afe46cc45b88c3138e0f3c33e85d5233a1e7c24795b30852150c91693a5298d1e1e03480630a7a24b204cc7870132069431880070152055c4fd88eb06de19b43d7c7131c85055e03280630a7a1eba04cc00702ae02ec05681ed01322052347c00706aa1a3c47348158f0e069431880a906de27ec00381d111fa0b5c1c788152712392c475c35514011e1e05481a511d60dbc318877f14021c4c033806311fa188c39d91cf03b63a8c163878691d714f405d80ad00ca018c091816b03da026604c953891b3472449a4899a30e212674a88b88fab1294013468f800e02a41aa8849150d10de2a385311441069631881a5086e1a3a3c3cce1071d1a3e389873301520dbc3c34437834a10dc318806500c61a3c3ea81d102d6044444c85171c02271244cd3ed1f7d1f560d280a906de496a347c0a906de1f520d2c4370c62001c0d283550d1d026e04d806e8d1f001c054836f11b21a3c0e881651132239e51080bd015a01a4033806512420bec1148f7720fa139c83f468f91b202a400380bd015a01a4033806500c6248417d822920223ddc83e8eb103b6075c39d88e702be0c4c83f905909ce1a3cac948e78a8605aa46cca87109202a20d2c43701521dfc54381a510930b5c49041a5815210dc318877f150e0dbc53b8007017a02b4033806312420bec0d283131d5e18ec533866b0f4756544098388834b02f405682fb1092144c3bf892101522a1c1b7870900ce0194031816b03a20e3c40987a3034a131c44c8a2111b23a7c7bb8f7f0ac609143358f751f0617e453348d98152074427293f8913302a4034806525b615d49fc41a580d201940318f3f1ea23a740d581a509ce216c941958c9093001c424835514ed212638488490c8218ec5438a67124219acad480a89093130c054806900c62124217842d091e0f3c44c9247297a2a1c33685e106de4804a138a209133001c03280630e76473c0b58111099e0d54425918924e5212638480a90a8e150c543873b231219b485f47d58a26150c8ca873b1186076c3ea443781520dbc2618623239e1cec318800700ca018c21b889902d60c4c1aa88d914ee146c42448d98c7e4deca5e48998152144c2a385311132212642480a891332e6c51046238a8612743c144378e1218c400380a906aa188c28985430a62057c0b2873b086e21268ca88c30f3e556221bc73b003202b404880bf017601a403380651442462449082291eca405477c8f4909da10dc0ca901d08aa3eec2cd855f202d188e00383550e3a130c034806700ca018c3c1849d0e76473c0b581110626188c21694bd169e0f3c75f88491442462449085150452406a424c51b1c024c12311c49d239e1cec03380630c8a1b243118ea3124224143ffc67113e51e0e0348063085e191401346318c62150c054836f0efe261c3c189830faf19b49764783930e01a4031849d085e10a4322863f079e25d453a897a8eff0d54003463181521cec3c186310a26151c4c3960311821deca9b857b0e7518c6318806500c605ac088877f12c6018c03287af824605aa3bfc7830e76001c28a8d470eee23048f6877e8f0718c4054873b00ca018c4b38f7b0a6215d40b5886b0222261c09189630a362a7ca9b46318e76001c0e8816502ae18c44b38f7b12ca15d44b1886b130e146c8fc85b08c63001c0ab816503a21cec318877f86aa261a318c06900c6580c28c88b91182212c3bd956d12d629b452589628c4b19c4add461580d20194298952a800f185405480070c4a1cec3bf878313ca27a4388960311821dec0ed86312a6d1e0e31280bb015a07b430e477f817602b403280630a7a07b40b846258c4a001e30a800714021afe29e812305c1185600380a900d2019403186150d7e150c1708171022207441b7877f0956))) (q (ReplayFast.packedGroup 6 0x148e25785711c8e148c2ce48c58e8e15b445848838b16220a45ec67125d922ae24792fa911f15e4999487fa7f231e42ba887d82ea4aba438c17d1c1121ae3b78e6c90ab49444034849841a20ce0888d22904f2124922481da78222e21b1c25706c51ffe3838e3486c710e4256817d06c6154a3ecc3470fab048c91d47c9842600d23d4c0b1239907b629c81ec8f0f0bdc86941898e22390a04ac0e30129001e0038188831f001c0c74783800e26b225fc007097d12f600384bc8973001c25c477f800e48c239dc00723790876003821c8d8b001c67846c3800e513235fc0071b351a3e00391ac8c63001c6ca4623800e41ca30ec0072c8d1856003964e8c1b001c8514271800e09c2081c007020516c600392a68b37001ca4f4557800e25e229dc0071a4d136e003900a89b3001c42a448d800e357a22bc00729d511560038a2c887b001caf9443b800e55aa21bc0070c190fa600394e4873f001ca6d439d800e538a1ccc00712290e5e003888e866b001c6ce42f1800e0bc2170c00711550afe00388bc852f001c4134231800e20ca0c0c007030106960039204830f001c8ee417f800e1f220b4c007236d031e00380c682af001c8d24035800e00d2095c007231d02b61e887ff0dc21b8c43f928081530c043624099887204aa034c02f28f9019e9a7923480cb048c26d4063ac9a4bc4264402782fe10f200cc76b2765004611a94b4800f004400c80070a8e2a3200cc00700220d4c008854700221a3c435873b000e4754013857b0031009e32380108033001c0088d672436285415f89e505c2044400c8a110bae4aaa00cc20d000e00443b48513246e006439d886b0aea35ec3c3874123aa1c842bd8a150c92191c7a28a1f1a7e284200cc00700220d4c28986308023009c3bf873b0032004447f85190e22461c45c884b00c60444091843a80c7009c3bf873b0032004447f8519015a001c1a8806500c60cd200cc0270022001c00c81e90a5a055c054890b0132246200cc00706a2006400888fd0e76009c008806900ca146c033861d25b60744b3040678c2a019a05fc4a92cb102f610d867b141102ee1a8876f1cd502b600383510e761c14008806500c623f447f8711230e22e4460884b0ef6351c311811102d2074447985b508ae4f02033c71311dd0146887908d0c16449a013c0111241008e380929a8033149c26c40118efe1cec00383510d7e00642898531002253ec4b78111034a231450a919f0d1a2862008c051003214c4289800706a21afc3bf873b0022264c4ae8997232a22e44258d47022215ec05640118176008c0038351030e0064298805100221d543bf873b017e02f42d08381074a056418b86f50dfe019c2bd802680cf01a403389671c06468c50a4027803214c402883e90a261dfc39d80ad02b247ec24780110eaa001c1a883a90efe1cec01393970f5102b600c80510a26001c1a8877f0e760194031966302d1014600c8531000e0d443bf84370e7602fc05e80bb0b4215ec1c090fe8033001c1a886bf00221dfc05f80bb015a01a4032801900a223dc96d86150aea08c44c38a010e123c442cf870b0e4e155c53b8091045202f405d8067070226bc87c836b1e1a115499942318efe001c1a886bf00a223dc30a806900ca4b6c008873b0a36001c1a880bf017602b403380191e22167c37a87270aae22ec7cf80911e16422404684550a7506965008a7314410146003835100c601940b8800700ce018c867839521f9009e0318929120100463c386bf002100960d2831880231dfc46c8231015a02ec0e888eb11ee1cec00380bf00d2019c03280630046006401280110eda0e641cf839d120a168419c94d5004e088431d85f9094a10a40ac8317030e1c041c98a070b6221c49c48737250e2072013c06300ce001c1188011073a0e7ca6a806507320ce446c877f11d624143b6875311ee086c32580bb017e168405681d10e7602f403480670046006404884a5053a009c0ac8317030e486438086f50c6a0e4c33e8a070d862072008c00706a21dfc46c8231015a23ac47b8011017e019c0318019004a0e5c3ac8661091a53542fb8221052e4714252802702b202ec3bf8023030e1cec03380510b363c641238f0a8b3737a44a28491150d123605e80ad10fa0a540ac859b05f10e5e3bf8231015a001c00880bf00ce018c24695f7072e3ca4177831b02b21f52361c3e917710e5e0038011017a02b417c86c310e908c6003835111d61dfc46c89050f06239c05d877f017e168439d806700c624bc123823129aa107c98f423181761dfc05f80070b421db439d80bd015a01940119397072e0be410d81871eaa1f6420f864b0c0e24d41188f670b563e2a49ac0bb0046061c3d4423180d243dc7f0847304611e0e0038011017a02b400c80250f061d62497c0672026034c034806500c62914496c41f212124a6034806700ca018c49482452026034c5224929a01a41b42d5906a920b02fc05d80670046168418a81870e020e4c503908f048a41b2480cea91d9a16ac764478387520a543c182f891d7240446c877f0e76001c05f80bb00c616841a88ea91d9a16ac475490191b21dfc48080bf0176018c011815902ca0c5c0c387010b420e4c5038ecc90fb001c00880bd015a006443a839f052a0be4712887c92031dfc46c88f700c6001c1a88eca91ef) (q (ReplayFast.packedGroup 6 0x1ccc45c815f03320b662228d7e83331c4c0af81110e6622e442589c50331067625481998cca3034721415f824214e4091857109ae13743048713079e129c38287331b1e22e462e88030f56576433384390332469a08ec6231c62086c08e8d1b09660f841f4412182be1c4c3828733117222fc3a5812113a60b640ce8c571bbe086c33d8ac9235e392a0cec7130e6623043bd88bf0e9622e4425821d1bd2212c10e91911b422d0c6a3819d13ad0876718821b043a346c37f83090d850876088811f0232271410e42d98e26143c33382d88a1f38c45da412182be1c4c72b812116960b664c98e4282bf1c4c38287331172057c2b18665120a31aa0afc71302be274c39988b913761c4c0af87331172212c16c8c671ad206742bd850e85b3274c3898733117222dc38282d91819057e39988b9100621e438281230a7a294449f91b5213a173a090c6450cee14f41ed82592a9e2fe452081212a5a057c08d92d1224a11548488997045223ea2e7c5d910f24bdc50b84a7129515de60985cf042615da4ddce6b18a11b0e18383992c69087633d89bb08aa08743618c4b158e18eca418c469cd73a5461f493f98ce314449f8c5c9cc30bfc5dc4e5784360f6c08e4e4f8e4e18fc9ab4e4ba906314a71bc7470ada4a3271ac671194938961f4831494a7231c5294b67859e2d9a70fc2d1167d32de31d8cb69c2b0a7c9ad82a09c1f464c4a24e09845229ba1ecc3d907d1380612390c49bef36747214b4b8cd2198c5a54de99c8657543348b4a94ff267453f95949bc7199c3d74de197d235fa6efcb3f1bb719a4ae8460d8cea2cda08ec11d0c1a58d437f94ba92330acc48c4dd786ce383a056c51b0159128e3b584a29bab037473d452b8a5652e244dc0d31135372631d943697f319145fc47398c761ce2008c5e900210a4e32382929b871c1471b4dc1866249b230ec7270c39222e38e888a8f9b18e43e644978e0e125a42cc1b326a909160d9885880db09140364dbf8ed6573a3f3c3050fcd188e71886228c1b38c430640f986d603e26dcc37106d62cda6d7c36f08892fa61b88b3e85b3176416c4b9386d62e4a222c36b17d10b66254844505b136861b88b3c9b3b0dbc1b88b48913322646064d9b86de0dac5f943fb8e4e1bfc1fd83e8930725bc1dc80c31192260a6cac20d23610fee1fd86349b23236c22e4d7fab2a30fa2e7c3dd07aa173a6bdc36b06e22a3a439c873081d35ce1b5837116652fbe1b5836f17dd35a662889c518892ce61b58371167131b61b78c6c9acf1ce4a1e94369acb07346a64d5f94fa23345314d51895a15fca584c8582e23214b074d4b843e512269fc3cd07e60fa20ccc19908bd34f6a6287029a63150c693c76f2725343ea1b87390582103a438c36b10e1342e6538517199d33c63338cd8996f0fe4a9085e1287e1ce2642c17301fa05c2604c52516292fe61ed94349773048c18c45198a36146464549c18cf227043e54bb5843a086c5cd82f382320c62079c4a103ca0bcc079495fa772257a53bc70f14ed2e6e37f830706122d861cc8ce2969f4dc4ac1842c933b0dbc4ce4b3586e20dac59a4b4786de0dc45a34b2997a6146c5da4b2591920c5a55bc3dd07aa0fa254fc137070d2a1e0e681c90a1129460918a5094ff48ac9f28c7094f3047c1f447398e4e3c222cdc3cd0266166a350c6a10e7129de3888713177d29d633a8667170d29c61d98a6793820a6a532c0e1053929862b8966894ab25bc5364a4b89de467491685a90fbd291607293908e771ceca4d4a3b964a0da45cf4a2daa620e02510c3711541287e1b8836f152128761a8843a86c70c041b1462f8d9a0ffc3174a198eda0e8c1d281df034927e66ea89f8942b19b4b244a118cf622c22e7c12b0b9d282e018868e846307a443583a50b9a08c42e9458d8a5222242c683b8941319eca694a079f522c12500c217043e04acab449fb8cf61b0a4fcc23b05660a6a4fac2b301e20be2439c0b110e525766dc895c8497092c30049f3846e1a8a4f8cdb3242a12924f6c5292875173e39d953883db15c4061848b092607b42e7487590ea173a4f4d26f0da1279694893cc8ff314c4ae1415f82be056c3fc49df86960dd409a833893bb2fe428c8bfc93b31ca434d82370c59274ea608c4f0a2e310a4e7c10102dd272ea16851b286527069c8829c82cf1bfc0b349bd81fa0c620b3c6f102cd26de08c8168867b51b49d486bf27b1059e19f8167067926be2f2873a865b0acc196416782ce53e24d6d20302011ce639c931d086126a625493ee933b2d141b48bee932f31a428c8c5293270dbc1b583711651263601980210441261e0f494b293074abc241896e92f70e94abb897982820ce24bac305068a4c8cabb833a92df12c42b7896ba42e03fc1ad49678e061d4426b496586de5762125c24b0855258e24c84a1018d257ea508c9892bb2b6428c8adc89ab135426b49578ed60e2c1c481d1058e586a4a9c0ff0319063e09e818e851319d41444935822227fa497c2cf274924a62b685d30b9a163c0ab4921a956127a48cc729056a0adc8324915846a548a485c66d1ae52416a6b8c5089b312f426c490188ba31c247fc375018d23f633782d32b5523de18289ff068e05fc18a48f3a68a4edc1c448ef86de5652475c6811dad239e248898091b30daca99857902fa153c46d459d8aea) (ReplayFast.packedGroup 6 0x386467d4e0fa7e213326fbd49309c137d6337870909de1a5405f8cd7182a425c66d4deb858e4dd23f2c7070fc937a666b8caf270a34226f1ccd11952351c6814de1986e33d470c8bde941f31d468b8c3117ba283c5c2496f930637d44b745f3811a2d7224bcbb7192e323c6578ca9180e17cca5283010f3a125a2f9cbb719662d748f88c0684e717cc13985d71a39218e33f88629bbf31946268dd391aa31ba6d0c491244135e601e8d789b373354b088cac97d32d641b7851717d1363e005816e9aff1a4c2774b298dc22c724eec9dd0a2e146c60547138e1e1c4c594497386021c643838567266625cc3ce8575094e4ef49604d698ce2159a251ce670945359e6e1811d1c7e345c6898bdd18ea2e14346871d06da38b26a8c7072b7534b608e8c7f175a32dc3408719248134961b385630ace204c3ce918a99b30f4499f964c990b32145c24cb7823a31fc5d68b4d2c662fda658c08d25c1321668c8d8118e931ae6428c6a92d7566ca21896a87c3536498143d987c20f62655c37921e90f1e1e391e528f132161b4836d17ed31f665a80bf19b931b6062935e98d72cec1b38b4c913332cc44c8c0698274c546554c0d8cda19c468c44c589d234b469286ed09892fce3708e2c97e300840198089097e4d1a5f0c7190ebe599c46e4bb58d0232d25d5d5d7053526ce4d9895a972714fc26b8b838eaa1d025acc36f1b412d2ea578e2c96930e4c193875726f24f8c1dc4b478cd652a2592cd090af6335a58ec70726d125e60dc8fe8874325e41d04ab387e210b253fd429072509be1379078949f19b4338867517050a663a98298948f2e446908c3d17ca045465a40cd819a293a516cd1b04361bfc84049eb856637ea4ebc08d1da514ee07b927c858b0b1406340258a7600924e9d3230701272e1db80372546495c9c849bb841e0a22013c0271b05057e0af880c92d322946e983a2900b4e5c8e84299ac820ea4402820905310b6e3b482da867b0d4caed896882bf396419e40cd819a091c0af40cda14a033486a499788b2422a4a5c45321110e5e33c82ef072e299a49fc0c501661be417c9640926732141d2491186d63542474c8e924aa0e8a267c8b910964e2426780f909c1029e0538d26920b0b0c516490181a6077202cc05700b20c6a47dccd10afe33ba479c43915fd226612b8b5c910754c424585a08f5f0d4489646f9818a4d2a361c0ef09491abe38f93208d4333645398cb08ca70ea458e83a48c472d6476b45ef87a212ca2bbc72b0a5a04e444145398a72311226ec57109ba291c3b5849d25ca3f048cb91a08a73145c628444582fa33b208ec539023a11145d5836f0e1a390c33a866d1646143c5f04539823a11145ec8bab06de22f2222c11d0cce1c34721836f1725065e33392ec823b1c4c3999389032e04743828d9d0bde111433b85770ed604740cb85391b3a1c4c39988c30f3e22dc8ce849d11e517be5c684e08b9f048ca9c86f92be115de0cb811d1b3a1c4c29c873311861e7c3d7942d03b60e2a29cc197023a36743898b490a4f19d47214445832e4e7408e81970e2637da0cec087010638ca0cbc11d0e26111439988b9033a4e7c33d88c30f3e086c8c581970cda143c61c419d823a111429385391c6a3454389873311724e7c338857719fe38dc675819d185915de33881db0a3624446164539888a0dbc97645278e261ccc9c487051cae0dbc293849f13d61382293ce57032e1c4c39988c30f3e19c4aac8cfe888b047438984450a4e19b42878c7c8a4f366c72144b583361182222c11d18e219c43898705088a1cca259c879109617bc37384cc893f14e40918576888b22e49e08bf285eb021c041829e85b32234592421d86f61934acf414b8c76359a08ec2d91bc60bd43a4811d043a143c8c98713024a1ccc45b919d117e1e2410d852d0d025114a0886af0aea0b1c247849f1412172c41a814b2ac60c6217ac2f50e2639bc43c8c0d2b9a2fba17ac21d14c2047210ec11d043a0bd44c9844513961eba222c1230f5e09949ce42f59bc6087408e836f0e260bd439988b9117e21e43a584450a3657345668f6f0a1e32dc636948318d111163898c0d05eb144c0918b15079e395c6c78bee85b3264c6f1421d8e260b641b7871305ea1c4c16c821d023a1d243899187117e1d2c2878cb7201e2acc5f894831c1d0bd64c982d8843b1c4c16c811d17de1c4c8c388b92362083444c852704390b663338dea843b1c140918e610b9d06760be94f0832f0dbc3d74025896600941f0839e823b04741b78de282bf3b1c76886531d75048606b806e823b04840af8197023a1c4c39988bf0e9622e44258543043a2d2c6f0819d0c761a847218da10a2e27140d08f3a833b2d2c0ce95952322287ca418b46843b086c33d91af043a315c7258ac8824b086c7188e9b062a0f5c1ef83e8823b14e430485710246047496484b3096a04944998169073d06766258c4729062b1a0cbc12102be19dc3b58543093a191428787f1032e4efca8782f51b62066624f89292955065e33b876b0a86127432287f1277e35d4a8792912416582c981415f833231440af8c450e26145c8c388b91096271445b919d02421c1453f819718e61c4c48041979c6e317440195d9032e50c20ccc7130bb219948d9820d0e6622e40af870503320c6417f92f7033a0b620ccc7130cca)))) (q (q (ReplayFast.packedGroup 6 0xef44c1481d8b42544424586d282cf059c2ff472d869621aa38fc13902d91c6e0f493de8cb307a42e846358c7650e2306c67b0541133e833908304864312184c17302de06f409f4269975620d4058826884f709ec18483d986a20492184c27b024a0d1c08e427bac9609ea179c76b2bd10b566ce924d232109ee03380658e5e0192033c017023901960328067023a1c3413d9245116e1fec179830905ca133c1ec837b06021c9c1fc82d51c5e0c8c33e8575024e088c28886fd0c69133e92288b910f20f2407c84cf015a125c59844cf87a2234a184c8bd05e71c346b9939d1c8509ee6bd870d1c8602a6338830880cf047413d80a905e6019c97683d985ca380c59a406780ce2e32179c70d0e6622fc3a588b9023a09ec054870504e6158c1728db91c122cd213dc7b5117509ce333860c815335ec9768e5900cf2e6c45d406584f601941798067015259546e18e3f0aca1ddc13985670f1a52bc18386ff0dea0bfc69184970222277438d8de307b247d4ad8933306462c9433e82232ce50f665e28bb7270a2f5a139cc31180e30541e884a91066133205fc56d072502a6b2a8e3f1b8652bc716867d266615d405482730a8612749ef8dbf03a218fc3ef8e3480cb52bc13d965500ce01941ec8d23092e1ed45cd8111280e20749438a47017e19646c884ce87b309ec033941517360de4b2a82f7114638ac8dc8d2d1901019603386ff0e020f64301875700c9125e1a881e910d602ec1568d6527bd0ab63b7849684f70bcc08e8d2302220ab4386827a861319d454d42f380ce1c0438f42ad80ce0c2418386ff05e604741a887b507322e6c3018b8d055a1d4c24bc1e90ca50c66a8e906685e70f2408e406785e6019c5dc83191176125c71f9655015252bc71f8dc32caa2d2c999867d0aea09cc2a1863f093a36fa139d65504e5125e1bc965526f60bdc45194071c56159c3ce91b9196d0c6645d811c84f71ccc45c939d1c8603e42f78d7284e7125c43140a99b860de417b8c85173e228c83191b9041e2d32033c72d00ce0c6446a80a911764e744c98d6704f604742b6827316262b144b98ab0892f38fc4c98dc3092d02a645d872d00ce0c641bc811d0152546408f8d3e91ab1d1c4b744978e3638cc1678c7881530bdc34e88a3250e437a033c0670632044409188bb0b320de408e94152806399446a40679176019c5dc811d1ace4e74054849680cf22ec03343638c8a50d2033c3190246019c3b586770fe2127432289e481534f2c1b180a9133d2a4616790a69147228c73c4273a73a370c27486ed04e62e2c3128b5c897f2a443348ad28417115410584be840b081422a80b7047534fe22a84be8fe319dc32287f0998b02345514c7d86de4e3263ccdc32372218a451cee519023b944514b9f95462b9c58c8b9f15ad0a061b6828118375164a154a0faaa24d724eec119023e00d2141c2d10505112e63f843918c909ee08e844b1b86283c635941504f6159427789dd0eee1fec8fa8de8889725745628ab1161a2bcc5738b1706020f442254659a4ea158c38486db1966226432c4c05892232725e7c36718f12e7e3848d808e271c4c4a2425f8cce097a55bc6710cda2c2a514cc35158628a45cf47138e26390a504c6711a2126a66148c2f015a3012172c36b05c9228e1688b4c85d308a460d42bb8cf202c417482bb14cd218e6268c7518de3164254851527dd1ff631d930e8fc72d745b4851516f91ed66a5863b1a7d1c6e4ae89a88893083c58e430f85de19e410d95b50c8a2824454860484f7305461d8c311856301c25485151c8902a60548ba1179e05f413d95cc81531764384871b1ba60c3c18080a90f6a201c6f0430f87a2176461b8c15184208a43198e450fc621dc271830e81531c242ef944f0ffa47d2033c11d2a6a1c6c6e988a327961c24054899f00ce177c2248bc517422f944318bce8893374c55b83010891019e6e980671a3d11266e982290bbe11243da867f100e386255bcab7186d02a608e8b1716262ac40548ac4956f30f46bf948294ef08f496895a293bb2edc3128bde80cf019c6f048a39bae3132312c3d10c491c7e55b95688e371c7c5e2871b17bd1c7e38e871f19ad0ab653b8d2302220ab240ece6115e5188e6628c9c899f336c6868515196502fea0384cf19b602fc65944cfa80e31f431188a31bea32ba156c705055a277440e8732855b1c148c388b9117e49d43c48e4316722cd46dc84cf0bbe0ab271acdc318ea2b5c71a8c4c9cd7085c5b04e6192ba02fc5734e598cda19d4550499f823a2f8c4cf8c7e9c97340c0ed8c7484e7083c13992d72c01188e5938b8b0c462df2451c2d10cfe1ac445088a324ea1ecc84b948317410d8eb2a83629c6b38d45a6436386c62a8a71acbad18f631645fb83010e3a175c9ed92d69c67264c5a6938d16f925764ae8b0715e6145457349a9961a2bcc4d48ae696c311545b04ddf85a20a221b1caff162e2bcc55883631589267e61d8cf9133e34726ebcc97176e32bc5738c07133f05f46eb442d884e10b423c899e8c4719fc2ef86229ba70dbc1b58bf688971c7c25485d90895125e24b8c4c91ab23541b78ddf17ed235627085670aca21343bc879d1c6638d446a8dd31c95235671a8e4b11aa05f4a788bd69c9732fc6a38ce69c6b323c64b8d7d194138ce6038c151a8e30aa70ccc3d17ca) (q (ReplayFast.packedGroup 6 0x57f414f41e380b2541c3b585c90ada1d5c24985cb03a219f436b87f10c9218fc6e1871b068e078c5ee8c751a2630c438e94ac83c7374c0f187150bae0ce43128bb686730ce4a45875e86732b5c4458bf683c733d45ef8c370ce221c202cce730ed617242b687570926172c41f80590e360c5418b81410ed61b5c30d81e306720b0ca6441e3862a1fc40f182131cf1078e1bc8315062e0154904898d07c64d8c1d140598ed617243ab883f0dae18fc739856d0b960c140f18379103e008402c93630852122404f956302820c6c90483a39b4e43d20f1c1e329fe0e8a40fc3050ed617243ab883f0dae363437a8bb90e0218fc3f88e732a0e1d4424985cb1ba639ec40f8ead12dd39ee1838e78907f39cc3b584930d764b1438d842f086220fc1dd8059017a0f8a739c76b0b921d443ab85cb02aa39cc025816124760c5c0f487010dea0c1c1bc91010d76191440f8e79ab2e2902739c5cb02aa058418d461b8c360b046de470f89c60c84414861f0a41134638784d09cdf11447934e2f82220744093816c9727048c7178b929cdb1d9c8cc4e658cde518a655c147219d2f2e1aa8caa82ff0d542998df30e9a517454e830517964dac0bf47d586aa1f5238fc5330e3d017638c805d064539869d893769c8b086c13d48778d1a199443b4e358e4218f494b4e33a36a0834b254e2f8e02489270fcb73059e2bf270cc57b1db937e66fc86770ed61b342428d7121320bcc7034df98cee37de9bc9583281537d652083a69bdb0184040846d262d37a607e83c10efd31ce63981db1a01378e1f983cc9bc32c5c58988f324ed369e89c8da71e55375e766854b1d41373e3358df6969712a45a54a458e124cca3e5c67905de0a743e58a4525f535666e796391ab1371e3c48d329b7f0dc469c4dbb8cea158a6d6c20f156136761bc80369b37140427d81fc88e74b0c94f84ed08e657e49064d89807e01bcaa380d3203135fe03481fc96cf030405782fa852b0a5417b4a9596ce2a5456482d315e12d9e5b38e1f18ad0a0616782809adf03149804d678e0e1c2456f4d6181da0bea446c0af11192d9e16b8b6698f311fc35242df89160b7a619d08708e6423a548d50f010e24944f1895b13662a42592cb251e2d26ce4d98a8494cb021c9668a84881f48ec02a8217061a10da125c40f049525be5738b1315463af458b4825989a2d742f982cf051235844128d588e57086c43646c58c5230c210ad23b186621b2095c215025636b211dc3df07ae08ec1cc4603856a4c92186c6fd0dee178c395839d12de00d211dc13d061a1b1411d42158cf6179410a860282571bf497e812a94832994533430d8e560c32307c7150c1d08d66ba92910b45063e39c82350c760fe4a42936f031e0e624d7d31d2c7231e212cc6770c8a290412c952d135d350e2ef897e8a9b15d42a64d2d8cde1a0c6964d3f8c8e1d0a69cc66f1a5b37b4a314d0fa3c22c742eb92b699e31a7494390f2996f1db4abb89d312d1321e95f8338990b55d45948d4298f356940b94c338e4a1d949e98741028e2b4a602c547246d2b4e1828ad31b112f6e2bd87172665131638384c49797595c78b4bb98eca192439f430d861a54ba5cfcdc709992e1e383862496ab1a0c71d4a7f8ade12c453f4b4b8e0e2f2a594c139070e12e411a92ce89b31d1c26c4b25801655ba569c8a5067d188e06080c30d4d146628c862292f330cc1b48b86874b4a4c1d241b7836e25e47ad41b7836a06dc7c644498ce6112253cc17d1bf1295652a8afc94db22ec53c8d2294ab23645614a47823a28a61e48a15935208343389245117221e42fa83d10e1a49fc2ec8a5b180527ae1a889d28d331a641fb937c93cb0b1c46244dd8a6a137243bcd492a0221da4e9c63f02bd271e0ed925a9383592c08e426984d23852266c3d1099926ee10782869353592c032811c92fb0b444dd4973822212ca158c76b12e50a4e14982b08f071c043c148758ede21d2482c36b1b7521461b395708bdf18ec68741ed816607b22c6c4b70b191116384897c85db06dc95642e781b6589a14cc2ef1381098607f922e80cb111413d82611a2a491445c870d00ca0f241a88d231176044418382ed05ce0a64163885128be271c2f78c0490a31c149e089a885cf09a417342ed91760c1c1a883c904f6098468a932300ca02ec43582b513a635bc48282c705da02d413092451172212c991870d04f61cbc1a880bb03d222ec2a189d30df221440e687010dea1bfcafa850b06f605c424792cb0816271cb2991132122182c6cd48c586a221aa130c0652a0e0bbc3b686790da609848248d228ba30bbc6434445a64611140329245117e1e2413d88c51a2a174452d8c2311d630b2462c2ef0f9609841298201107223143e5820105de09ec52d89e4918b1d2413d924511724e7c4f5959f118a2aa24f5c27b13cb2af4462c3511d59174652d8c2e888b0194222827b1d6e22ec37d870d0e5e0d4405d81e9117621ac15a83810e021bd437f82c713d60dec0e6867d0ba2123c96589c72ca6296c51444458cda19844628749248a22e49cf827b1d6e2f6c61784452581267e5948e4280cb4c8c032494f85a2253a4c1c3d10be9137669c84dc80cb005c0324973893a15b4ae4496f827a2d52134c04f04d10be63368a150a2e33c20cccdef03320be246ac66328bd218e52a8a6d1a72) (ReplayFast.packedGroup 6 0x3acc0308007211608b483b82a500e6028c173422d80a6422407180df1d66001c845822d05ba0a3c95985f921210b767598ead1af2416a116c007211611a406487910f364a7c32a93fb092a028e30386a92c110026071907b000e422c00487910f364a7c32a85611baa0eac16e400981c2404c0d980e320f60184003908b08d2032405980a3092a37543549091212608b483b937f00124c442b0422d9ae2396c116861717e10026070901301be3acc00496208ac3001c84580e320f6375484984690192125435480df1d661ee430396088147038480980df1d66001c84580c90c4a038c83d80b305520a948499077077200ccacb40698b761aec84483c300d23c2c07180a280d3423c2dd86bb21120f0c0348eb301d2028e051907a80d31aec844856120f603b403445618786028e15482dc80d31aec84480a3000e422c23480c91bfe404c42d87910f3621a432a849523e615242c484df0d1655e484986210ac201a238dc4511e151aee003908b089a165a2ddc0072116423c23485bb1e16037c07180e120f6173c7599013000e422c064862580b6210c4209351048a000c03745cf800e422c06484951baa1aa484990910c3258222ddc007211611642cbd0850b2b100c848427d800e11448454239889a4222077c2092c0e184c7334007819203940758f0b1d6600e403780ef202603947858007020b066c7a64007820a42343c8929f01d6039478580ef202602bc13e8007210e2d3c20a90850642423c0c982391f91001e1e1800705bb396c849427d81ca3c2c84482dd210e0ffc13e42dd8f224a7c00390932b0e181c733427d88a64212082c0ef20260394785819b1e9a101c08241ff91923f22082d0870f224b0c0039093020a11b461990890b7607fc26f84f71ef256346c58fc883ff3a1c84141058f224a7c841810509be3a1c8478473028e3de2082c3e72aa60eac72d908881e324b4846400781e241ec15480eb1d66016c0728f0b007201ec0779013019258843c88007211e11dc0d987a0800f03ac0728f0b01de404c75980392c42001c034c1931f91001e3c88007210a03c483d82a901d63acc02d80e51e1601ec0779013019201a43d081b11ef2114ca2a908880d311d423890871bce4222003c0f120f60aa40758eb300b60394785803900f603bc80980c91bfe0ffc8438475082658843c88799253e1e843fb9083036606bc0d8908f1f923de4003905b04fa074c75682dc800f03ac0778173020a02ac00384df0a0a13f41f383ab0efd001e08280eb01de02bc05586d51b820cdc24683c103fe07f4003855d00d115f6383866b09dd156e3b288e48a9f0d4c4b644938c8e548221cc7192aa90e862a3923886bb4964497429d8e421cf2142c1db06de1e7c3be838f1bd64cb20f6c1ed186d097621c824e83db07b44098285171609741d08d1e850b07b440987a516260a7463d8367059e19d4046828504ae347212ec1ed102246741ae820d04ba15d4b2594d083db2c4c14e8c7b06ce24bc39a95571716347c0f68d0886bb2c4c14e8c7b06ce0d745c5892f059e204c3d289d686bb0a7463d836714f6124c33c81ed1a12076caab8e611026204466b939f233a153c67a825d0aea16542cb94d10ec20bc4372835d04a6545414d425d853a31ec13586a903da342412e817506ce555c409854f19ea4abc65787092bb2347212ed55710224674409939f280a34dc36f86e503ee31f498387610c9a15f412e454f8af205f42a7449396260a7463d83671a3e1cd440983a18742477c68943a1853a31ec1b38b131a3e1cd44098e57195e19b4aca41ed83da19e43b5829d10020e820f6c1ed0ab632ba0f6c49d053a124c3b5867903da15c471b83a28ab7156c68984c30e0e0a7463d836f092619f495b867117e61ffa2adc5cf195e1c243f882c7053a31ec1b7829d18f646e43338d1c89271dac33c83a18ab630dc14e8c7b058e38dc67a86a904d60e821d1d51b0eb10e869d28811233a204c401939f06ce05f469b94050dbe1bac37281f72bb23b7c8d4825c853b30dc1d1829d07420c3c68f43a187460a74354862506d60e845ef866d092518963848e57195d0a7614e83c9195e347468986bb100e23741b583a117be1c644c8959e853b0f246578d131a3a19941d186251a3e0bbc33c86bb107622444598253053a022c95b845e8d771eb4ae646259a261aa431283c91a3a1eb465795cd1a25189668e8891250e52da1d1c3c90745186e383897c87470e8c6848b8b06e232bc3848b130c36347c33784e90f1219bc4a7461b874634245898caf0e122e2c1b883a117be29ec3b6861b06a218940d5820d041e22ec5cd8d128c4b19d438c870906e2131c4c085a71489186e1a883a31a1232bc3848b8b06e219d40468bdb19ae14c44d78f2289271c649438e2c8747125c1d0cc3706d64c8c10683a10436344c33883c91a1d0e86991820d29f604445898345186e0dac5c595a5011a35746ef8d1f0eda06ae04686750ace0a243be82c7247a06aa0fdd3bb29f60d1499181fb276a53f41d0433986722c045858aed0af64ddc470877b25cd0ce65808aed26ee2c04576851515be0ce41e48ace86732c2c5768b0111c21dec2bd81db092216ca0f1d0ff21ee138c87e40599ce6172c02c81e30d760adc6d8842f086212241dd85cb0ed61724b3592c50eae124cafa850f0ee6))) (q (ReplayFast.packedGroup 6 0x3c2c03d8001024211e40709085000a016c42d80cb0f224d4494f9091083e102484690870642423c25286c10d921b1c35c907b21260aa423a9317106206b426f881c82430384842908901ce114c78540e1800200f620a9090807311f4888400181be4214845803d02823de419b8039211e00f4070908d0002137c2739087090e532a000c03d025a421c00081b5024104b606f85968243221c7e4400181c24234845800100261e4409681211d6504b60aa803c815f4aec83d4013a53e4b0c1f38013025900f684590130072423c06f908501ce10647854039a116038484680df210a00e480981411ef2041c19880d703720004239882e8073038406f9085007207440398170807306cc84580db01c242342d380df210a00140a18eb300b604fc3e186a911523c2c03d803910b600f43c88383015e091209fc1b301b6210c422862526a215ac42d86852b26240478582cb20b64e5c83d410b81fe492c0e29082820f055475940df81be422a076cf0b01cf001441a40e388224242035c06b02e10386077908b01670014059908481bf0014059c459106a3c2a057c2a3059a0bec83d40ab8282404a051c0a309c6139c8478f790282404c0c98fc908a209da051c177001247a430f90890a3a16b42d39013211e58b47e481412b1a3de2027d5bf0a3d0136273800982a6216a003c14d1ef100161168f0b01be3acc02d80e320f60014847804f202606cc003908b0b5601342348009019202bc055907701460a3c75687d30f221e5c3cd856b0caa358c0ee87c31f920b343e840ab80b606cc2d5846900fe0a94120937f05ce15ac9a881dd05ae1f4a051c0090162081c131404f815e02c405982e11e160134003908b08b211448428e0721110136004804d1f92013c78581951e9a064c80980ed01ce001438083930eaa02fc95786f502820c440ac8ead211a558c3a0895c809f00140048701009a0e4c3ab8fc901c2404c0c88f4d2b4a0c441838268809b223400440058c2e3c2c0269013020e3f240c88f4d009e002400290850146001c84580ab089a42241e183e8820f001484280070012422c0858d53047100160028eb301be1882002c04d00d600140b88009009a404c20090870b76038c83d805b000a3de40d880072116119c064810726a24dfc83b82092105041e0358009000e422c064806f05ba00ec0d74005801200140578107060a04fa026c04d210a02cc05880af05c23c2c003908b08a25094844404d816602c405782e10d750016003908b09be0134842839d1d66551c3c8929f258632f484384f50a0642347bc800521050e76026871d21090136003908b009a0cde23383318b2a421a026c4df0012001c8459083009a423427a84f7210e3de420d8eb302ee47a41df404da1060cdc28980090dea1c04055804d066214341dd839d24ad0cc61988008866f420c0048eb3066e3de4198c33124ad0cde003908b066e404c2d680c91bfa06c400287b725d647a432a87c70f2e3a040ee87d3078319b4ad44005866e404c0d884df000e422c0648e230f7a0c740028379070600f219bc4df001202cc05780b105c23c2c42d879125860cdc7bc83bfab1a2b047e4433780120cc40f2837684ef58b484441af86223d3207ec8931ef100f62d693592c410026003908b001203f40d7803d210506be6ff846b08ce11948499087211213ec2808db4807b03f43b98f0b0b9e42140298277211a158475980e12026001c84585ad01c641ec0048dff007a4b7435486ad2126424441683bf0c2500f607e84df0b9e42143b98f0b01c2404c2b08eb30012001c84580ab1bfe001401d803d1e9a416c0d7908711363de428284fd1bd106be07e84df0b9e42143b98f0b01c2404c07185611d660024064850308063de4a6a81b11eb903f62e7908504ee42342b08eb30ee63c2c0709013000e422c2d680e320f6016c00480c9015e02ac6ff8619210e119c3cc909305521ab46ea8e3d25ba21047bc8003007600f43d086d51e9a416c84181af01fa0cdc7e483c10efe157482f4799800e1dcc785827701c2002484180b3015e52ac43d856d0ba61dbc3f546198b2e173e13b908d0ac23acc3b98f0b01c2404c003908b0b5a038c83d8009079e028c6c487970f3615ac32a8dd5089a424c84483c30b9e0294480838321060ddc95c88650c3210c23b9c61700111cf622c90848ac3037c78580e720260024003908b0ac21c7606f86bb9e16001c4cb4277801209dc310cf0b0c2f001c845845121121164a1290848b773c2c003908b08b215868428419832611447e4958b211109de004827d01464214077c4192121028e071907b01be3acc003908b210e119c064803f2122227403786070f221e6c9a8865501461aa43569093105a420a051c00721164a7c65e84df01c2404c071907b08ce01840648dff089a125484485a528fe3f2403e81af04ee4dfc841909301de41da004c0a300111036843827d881a4242051c0af016202cc003908b211e16ac80982e11e1609f4051908884fb001c84585ab202602bc05880b305c21c6a004c0091e1608b6116827d211108b6003908b0166028e22c941b210901ce20e909080d31e4442d400980d2421c030908f000e422c07180e120f6404c0049089010201cc84982a90d5a0b9a039d089000e422c847844d210a422404080e1202606cc071907b01be) (q (ReplayFast.packedGroup 6 0x3acc84380d300de4d446f6405380023d340c88fc900e615240e1805280e7001c844808100ae421400d846f036601ac846804f1d6600047a684c70b52023c42b80730a39023e00390890102015c842801b08de06cc035804f1d6621a442c80738816108484384e3211901ae035801b02b2421c27180f080d702740358eb300023d3402b9085008a001c844801b08de01bc3c88797253e187c4189087080e42342d48d6c80d7001c8448057210a0ebc00d80011e9a102c21090871b46423202bc0011e9a066c0e78f0a8037001c844801b08da1194843908b00ae0ffc8424057a11e001c844801b08e2424c0008f4d08c600142298f0b0322020c7e481c701ce031a029c0011c39006e00d9082809f016c06992630145006e02381d1000205cc0908047211a423c003908900023d34002908b007a16b47858083052e424c00d8eb300761134b1092dd210a1e4435680530fba41ec0478da5272e09ac83b905b03e651ba00dd08b000e4224039801a808f03bc4969085000e01aa010c63d0ab5001e0108f0b000e404c01ec001020900860039013007a4214023908b01b60084231848109061214843908f212616ac41c8eb3113a04fcb114021808e422c0039013007a421401080011e9a013c02b84df09ea13dc8438f7908ce20c48f5954880af013c003901300023d3406f81912c5e3f22027c0072026011c845803d210a00047a6908f032220e47e48eb32a8e1e4402780ed210d013e13e8020808f24b40104007804224b4010908b081a008400384670042011c02b803d210a013c75995470f224b0c9a880d700b60014906908f0b7a51fc1388fc9054601f40da931680af00047a680f7000d013e0b18020808f00f48428021008e1e44aa380ae808f137c01e908500424a7c9618cbd210e13d4085908e8083483427687b7279220c201ec0ef004301047858021008e0282010c021211e0104785908d1d6600f402b80d5211641ec0ac9397210e138c0008f4d039e26a484284c7009e0c82010c0a50042510a052c0411e160286002809080af3acc06b803c808300047a680410336404a020c0011e9a01040ca8fc880830104759908d014a421c42d87970c3e1e4c2b48791253e015c84780011e9a157c06884430142421426f84c7075a20c41f5851f198211d426840d18082015c847855f1d66423405290870906032c0008f4d21160684a2a91e702ee3de2052c04100ae423c1e180fc808301042058041080a04b2020c041210a105c0684041a11a05247bc8459210e00047a684c703a201046fe84e702e2063441880a50a75063626388290c3e147422d81a1244505c6aad91eb06410346843908d00023d3484580d1032a06847e481491ef205dc0c6908f0b4e05c20c6c55f0906479a0bbc5a502e2423c2af8d530062559a0b8c4e708ce11cc4208857092a1f5c29040579d66032c01ed08d00023d34759803b007a01bc3c8929f02e242141908057210d05c601e8eb3211a422c0008f4d007601bc3c8929f0b4e11a496e8595210e138c12683ed076a183a01ec0011e9a3acc01d806f0f224a7c01e908d210a0c848438159881242420a9c15300dd04b639e908a81fb58b407e8fc8821700047a684df09f257147bc4107800a22a207ec001032a3d32076c47301f9039e161908280af165402b40df80023d340e081c7202606447e440af82c63aca035c2392115015e842908b089a4dc484440138dea39b2000c005106a3c2c0008f790282404c0c988931f91000608c8127000201ac7598057210e004c842840b01bd01ae096806a8003004c8428001015e423c2df80de815f02bc7e4812d211a2cac8f4879701da041a057c887015e04b40938057210e00042e580b3881605c2057c12700ae421c0099085025a354c84480af02e2102c05540af8026421400085bf0157113484540a3807e588202bc013210a001441a8f0b1296001441a8f0b00ae422c1f2800101563de40518c330b7e404c0c993871f9102ae096908d002642140a18eb310b61e4494f8321211e515405540a3825a42340099085000216942738831105247a4327958d1f9203fc6a9908f037216242a4818c80af02cc009c12d211a00042d2800500ae22a42b68f0b0b2a421c05190890886372c752908b211e172c619909301a2138c85081411f9206dc7bc8c8d01f6004c2f388410d0e1252051c00500ae22a478580010ada028c75981552026064c0858fc88147001402b88a91e1604b484680010012138c84781770b6e422a02bc12d211a00042ca908700ae422c0e78f0b014642240578eb30012138c273908f1ef216fc0e59013032607fa057c057082e422a051c0572b06422a02bc595210e04b4846800508ce015c421884126a220d4785885b1d66050c0aa8f792026139c0d8801280af165484380a302b204b4846848f00ae00042d280af1d66039c0bb8f0b2112216c1f18797085e187c2fc89a90a42138c273908f1ef258b405540af8b2a421c096908d08ce123c00085a5028605547bc8d272026174c2738e3d0362036c6e2876b0546004c3e291c7059a02ba0acc00502b105de073871a81db216c07640a3800a028c0acc3bd211222a438d40a38986421c0398eb3025a423407380a31e1504b62a1800081c3105c75940ab9f92064c0554001800a20d400080e11d660486211909081c3) (ReplayFast.packedGroup 6 0x3b3c85a91191fd6032c155813900963e3c89681b501f64d4a025c0b9016e00bc39c86a6805f00a426f81f9005e181c1fc814b063a012c04280892232444c7f59587105247a40988f8f06664402025c02f0bc200a40fc814b001207bc21b402f805200249688dbd016e07bc20740298012006c1b1939526f619dc1ef8029009600bcafb8167027a0812017c04b0052006c9ca85e526f60d8c004802f1d5e538419589e8805f00a4af5827b00364dec0f693950dee1bf4004832d005e02dc05c8a850d4e1a34755402f80364dec9ca86fd0dee0cb402595eb04f607b400483630cee0f7c01780290de21bfc22a813d24de0d0c1c8805329ee0cd4755868d1a1a4eb40e68e8480a7006c9ca86fd00961bc409e87f8809700a400d93950bca1bc437f86fd06c60f7c33b937b001208f475780532b6a1db4177801700961154061849907ea061c4de85108097014c004802900364e542f2937b047a3abc37f82ef002e5074175876d2b6a0d8c33b83df005e1bc413d95eb00964f34063926f237604ec1054053801200a400d93950bca4dec11e8eaf2bee0d8c33b83df07ae00bc298850f2a1e35d422a89dd073653b2025c6770096021c04180b5016e0e0414f95c71521012e9ca836307be115437886fd026624ea014c5312bd609ec00d800906c64dec33b83df00522a8c9ca892508aa012c250926f093204ec17888a90c19012e58b8667124a10bc1fa93cd0eaa012c36882f1027606148ec85751bc1012e35e83b3053500be24e85290ed600ba014c27b2bd6006c5fc8ae70e124e5458b937b03da17541b88028805f0064adb93cc80531a34333897f04ae2b1200dc27b2bd654d4014801b162e2c64551804b03da014c30287572bda2b9c01788f304b61d6c56283691a6500be13d95eb0036014c30287572bda2b9c38487530c02178c58b8b19009607b433f80291546163458384911c4200bc56b4053abd609ec00d804b03da00a455183cf07b62b9c384805316324e64219888911ce2c1a029c3cf162e177c6628052809757ac13d801b162e2c6402580090e4e372431a9449235e178439c82c107ae1d3c01c84b715fe17bc17e89ed160d006e00d80090bde550a01cc4571bf5006e01c95eb003500e600480570d3a00e202bc02900120bdca0f91c303e23aaa01cd0f31db2092483a4029abd609ec00495211d12420433d83cf07be17840f689f9005200e45d54053aa6a2c5c58c88f30cfe34ac32b4039811654d4129828d1d5e2c5c58c9423112a1dd422f8461086623cc2488889160d00a633d95211c290026af5802904f600e4004804b810e020c025867b053d012e04180871bde09b44ad40098052002402583df07ae056c30a404b805200240ad8e1a805f180437f88ba801300a4004898b0c010026af5802904f6012c39c81ed001200e4202869d005d012e01480750a62012c20b840500a6063c1e6831480a700a403a804b040608ec11e404b8c0218d42f2830d047900e60148363272a10141ef841b0dfe3afc01c89bd08a900e6014836308364e542028ebf0cee09ecaf5808701060a7c4ad814f2a2500a60058739007200a4022c0b701721a9a014c0450052012c7354039808a00a40258e6b008a19dc00c804b010a022405a80b90a62014c202840b19c61b3437e86f70de21d541e5809328e64f4401c40538a6219dc00c80530d9a105c67186fd1d7e48cc0a240538a6202e405a8089010a1d343aa80930a124d240a2404580161ce4af58053008a0f5c0148168808b002c39c95eb008a002c029c21b1e2e00ac1bc8067152101162988029009611542fe87530eae011420581692a2e10b43ca858b0a1205242e64045805214c4022404d8b4e2d52022c42707e205a201ec351008100be1ac912c805300c4014802f0096287401e841b080a0f6c25d800b0e7257ac099807724664b6caae870b0aea083410d8dd1023a013201ec03d009601060188029005e10ea01ec531068e04cc25d803d0a1615d4022840b07ea002c39c820d2bd6010433b8ce3279a1bfc3aa876d2bda0c4c08e8d1b03da1c5498e804da82a31ac4b78a451049010610d800b0e7257ac020403d80161ce4af586f1213217f433d8351023a0a5401e40458976002c39c95eb02b604cc919955d1d7e1bd484c8d1b00830d4417b811d007b228c678403987e213fc0a28133006a07f401c403b974e3184a418c62807317949b3400781620adc11740018002165c0008007211211340ac908a803709ec943400981c60002002c82109d6045a000c03d0072421c00d9013000e42240008f4d000a422c0a48eb30076035c0a94005807a006c8098039000e422484380011e9a00140a48eb3029a42340048f0b2aa6073c41490850c3e131c28f9391135100f600d9013007206f484384df008a4234271908f009a00f4020404da10e011484684e3211e006c80985bf007a422a022c01b2026053401c4041aa22422a01cc0011e9a3de407b80072112421c236801b202600f4845804d210a114c78588391d66010484781c10b7e00e4022883110524f248f4879b0136540a026cf79007a422c84381071e160384003908908260134846403d800e422400d901308a21134785966b2109006e01e8f0b000a006c45490848037001c84480ab003606cc003908900023d3402b9085008a01ac0298421080e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6492288c30f3e22dc8ce93890e0a15dc578814d15aa246c48b8ac329e60dec91f93a503a6075c2c282a901ee499a0accafd029a2b54561817d292a2bc40ad81591209056e0e8852d068e2c94b254159822214b409c83472c96363c78b41538ece05e40a7cae90a8a466ca1085cd08460f820a6c91d07920d44572886b0e120b1c0a68b19135208341448aa11c8a2c2c52383d1190a113c578414d83d2150c48e876f06a221ac05d82b512522bf41e48ae52436466c5788aaf0afe1a44561413fa91a0d549798641162205e458280df16161c8c18e80f115ca04fc91688db10f21d7209fd48d0e4603c457280df0aea15e457e84b7264e100c585838307a22f2a09ec355149104eeacf875f04a619f43e54135841a0a12098c349042904b6a618bd6824305f4020410b8db23b7a083c17d241e34da082c9c5008d03f61eb88f081df2a2c71d844d0ffd015e1358e5904d60db497688a28083015c5f680ef185601046118a472646083492288b910f2041a020c0ef185609ec10f81211662015c5f68abb13420d440208e6b18523ae461340f786e2032a077c05717da153c6128353157630145cb80e994ee027202bcabb070604140858c2301ee30ac02b864901de03a461240ef9576015ca468c0b0c92181c2eb80fd008e018c28980ee81ef04141c1872f01ed042e08581218cf6391410d8c2b0c8e045ea9082691459042e55d838316622d0c167867525da30ac14987a3008d04161c181051856042c6118e4516622d0c33a92ec821704146159245117221e4b25820d020f46d461341058692041454e820d281a308c1a48725177230a4a848c24820b2aec1a48725177230a416b8383024a191c3c340ed8c724c3a02bc05701d903f607e80ed157503f629f864901df0d541a0405780ae308c5f6836f01dd015e31c8057261e2cc417b8bed059e0de486e40f7823a30aa078c355172503be5f68085185103b66148b970872309202bc3030cee015c9ff40e98a8e039e1aa91d2815f02bc59340e38bb21f92070c2d72b55037e32395ea81ab18e414e40d38ace34a43cf848f071e0744a1040078cee0bcc0034059abb222e2022c7091c5900663468e092ac24d12003c00700b24f7a003c645000e006433b876b008a034c33b876b0186037c06a930f2799035622381cd006e016406983a701a9037e06986770ed61b3c987862281a7034c00382350fe1034e0698007003252ac14b876b00b249e2022d4ab18ee061a003c6770ed600640038591093a19149e640078b22164c33b876b0c6e17843938045057e1a6c00386ce808b18dc2c986770ed6061c36b80e913d9006606f86770c8a006424e800913da011206fc0b9016a168a06dca7b0d1a2a1206ac5b70ed63ca46ba40d38cee191400c40d18cd24bb202cc6450cee1dac02c85c50b824efc069875929920342069c76b0cee01642e286d70b8216f41ca887501a337e401b40598cee1dac02c85bf0b7218c436b86cd011254a435b40598cee01646fb86770ed6171c06881eb2a521b3a02cc76b00b21b32068c67705e61dac24d85c30745032e33a84e0818f380476040af9b5a2f72055c5710a6a493c45840a58052085c0048399156605a2051c7170af62912050c70723c215943ff820d0eee398a04ec2290001026eaf18a9081271c94a25408fa48a230c3cf87490d560dea045d6250c1649ec41540538c7e10ba025c86d0432084c91d83050e4a085408c804b0a8e50343a0951515a60f1c3a98143026a067447b848d075610a4a888052810f3b4412390d480a748ec0a08053010e0b0c63c40879826445489590392702449a029d23b10da050410983050676224c6de94e10546304c768910b222a44ac7f69039224e034c3c2404b8e9a07bc0ae9238808f012c0298349180a310c10a804680e725047684047993e011c5a9805300960d24395807319310216335954100d7204c39a4053976201aca82805300960d4c03bca77000101d6323833c80d7012c2a7805280af10043e6405380d6327c0258e35193601d464c804716a6014c02b4075808e2d4c10d806b193e012c5ab86f10c864a5a035cbb10096011c5a98075193219ec10d82b900d501d6621807395ba0b5c33587072b562ff2035cc9b2a0a4a22029c04b17624b44a8283550001012e025836b17f9012e65092ed0cce3272023c07500d6310c039804b069a32740238c9f0d0209d464c929d15ba1a7472a8d3880972ec464e8047193e01ac62186810a9e0d4c56e869d2a0a29dc7088d38808f2b740238c990ce6083c0258ca100e6267a025c06b18860d4c5dc87250096014c5d8404780d6310c3b6867700ea190c8308bb10a9e5414ad7804680eb328438686751c8601ce1b48bfc80d752440358bb117fa1e3c12b8c9c80d72ff41b6806b193e19bc03992ed194101ce0358c9f05a60e0c135834905ee389c47e406b80d62b741b695ad27a6326464d806f8bae1122035cca106ba2b7202bcc4317fa0d9c02b8c9f1f0a15f202bcadd00ae3284b258bb11c062ff202bca9d18862ec433c87070ce234945fe40538e4219d456e95050c92383402393f71885011e1ab8353008d012e39087650c9256bc5d882230cf232745a983ef0e42326c5378885273e58cc5fe402f805e1ce4014800903de103c0178001063a002426f8085010e01e404180891e4e) (q (ReplayFast.packedGroup 6 0x2744b8416b82d606862a3806282ef020403d807f1466305c32d416b94ae05ac4ac817700fa020403d81af151228cc41b934f034229a40928345136226241b592c08343020403d8a330e621c1c0d041af82d625640bb808100f6229c1878a0314d2370c1e8845f0e620686274836b136105de3338a8282d719d41b8807d00f601fc1e48a030e12159c3be878103522124143411b828e48ea087c30526460d14abb924281b7036c5238671135208344cf8b43015a1f645ac40db933a036c5bb8b45021e555c599410f8e0a204caec8b8081b719d44ce92ec80870dcc47f40378cf20bbc520880c805712bcab4966900560f542578d970eae134c17a839e80571f6401b804300560f541ed84af1b2e149406d81fd006a04cc72487f90bd6136a06dc52510c6036c099811b021e156494a92db037610140b540db8fb200ac1ea84af1b2e1f2204cc67905de37d2015c3db079e149425780b51bca051472480db013200ac08e40db895e2984a3940998e46036c5358a3f01322a12021c7d907920de201bc5250fb212bc3a786ef0dee1bec3a387511c2e259c96f84d507aa0edc01b86f924ae1cec0bb883517560a843f98201008505de3a383b7006e05dc0fc8d4d0087010c2028a86831f2b5c63e8b068313593437384cc80c70d4c031414d897634f2031c7690e8a19240c7814d151a08340d0876900c654243a2864705b648dc53b8df3031202745764189829a2a3410681a10ed2018ca8487450c8e0b6c91b8a7703120f240d78a73013a2b7a0d7c09d16010536546820d03421da403195090d061d143238df3246e2ef40c78bd128a6237c3c48ed680c72a340d783c900c61da43a2818f0c8e3402031c0630ed21d14323814d194d06be0d085d7041a1da43a0819f0ce22c72031c1a10ed20b6c6f99237178629dc04e80628343063c3b487410dea0c5c0d081af0246011a0d7c1af0ed21d1432481a105b606d46568027180106d63b487410dea48720d7c1a10ed20b6c6f983c9191106860d087691be60b6c3a2864919aa191c665866b03121d0438583d10966364466941a183121da43a282db09522a343248647041a06bc6888a09034106be16d81af0ed21d14323818914e6063c67e41af83122a3410684a90cd606820c7d237017623146b2818e83430f44a3a84cc831f07a43b487451be648dc2e58423126506263b487410dea4e0a0a6c76906a61d0437a8317022229ca097ccd10d8a33ba02cc1a100b2145c097814d0362300a0a6c12f1352083402c87111b2504be0a6812f1352083446282c700b2145c0d78705194a493414495d31a15053602c87110a2e06bc38287331172053429c89651949053608e8347036e016428b8c4906de19c40c44059836a04741828059029a322c922818f1171053602c81b5029a04720dbc5d90cca521c96c4059836a06bc3828539199a49141b78058836b06bc09785130e0a1dbc0f488c501760b1c15a89a9041a4ed40da8ccd142624a492682891242342c14c8b62836b26a410681b50cce4bd20dacc11036319c452d41af825e001c17c85131c8a06645f492ec83331dbc0f488c501760ad40cc412f834206bc397851913ce25740d8811d148e257c722827b043e04bc01e8eb902ba3dca0d8d64b248a083445c837110f204bc8da8e4512bd06be0d78e4503421464b1e895e835f068428c80d1025d068609183c913fe04720a6d245117221e471940eb817216c416f40e5829a2a9a045c2af0115033e1b387de80c3511c54c405b86aa5032013c36b0af61c5c336933306d619b424881af0d161a242d284df0e2e15ec0d086a900b616646db8549019e07640ea802710f6397a013c483090e39fc738808100c20ec401340cf89221c5c2bd95450b65016e1b5866d092206bc34586890d06169426f87170af606843548e8b00b637742d986c310de11ec23c88031cea3a0c6be83b11b0e561a02dc5a503b2075402d847b08f239d474183b101020df202dc4a51b6603ac0728e391a8235ac02d885b26a2033a0d7c57b0e2e47f20d0c6a90d023a640d08db711063a420d0ce9710e63a2a0cdc70712210656320874283274c6468241918e0e1fb20c7c67110f20f444b9938e82ff084c150415b84362a720acc2d711a9012e1a4804a829b076c552413f83b62b4202bc06315aa024c557814d1632015c582854706aa04fc578815915ca294452a4159a5fe29cc71784f080c7053458c8057160a153c90d8b1115e2056458585d707922b9428a806282b30534a328b188127053458c8c0515aa0564578814d163214cc0a68b19153a2b540ac8af1123a024ca8a863902fd056602b8b0503b60dbc1c58b99102105360a68af100ae535c582414d80ae24740a68ad506a20f246428a07148e2c2c13d821b144239644a2414d80ae2c141b789c680af05340ac8ad502b62c643828a47161609ec722820d1542015c144415b82b62b0a0c6c34f0e3d04ae1ed812a82cf0db40b341878bd22452033ce3100cd0616018896a82ef1d1c4e5417186ce21fa0b3c66f1219057610f8e6a82b7056c57e817d06aa05e4a4a8af082b718245728709029a2b540ac836f02b62c645238b0b04f6086c55080571cb246e20adc60915ca1c240a68ad50ada1d1c1b787670a8a0d5460f8a490e822ba433085f7041a1c842708b0b27c22c420acc1592336) (ReplayFast.packedGroup 6 0x19ac010803582d601e403e80812aea0d14182932329f6084c1068d490be2068c2ea87290e0600d43c18fe4806b1ca40808d5b006900862f6807d00f601fcaba8345264653ec9598f0f1f9635dc464400d91721e9400180211c8a4c8c106806b001a2532035c07b00fe19bc009828706d223d2010c00d14b9004e03d807f05050036001808100fe232c9224005800a00344ed4005800600144e48007139a19c452d898e800b000c0098931000a26e428d80031c8a209c4e64013800626a4106870500fe4e6a002c0031c8a1f6452389cc8007004c04e802112c2000c498807d000a1eec9a794ef131d001604e8003002624c41b8807d00f603544e49401000a01aa06ac09d002601ac1aa802112c2000c498837100fa01ec03f81a7035207440888379131e567c46c879d1386238c9bb922d137e15d42d485ab0e4612dc2998507227a102c0b94021813a000c009893106e201ac03e807b23360d3c4e480d5034e06a40e88111031a26fc47c898f004e276c01089d1034601bc4e640d58f7e1d6c3be809d0026000c498837103aa2752009c00300d601f403f801301aa249c8cd8943118e1eec9a7813d9a6e24aa06ac003002601ac1aa807d01aa07440ed894302f2054c49c856d292a24f206ac013000601f45e7892a80270dbc001806b00f601fc00980d5027a07440ed890302da1efc0bd816700ae001c05481af050d05b6035854506de000c04e807d00f606a4088835502e605b41bc931d11263bb209ec36f00fa01ec0d387711032559206ac36f00fa01ec06a81a70ee2206493040d581aa0834167801300d601fc0ed813d036e1e3c02041b780d603540d7c20d020d04f64b881078ece151409e40d5859e0dbc03d807f183609fa009c36f00f601fc06a82d30026059a06ac0d5041a2a7403540d586de01ac03d807f01aa015c167827f0fde1dc48cd8a5281ab01ac1b7807b00fe56b49e981a301aa19cc2eb88810be1035603d807f120e0b3c13f801382f6205c1c4400586aa004c9124003835e000c00280d5008e289c04e89c900d601f4040807f0a7e010469b8107292a201c25386e30dd628343d893a10e461f642ba850b1bb225c206ac09d0986070a001c06b0ece001403e808100fe035444a8779037a000c0db88ad0aaa06e41b78667134906e604e89b9005626fa0dbc005013a020403f89c314560dbc9034003800a01ac3b380d5112a1de40de8775112e1df43ad809d000e06dc4e18003147106de003800500d61d9c06a88950ef206f434a809d00f201f404088ad0aa61b7409589b913fa0dbc33184ee81ab01ac3b3800500fa020403f81b7037a196c32f81b90346001c06a8a390a6e22b44fe41bd80fa020451a88ad0aaa15444fb859d143506e603e808100fe196c466865f1abe28ac0d188ad0e4218f48ff89ee836f01ac040807f0ef206dc0dc865b0cbe357c71a81a2837302744ea8a5d06de1c1c3388564836f219c3ce809d00fa01fc0dc806b010201fc32f81b6835f02740d7836b06de263a0dbc0ed034506be002806b013a01f4040807b035e270c5fa88670efa06a4088945d12c223644c741af813a001446381bd0f7505de3838d68801f1c1c97c4005813a01f403f8005001e269c4ea8a7d1a6e202c3b888c71c6e2932007c005013a01f403f800f039e05dc0db81af131d06de33381b6839f01f403f89ab1a6e276a0bbc07d00fe05dc69b8e37139105de71b8040801f0014040807f1012202c3ad8771119a197c0d1806b013a03b44e68a63118e38dc5214005800a01f4040807f001e231c3df87bb0eb64d3c32d8d37134d003e04e800d8102263c4ea836b049d0016040807f000a196c44b88950eb61df43ba800302ed001604e806b00fa01fc4d389d5149a34dc3ce88e323de491c0d140038cc6003c006800300fa020403d807f06de117c6999207035200141e941bb8a2a16ba0dbc08100fe0dbc46387bf0efa1d6c0e74177813a199c035816b010201ec03f865b0d0205dc44a89c90eea1d9c2b6852b14623ca44df848f0a82273438b85c90bb21532035c1b7151202744f0836f136207649cf806b124506de04e89e10376295c46387bb269e06da0ddc09d13c206ec51e800714d201fc71b892312b2083c339828083771dac0ee81bb10cd077603e8081115a15442a98a030aea12b42918a2283b302744f0807d00fe34da0eac08100fe19a40e7c65d0db6159a0e1c07d010201fc4e48a270082011c9a08d36837b01f403f934f037a270c69b899a837b217403e808117e906e64d38d3713a902aeaed873e813b027405581838a82018a0b5c183045502ae04e808100fe2a0c0dc81bd14d2001c54480ab140605ac44a865a815702740de8a69037202aa0deca83119a225c0ddc79d036d06e63ab874f0cc22a0c04e808100f601fc49181b914d22844003895915120dc432d82d10fd106e6491866115060274040807b119a224444b88950eb61eb43c0877511be06e44ac86791512117c51883d1236a123c501820d25de4c8c2ba9445131106e603d807f06e226ea0dbc9b1036b01f403f81af86d60d820b5c09d0ede01f40408779115a57a451e409d835e020403e816b013a068451e83c9140622b43bc88e110c2213403c8351245a2624a7d8c850222351c51141af82d602740d085791479027652b83530a9e301453b89030346))) (q (ReplayFast.packedGroup 6 0x1b462983551c4e46e2056c0ad03d9022e5b2808b03da1c346708aef00da314c4978c0e815b2bbc0368c5302b2334a045cb6515de01b46298cc303b6498440980f119121c24734406d834207b40368ccb0362303a036c06d1986001c66a81ed1c8a2bbc5b28eb919a501b61e4806d199607b43828c890a3639145b287372712303c1b480ca80db07b403680ad191101b63ec8a46807300e401f8c4d1c8a012e62281a3189600fc62692451172477c5f3403f807206bc62381a9248e012a01cc039167a06bc62381a90346312c17b946b069219048694039830e31140d18c4b167a19bc0d78c4703520c744da8c4d248a22e445f88b710f21f6c3c48853158e51ac732820f11a61ad4386868b0d1219f48d993ab04a2175437385db0bba088c06b803f011608ccad987cf1b0a30fc03680390b0e04a42794187835206bc0c38c46835f068c6258683036a31140d481af189a056c59e81a318962b1c7328f85113d06be92288bf0f12068c62581af167a399456341af835e06d60d18c4b0e2a1a0c6cf9329158d06a608e8c4d01cf151c0d48c470c82039a0d4c1a318962e8c92f8ac68347068c9f581a906f631320d7ce45188906a60d18c47158e04c40408ba2834738d40d18c45030e047462641a3989a291c0d481a310d906a692288b910f208348da8c48834731341a38a46830f0d1c005410d85de1cb2084c34b1909013e1a289d28007000c02740f5800649aa053c00323b5020e00187a680db000c22040698006360a01cc003262d0046001938a801721b431d85e10072548c88980110c0e002c767806908fe01b4a0d91192b0e4f243cd80a70106216c79340a78c7600e48898607002201a423f806d28364464ac3882923d20f7c1eb85e1030e394c1cc80f508ad01b62f09099034501a62f0863b0072548c0059113030e004421781b5085500e631d9371223200e488f806908020422034c63b00224dc488c8039223e394c39485e10c4e539c034810d13f501a60d4863b0c0e101476780110c4e000418e81a726e2446401c911f01ae01b483783db07be44948e983f907e60fdc2f080a7000e27644ae88cf29aa42d49cb81f51e4e4a9403440a7a24a474c72987290bc2539c0d790d329aa228c492895d014e115a0d7c9190d4506a631d9371223200e4084911e807318ec2f083ff287255f488487e108a63c9a008c1a70c761784394862d257a004411b93710072101c1ff91d3287255f484c89f50fc20ff412a92cd171d00e631d911f07e64dc40d48401080a00e20d4c63b2232042622691088073178431d862d1ca6474c21883df14ca00e41cc8109139d069e0d38dc90351069e0d385e104f618ec0c39523222608dc0d79125036a426412541b58c76104c2fd911f036a4464242933c836b18ec3039587105247a40da832f220106d631d8e531aae03d41cc810d810639ba07ac31d01ea04240868f8f086a3faa0d7c63b005e01620d3c63b005e069a0d4c63b257a069e1fb83f3034e447c02c9125080244241dc844d2231069e20380592249068e394952313e618aa0ccc2f7043619ec18d849304d106360c48e25042610ea0c4c2191b5105ee636887a82db150c0cc416b9a0623646184167872e20320b1c42b02c6109a078c0f102462c3a0a9c5790afe2eea00ec01d007902ae3b28643015504f63b293dc8203387c63140ff99ce0e3463240d599d2491c66f409da8ce51445a04081845201fe1aa807680fb0d4c2a7807680f733f4580822917a101ae56d919b180a31045fd806b1906523406f8c95192201e6383866b01c101ae620804700962d441678e18806b097c0039534804b395c0128de512b628fc4d98ee8804b048c1ed8a01004900863848566801b0dc403740058cd2528a001c00311720032001c03500060014722806b00f2048c106939f0042200c43c807d010200ac33889990bea15541e784c1133501e64d48002800b01e49cf80210f4a001403d806b1256243c47a4021800a01f403f802080f31e94002800300f601fc13d820d00d624aca7488f480d74e7c0da403580060014382803500f201ac13d894706da36ea035c07d0f4a0834035939f000a01fc09e407980fa4e7c002800300fe3914010406b800a01ec03f836d2b1100d63d5809d273e001403e807f1a6e2652010cd371345004e3318562800b0014006d2450005001600288b910f21e944259275001a004c03c806b004223340018a4729f60444991820d2aea1d1c3388189006a35244fb8221034612c41854021a4ea4e7c040807f134600844bb834514ba07ec32f90b50c7e068a04ec08100f619c446b406b91724e7c001809d148e01aa04ec07d00fe0d14a7d81fb12a63f2a03cc00314c6291c991820d135601ec03f80790426293c4a88369050d01e60018a63148e4c8caba82210ce200d2009c8b92712027400989ab000655d4722932329f6085c03c4013800622e49c4809d0f4a01ec03f95751c8a4c8ca7d820d042e01e4009895080f301e45b0864501fe099c7ea409d800639149cf87a500061c1404e80f712550276001827b041a02740108926813b01ec03f801386d25622006c00d1172000c523939f002601ae4bb89a3004301f403f83648027000c72288b924ea020403f865b0006291c45c87a514ba2534337800304f6244c1068012801b001445c8879001a) (q (ReplayFast.packedGroup 6 0x4c46d86811b3d00f662c9245271200f40d78b3e807b1c347228c5118aa270402c8d948077232453f401b860a55d4991834505c64f5200cc7210f81002601e81a1007a03c4004803d007601ac01f8707248e006400d8acb152e2bd43398c7c803701d400c803b007a01ac9238009007e1c1c03e8b4128f638d400d828880fb04a45a88b6b03b64bfc0bf8b5f291a2dca01fc03f179101ae00c800900ea01ac03e8af716da317464882cf0e1240248dc407d803201f40408c5f001a2d02040c07d00d6006403a812916a22e1c5b7407d8e0e006403a8af9152e373457d406b81e200f201dc019007a0024098834905ee006c714819501e21c9454e945d00aa54546bf8220803300f4004807500322bdc01d8bc9007e0204674403f8c0e153c32080d518ba5564b3294df102232e42ba919d0a5e4f0cb02403b95ee30140988c5d19da0b5c01d8607292e03542898da0807704c4676866d15ee301462e82d719d21f54341806b1b8e1ac200cc03d00ea00fc04e80190076301454e87d5041a034c38380a1010a373c62f403b8032027401f870700ea00ec33580a12a7601f2050c66b0e0e2bd457c849116a901f601f809d003200ec03a857d0d2600f40d08ba72b7a317a01dc03d00ea015c6728cf3179a05dc114879f00fa55646314019813a00fc01e85410ece48e40738571014200ec6798bcd003233da01dc03b014301d4050403b8012345401e85410ece48e403a803a81cf00f42a087672472018c04e803f0e0e01d406980a10cd654ec0738b8718bd034e6798b87192900ee03187070afa1a4c069803b18bd034e16b80d281431c1c02b8b4715f1027601e8649014202741aa8ae881430d4c0af409d807a02740788572813b19e432481311a5e36743ca83b723e64c6a01fc03d0a9e1c843209247007e04c446886790ae634bc6ce93a7268d00fe01e92470e0e01d433881770ac61e7c450803f013a556457a409d807a1c1c92380750ce2158c450803f02ee1e7c04e95a919c9027601e9559007f491c2a78c5b18c623ac630403d801200f403a8cef007e319433883c9192e023e1e883510141016e24e85d105de4bec31f84a3003d00fe01e800919de1c1c01f8ce70ce231f201fc03d001233bc38380750a8619c427087ad007e33ec02d8571192e573467c405b945e30840e880ce807f1c1c57f80e11841006e04e81008013002472b8009024a0d5400d8009007a143c67d401b801200f403a87fd0cda006c06f8c9703da1c24a54401b8cda006c004821b007a325c07f8647067a00fa00dc0090ffa049401e80750e12158c450801b0c8e2bfc0f686830d620b5c0d4401b8cf6086c08b4009807a01d4004805b147e2dd457f8cfb004a19bc1688c970e121384696884d03da18ec6a58289041a006c31a83cf07ae383c1f4946880b700240d0805b1a7e023a02dc29300ea049c5a08acb007e1c24696805b18bd049e04e80750cda0a4c06f87a301ff2b6c0358c83175e59948fb8047248e324a047c2f716e6015c6318e1f282e4fdc1bc8e2a801300f40558aff000e2dd403a8025192e1c2475380090eda319416780fe801300f40558025192e1c240038ce716ea39a4409808d0ae6191457f86770376308465f892f0052002463293c503162ab201ec127011e01d401e870d2672505a01ec08f201226a410f8e5d042e2d8401e808f03624022047c1b3011d049e03a92ec811f01d49768e45183206d492288c30f3e22dc8ce8127006e3174a79923f011e07442ba93df19d906d67228075148e2f2460c837b10aa567c976864d19d5049e72281b5148e2f2460c8af719be0c0470194d719d232e401583f91922146c5b88e050aea049c96d41b59c8a1c1492288b911861e7c0d98c1919be4f04aab803718b906ce03a88bc83633914003924511864e243cf81af168255645b541af8e0a03da0d4c35118c901d61b7836b15722fac03a8c21180a01f42a782e9172901d61b5807518320dbc5f58371148e4c8c0d48c1c80eb0dbc0d78e4504360dac5f58075184106be1b8836b165d06a692288b910f208348da8c191c8a2cba068c36901a100de991821b006d01761a293d905760dd41bd89632abd00de1a281fb006e3452008cbe1163e017423b86970366194400841a38e0e1c24586802515cd06665da8cb282af055c6984187804a31d43838ad7030e2d34107939b04ae31fa0c3c02518ea061c6378dd30ce21c1c0158c590d5e1f645d6418793c6061c24f8b4c830f009463a853515ae083c30d808d190213741e78c7f10c6112c2ec898482ff410c3cf800e82b3038402041298e0e03be33993f681af34cc1e886ed142d032e2ec80ee815b191405640bd84a6350a05cc66718e102d63058000815b548410d8a2d0bfe178c4ee40ab86aa04f2045c0b50172168200fca672b2e007c048817e80db02b4665808b1c8a07b4577821b0cf601b424989f906aa3a6c0558199017a107475640ad8ce202b466a806d18a61c1c06b80cb181e4e241b384e081af02b466a808b0cf22efc06b82f319761c1c4388c0e81af01b4629870718fa330a065d245026207b2056caef00da314c16b80ad274a303a056caef00da314c33588170f1252243408cd281172d940368c5315de50ac4098b6500da314c04593f31995022e0368c5316ca0db4045800719aa0b4c33780ad05ee) (ReplayFast.packedGroup 6 0x25a402c875913be449400e88c9028e05749678573005a022c5a44065809e3914032899304f6085c722811d25da3974505815c80cb2e344c992ec80bb019402e804f0e1a001c5c682d51c850196386804f00ba001c5c68e4316721c34027805d000e2e3472189e511aa36e202ece45009f017402780851ae64bb202ed39d009f491445c804f00ba02143828d15278230b202ec085009e019402e8ca5185a021467f924511861e7caab8c71114e002446c87d917b10176027808500ca33fc52f924511861e7c28d8c2d0132555c02e8c7080cb3adc032404f809e01fa02dd64b0c3a5452027c04f0cf2019c02d811c80cf013c086804f00cb02145f7849d25da019c032404f809e491445c870500820dacaec404f80fe491445c939f010a1c14027809900b2146c0158bb301522ffa04cc11d248a23043bd89a901560e9c04c81d1254216d415e88aa8157495c15d92a10531013e03f837b29ae1a34055806d009e02e2055d30d001212dc92288b7233a02ac91f40b9a48a22e4042870517de576203fd24d00fd02a61b5821d278101fe042924511721c1468a93c1185d019e042807f017101963338c2c807700ec0338e451af639149768e5d04b2396201dc06700ca169404283c901b600ac01d4067810a019c6bd836b1c8a2af2033c065010a019c55e8ab51c8a146c4a28675151d019e032808500ce015c05f851b01a21c3439b8945117222dc461939f233a1e7caab8acf015200dc09d8aa881a301940338057017e146c39b88c30f3e555c032851b128a09ec72280d3042e39745b0801d097d02fe0428adf1c8a2a4c0688ae280cf0214354806715be3914073406780ca146c336894480cb035408e80d5003a019413d8e45043e085c0338b6100ae03a454c866f017e4bb2074c01d16c20d44156406581aa0214382890916022aa43b780bb118a07a42a18065056a0b1c10689290512002454d82ef156e21c455e40d5810a0d1c06a83c929f60444074890915be32143c58aec81d30354a7d811126460f2492288b910960d1c7228217034e1f9c074810515d503a6003816c81ab0d1c04280d5159e2b340d3800715a249a402b40d5810a035458080e900ae127403f8abc81d30dbc3eb40d59c8a287c06a800701cf396497640d59c8a49149c4870501ee2a6203fc76b06ce01fc33092ec81a7087c13d40bf86d20102050c1752bba0022042ca29023a1f6450a40818fce04e425c407fa48a230c3cf93a5276e0dea03ec20d264501d6194800880e319c44c1403b9602535c5764015802a31d45358b0d007600240388351190a2f7401983f902d614c41a8876f03d202ec54383a480e3005463a807117ba53ec0888345007623ec6688009186229ac1e48ca912a605f47f48a370b3252ac43080bb118a20d4426837306ea06047758e0f08b23f9a038c03b11f6002400a8c7518620f243488ca88077005463a807119a200ec5ee835118620dac586801518ea00cc03a8d0326ee009c46d8d190792274c6548e3f2b2901d600a8c7514d61dbc2b68543046100ee00a8c7514d653ec1a2932300ea00ec3b7856d12d2321c1b9837502ad00ee00a8c7529f60444991834519a230c468180271a321db465b8c8706ea00ec3654075802a31d4991820d29f604441a28cd118620dac535807500fa340c2bd80271c9a34643b6804f03562e1203ed575264653ec2b6959b130e1364109816c80eb005463a957526460d14a7d830514d601d42b6858f00fa07e425e818509b101f6394833b06e6055a03ac01518ea4c8c1a294fb19a230c468180271a321db465b8c870d3221ea038c01518ea29ac038810917b901c6586801518ea01c41a8803280e330c418084b70a624f3c705838680670c7407481ec802b0e0c03f8d03002a2e1403a8c30802b01f403f80710706340ca6f8bdd068e392c53589ff11ee06243ec8111006632a400a8cd116521f9a03fc38300fa020403f8c3081032e1403e8b0d186204bc4978a611026370c71f93c080fb0e0c618807d19a202046818e4b1cc102060508085161a2e1440982cf1dba15d404084b1195238fc4774081810a204c9cf879f06de02fc0ba94050dbe38fc2b3407d986201f45c280d31a060214158808081a70e0c03a407d870630c40508d031c96555c409825f11de01f465440ab8aea4f42050ce370102021204ec579111e13bc371945a810b4e9458682d7125e346471b8b848103346468b8811233a204c93a845d281e1c5c219888919a101fe535812f00fe1c649b6861d17b901fe004812f005632a4255817d00fe15d442f407f801204bc63a802b195201fc48281d1161a370c9ef83c11a3101fe0be8b0d0c520d9c088811313fe2f7438c830129e21a445e78807273e16043d88813102a0c9407a838880fb05c43ec8bdc80eb31d4586942b10224674409939f0f3e31d41b685a50cea00842b18ca90db21b7c3b094050aea21f4038406ba20e44142a58fe2807f01b45768b8715b100666d7803d0032315c01f801918ae00f40358e3500d901ae56482290c0e0c7403f803c807f04c45d240198032314401f8c4f159200f43b38707248e150403692390d062e94a4087b32c8500fe248801918a219ac38384e90f1250bc62a4019807a03c401e80ab18ae3154340866300721c246998789007e01b431c80ed00322a543598c4e807f)))) (q (q (ReplayFast.packedGroup 6 0xe4c0044117870a002208ac35b0011044e1938008821b10fc00441098abe0022082c56f0011040e2b6800881b712dc00440d38e8e0022026ce3101350096149802480970f3c6a84035808e31f4025401f801e007c1a892fb094212640b393d8803f27ac177876d006a0b0c00f83a90c46208a00fc67905de079400f403593d6399c9ec83a70cf20bbc4f580350cfa0c3c00a804d0912299c129816502c2283a026c2ef0cf229c201ac2ef0cf21264a7b83a707662902007c035001e395c06d400f801e00d406d802b020600543388707023a013408a80d3021a599408240d381b638dc004891101a5013600a800f023a013416b86710e0e0dbc8dc41058fb2044a06dc0db006a003c08e8025009a04a400a4035806a05c401a86610212041405681b2820b060401ac10501b6045c384800f023a00d4004817f1c6e31f4086417f809a003c08e81170e12045407080d2820b045c38480d3001e04741b68563102624bc0264035822e152401a817f020a12ac38488af01a504160d9818102e2198408480ac806b00d4082818b000e05da082c00f023a00d406d836d022e1c242b18813009a24bc069403581a609ac08b803502fa003c08e83670e12041442888ef09de160c2c08813269e34dc1af81f723722dfca79402d805a0662019c02d006500560168014834700b40d14187805a061a0e1c02d0fc500d60168034804b00b401241bd805a17ca0c7c02d031d02be01680ae825b00b4096409b805a026a0ddc02d03d906e6016870e836f00b466241b5805a36b20d9c02d04bd06c60168ee4835f00b46e941a9805a31aa0d3c02d1819066e0168898832f00b45da4195805a59520c5c02d1c7d06160169286830300b4a9a417f805a4c2a0bbc02d280d05c6016941482d700b44aa415f805a29620aec02d1449055e0168a04829700b46474147805a337209dc02d178904e60168c14825f00b4664412b805a2fda093c02d18dd04960168c80823b00b463f4117805a32ca08ac02d1a41044e0168be2821b00b46864109805a2a12082c02d1501040e0168cda820300b45d640ff805a2eda07cc02d160d03de016891e81eb00b45ae40ed805a2e42074c02d16f9039e0168b4c81b700b45c740d5805a256a069c02d187503460168b3a817f00b461e40b9805a2e82055c02d180d02a60168b26813b00b45f24099805a2b1204bc02d16d1023e0168af2811700b45514085805a2b5a033c02d156100de0168ae6804f00b465a400f805a019c04280091876022c0078cb30e12009c4388be2801f00b4033800f1a1a022c61d808500122a14015812b19b6066c00a4027805a019c0078d0d011630ec042800902fa0dac5428709215624442ba8cdb0a524c8caba94fb0426040c2ab400f805a00dc6908c3b00ce16940138cdb005632cc384800e806f00b4033867905de00dc68685d10c2218fc733801e806f00b461d8085001205f41b58067061e005438388d917c600dc04e408b805a54d4016830f04bd02160168c3b06d60f24659870900ce0214187801504be0f4427486ed0c6627ac0f64085805a30ec1b583c919661c243a380670116003c3b7856d1e52023c00a400f805a022c6908067001e02143fe9286811700b46908b1700ce303401b87fd17c6497c0f64085805a3484033800f2b62086c9918be280cf00b45c78c3b06d20f24659870900ce38fc042808b17c6125c38c8d0d0d5e003cad8933319b6348433e85750a62393a045c02d010a019c71f83c919660d445c78c3b06d22a14991957529f6006c3948c850442051c0a0814312ea336c0f78373014635fc686876f125102160168067002a2c5c5c7800d03d9019e01683c919661c2400e8351162e2e3c61d8369150a019c0f680331a5a2f8c690815d2645019e0168351171e18ec6a58097011a3c9a026c02d162d003e016836b002a003c3be87071a1a009c66d804d196600ac2928b8f10c602344738009079e05f4a008c08809b00b41b580150afa21740c888db1a1a009c66d8a79001212dc026853100cd0136016836b1a1a009c66d80150322236c2be885d14f2002425b804d0e0e07b49958b550b56242a026c02d0e0e3434289806703da01349954067805a0fe49e792330aea48b45f140658962002202ec1431955016610b868f006300c40ae898c809f4c8ca7d876d12f500ee1a2800a805b01941e4804f1c8a00b40338db8805b013c016803b00ce1c3413d807f00b21ccc45c884b00ca25143308273171a50cc478876d079e01747a58bc080ff052c0fc873880cf49340cb836b1672013c92288b9007600b4382937b27fe0f3c07c844f042e052c6ed8b2c80bb4ffc31b8677248a22dc3fd870d06f60c0433e8323044618ba01dc02d00ba0194027803b04f608349688067061e19141339245117e1d2c03f8085011619a43898e0905c9022e386808b0cea2e74389822904de4eaa045c3690a4d02160428b231c062cda042d245117e1d2c042866714b502167048b1a80ff29d459a871280cf1c1492288b900ce158c722807f00820da45bc924d16f501fe92288bf0f121d2c03f8949147602147018c38810b382451d407f92f223ac61a8cad147604545c440679c8a2e32016c04f1c8a00b492288b90e0a019c5c6856280cf36e49268b38805b019402e804f0cee1db413d834529f61914005802f1ca6) (q (ReplayFast.packedGroup 6 0x2a40da8b4a805f18fc6f1401b800a00840038011003e006c00b8031005e085c10f843a805f00140108007004e004400f81991b8600bc04580f9011e2f6c1b48098805f0014010800700221db400d88e90002370c00a8027295e007c01780f5012e02a407484f1095215ec18f8084805f00443b6801b11d2000400a8027005e06ec096803325ae34ec09d402f804e004431f8dc3003e06641338195001e42d412b804117b604e200dc02700221db400f94fb022200bc018801b038625744db8805002a55dc02780f306e2010c34c803c8037009c00894fb022200bc00f804b008e03a407c812f007612a400a9577009e006c265404b804e004400f8199009603d40a5803b1b862f6c1b480aa8037213c1ba86ed25ae06ec00d8699034a0172025c01129f604441068027003e066453980970076005409c836907a2131201dc011003e009ca7d811100b200be0ab815f14e60572013c011003a14c40138645014a00bcae34027802214c400f810f002e009c69188bb14da0fc401181370282026a013c011003e043c0ca80150332083401d80270376175c58e403b80221db400f810f11d226341068017032a370c18b8111023e4acc01d84991432012c04d81a502aa1afc00783b9019a06ac045404b8a62077c09b80b3150d00ee008801f062e044408780170a6200ec0618a19150e07140e683f90376012c06d93710225012e6e180150022007c0cc80ea8077004400f831724220444087898d002e06546e180150a62066404d82d902aa012c1fc83f5007606ec50c83b929ee069494c875701d6045a025c0150332014c214804b037500ee1fa8d9b02ca034a003c011000a007c003803b021e125a01dc0050022007c24b8011000a007c0039323131a55d4959800f004201f401d801507c6013404b813904ae0f44857404d801e00140038015002202ec2548b9e8077004424e8007003e055c01d80ff264655d401892b30cb2066c85983e3288642bc22690b08077004400f831d092d009e31f8132800b00141b580be80430d4400840138ffa05fa002c00f004e001400a819901ad001602b80270e120664002802101da004c65840218332009c38485670f1a00443fe821b03764c8c0b34005858e003c0cc80270e1213a43ad85670f3a004401080ed000a02fcb19803b0139004e009800e800b03b4002800e8043003c0cc867b0ffa086c0dd8185017a0a6a002c1bb000a004e12b80be802306640088013004e0494384836f004202fc477856709d2204c3ce86ed001e573400a867b02e100860cc80110026009c092836f0e12015c0d891b88027003c0098011032e00e41b78199015600dc16b810b01c1004e00781990e121a04010804d035e004c4509489013101360958021801e066438481af0026008469988db0f3a1d6c026868108ba503c12e87630dca1c5c219857506be028400c404d801e06bc00988db0d020664070845d281e09743b186e50e2e10cc2ba940502ea044c06d808e806b1a0400740118022013400a8dc3006a02ac09581af07a206642b2877709d21cc42b188db1026159c055867900b602e449a952500d2010409a80e280b719e4aac91b92aca4d1402082c70cfa1dac03486d32a4a123c25a4035802201346e1806f011a06bc0cc8911012a055c01a805b029502562b28777009a0054255893509990236008804d00de06bc6e18199002a023443880fe811b13a437684ef269e05f41af86e92c9902160828df080df00440268dc3033201a40378034809b19e4026406f801e00440cc850f002a17641e881af0ffd01a6069876b0206471201ec06f037500460cc8069035200f400a8dc3010a004407383d1041e038a008c199035200f46e184e90dda15943bb8563102601a400a8085011a0f4431981bb00e231f40748011012e1324289863f093a255a008c01507a218cc0dd816b01aa1aa406894f3274a075c16582430c3a5934ae680a90dc21ba4008408d8ace1e042b18813125e0234487408581ea03bc01c403d835201a40cc8007007a03d401c81bd008e0b3c05681db1ab202546ba8d5d0736353a01ec0690332033c00381a90e12159c3ce80850c8a040409380a3068e00bc01e40cf800e06a43848563102602b4068955701d102b62b18813125e49840ed8040810b04ac0739633001d01a601b870903320214045836d00421e7c07b86a9036e026406795ab2aae063c0eb81d30592001c00a83d1088a4e64232884700d1013602680ac82e3086c8c5964b013905162bf806c82670fe41e641058bb2003a075c0eb09d21bb43ae803700de03d2075c5d702e20dc407a40e381c6003a04dc76d074900ae0128123095e14940158e490fb2051404d863f020900ae078802b01d60f240d440eb81e200540dd85d70056062c3ff84af079e55a204dc12301d614940788b15079e09940158177079206a4099809b020904ce00a8d510375041629288b50ea22c541ee87d9095e0fe42cd8e4881d7149445a81050ea203c42578b1507ba099472387d90806192c9a192490e4e2a7c0998165018a37ec07541998cce003a0c0c0470922009a0bfc3d90c96061434e87ae82e312ac66c4167813a47d405f408d811a034205dc11129f6150c46280bb06a235340e48e7680cb019408284d682cb15242cf41618a924d1a094c549252904762a4924a8013) (ReplayFast.packedGroup 6 0x137c00f823f0002017cab986a518f2030c63683f5090a43ec87e90f921fe431499a85070b4e0374153814d01b60bb408e8fe080070014303801f004e00bc03193e700061a94636848b0912078a001c005005e018c013801f0c0e08fc0008009005255e4005817b090e1684a65910321f2206c0d6902d055e11c487a800322021044760400b800a181c013802f005255e4031801f0016355434f8fe121f243fc2a58113022e1bcc5c1400b804e00bc0148607005a002c87e8f8709ca43fa005c005003e08fc00082af2af2018c0048c6d06fe027c40d81ad038a06fc1e2811300d6002c8949117206a104423880031bad002e0058152805b3e4489584e5224d00a60028063003e181c11f800100123d1c34f817b0051009e0028607005a151c002801f0012018c9f386a5004e31e4636848b006900b6002801f0c0e0024018802f00c64f9c019869f004e00b487f90fd0b4e440420490fa8063001401885470067001400f8607047e0004004806327ce05ec0138f47090e4404a65840916b500c60028607001200b4abc802f27ce009c0188033224644a42d68409223900ce2d485ab224a102488d4031800a018c00f80312206203c81c4031800a4f9c031801f0c0e08fc0008031082210240248033006b43fcb3690fc80670014031801f06ee0dfc17d81ad037e4c7c7b380a71d5100c600f9101101e40da017c547000900b6002801f0c0e08fc000800902a23bec32480271e8e151c002800100c601442d4837f037e40bc3059038803f001400f81a106f100a600080511df613947a040258012064c5398c12803f001400a80090f5240b400f80c1016204f42a3940d21fa00a4012817305b2047c0488e128053007c0608009003643fc2d4802709ca138c7c390f71aaa5614abc8112804f01b45dd8cc724be2baa012c0050a8e43f407880090e464bcc06d8411084610742868b5b21ea050c02384c71ea5007e01380c1003a0314004816521fe008400a801f0f5204a481680251fc1009e0108076804b0014004800b0a6643f42d4812080435034002400b801608a40a2401f800a007c90d80c1018a00240b2837921fe001429990fd1c8224dc3b2874d25e6002490d80b1016e1ea481685a901ca2f545d48d8105ae47dc59090c517a606240c692d505660fec9fe401f81820314004816502a643fc00ec379002b06840024011980a0012007cd3f000900260028ae90012108c20e801d21ea43ec41c84591e3d0026002801d002a2ba4323813d0022003c736872125a2007c00480210002031c6b781608043001409e8ae90c8e007400f80091cda1c8407881791ace2adc0124009800a39b439081792af21bcc2a280f10022003c3b38103029e00844c6901f0612015444380090b7e52fa010c00502f21d9c081814f03ce07840448011001e39b439092d10dde00540c68759021a1a7414a82910589007e0028ae90c8e39b439086ef0de61514078801102f21d9c00f8027029e23b40148021022a01d46aa85bf04c205ba014c19f000900866b38020804f001400f813d15d2191c7368179156e001408180f11ace1c84012c19f00434d8401f401f800a007400a813d0022003c736872125a21bd4377854502f21d9c00090f9018e2d9c14a93030eb20c5c44385b9299e040a00ec01500220de200bc001219e005c8638ec2802f005c1238ecd03723b1200bd0c90372434200ac1830009004e0dc90fe8023466c002400f820e0012005c57f0af22baa003c0f1000b001401281b3001e002c00a8707000e001401581af0ace1e7c00893610fbe04e40e88425000e00140c3802b2aae04bc29e812326c20192008c00b000e06bc0d3800f002a1c1c002802b26c2051c09c80e1011d003e00281230a7a0192005c007000a061c0954007879200160088007000a1aa400783450026002c0dd8683002e1c240d18e551ca203d4b04883d05a2389a00bc005001e00441a28013001606ec3418715000e06540cc8e2c80270044003800f264608340ca80150332370c27087ad00e2004a007c007000a003c6e180170152019c0578dde802f00140038195001e00540c88020801f003c0dd8011000e001435480170f6a18ec00f8351003a05b418a821702d20e6407e83f30ea624fc32989f102c5003e0028683001d007e03f863b0051003e0078005000e1c5400f925f015203fc1b487091a71007e00780070332022c01b83690089006e0609228801f001400380d1001e026434080ab0e1236fa009c037000e03d430d8004800f003c002801100264c8c10d8015041a46d443c800729f6044400d8d90800f001400880132646086c00a80070d520664055800f005a0dac0654013803e0014009821b002a083438c932f001d007e009821b004e0052009c0130ffa005400f80278172003c07f83d106d62f1a00fc005006a004c00f8027002202ec38c87fd002a06641e884b3294d009e0038199004e56c40554027800a1aa4016401f8e320014354801f030200b400281991b31007e0028013003e008601a88db2689007e00887fd002a0f440cc88330965006e37086e319b1004e00880050d5205fa003c0050d5200440098dc2800b00140108007004e006c18d8111003e00dc07c8a73011d007e008801f2646005c18a8b9b002a0bfc01394af006200bc5364031833206ec01980ff0276))) (q (q (ReplayFast.packedGroup 5 0x84036800f114a151c87e8515002a32b2000c00500060c14392833f0002046ca4b4001800a000c182872506760cfc0e48001003a002c0038011026201b43f593ad28ba04440a18025010d003e0078002803f0014303800302621a7400e800b00220c14392801f0a8e34fc91c8a9d0ea61d34a2e8055135a008c109819d091a0f1c014833f067600040a1842900e6091c301802680530014303800302621a74a7c8278804f181c86290d52192229405a4023800a000c303800b003e2a74a2e80551a7e04c434e8011060a1c9417b82e3067e00040a18683010d007e0028003003a001c0048d3f000a04c40088a9d041a5174088801f10ee1a8200fcccf194e31cc97f401d800a000c97986412a2a2a7200cd1f72a12319a00ac011007247dc65180791801002e002940d000a002c0018a9d04260834003872b1ace48ec02a801d0262024c008800907421d4c0ce8081067219ac63e8018801700140018d3f000a0084001801102620bdc00e8093000e0c143928009153a517408892110e86151ca8a81f900160cfc0a09033204200541698210803b001400181310126002400e8b01153a0834a84940d1605007600280090006004456681310126056c17b8a9900c2389c6c0401995a2542456740158072006428a8acc8017002c53981db0031002e0ed8038800700740028003003e00247208021047e002c01180150a8e594401384cf25760c62013cb0300ae2b441b78b09027e1fd2011c13d0009002e002813d000a0084001802300da002c00f8029002a03c42a390fd004e1454862803905ae32b2014c0050042000c011800b003e08fc000805f00122f4c1128227034200246838c6905ae4314992957316ce35bc17d8d6105ee0a2c87d91030b420324816826b215a11ac98c963b21fd008e002800b003e008411f80011c82000c004921b01be5234011807b18d2341c335815880470014a46852f25e6486c01380c7084610445ad814902aa008c9124027a64a35845ad400b800a0084720800300122aac581800b2436037c297948d15a22c2487e80570cd6292c1b38abe80170014004802100062c0c03680f10a8e35145704003800a007c303823f0002002400184df243624dc979948d0eaa002c91380271a6a440c7a382af07ea100c204850302ca10f487a90fb1f0e03242358dab1fc20424b3740278c0e030c0d681c7039607045b386a51fc23e1c81690c522063d1c07d80d9054e1024041846b21f5002e002800324360de400286070006002c29792f301be00ac00f823f0002002487e8f4721fe100c20490f521f6169c02383d100f5002e00289370e9a5234297921b0e46) (ReplayFast.packedGroup 2 0x4a005c00500061c9400a83050002084c1d0874d003a517408c8753026200440ce848d00aa0f1c2a380070016002419f833b0392050c21495110c06005a000c005002a000c007945d00aa001c10680090016004409882e300020064680800d16f500564368002800f001400f801d000e002c00181310002)) (q (ReplayFast.packedGroup 1 0xd54002940d000a0054003801d0006004409883050e4a00241d087530e9a151ca2e805502320004109819d078e123400588a51b7a43f487b90f50036) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41917 : (runProg 6 (evenMask 217) (s41917,get4 s41917 0) p41917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h31 h38 h52 h63 h64 h76 h84 h90 h93 h94 h100 h102 h117 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u38 (R u14 Z2368 14) 38) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41917 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,Z7391,(R u1 Z3 1)⟩,⟨(R u65 Z849 65),Z4582,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1846 100),(R Z5546 u93 93),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2610 u122 122),(R Z6416 u31 31),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3783,(R Z7586 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1098,(R Z4713 u117 117),Z1098,Z1098⟩,⟨(R u71 Z2016 71),Z5650,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z2827 63),Z6656,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4162 u84 84),(R (R (R Z7739 u28 28) u31 31) u52 52),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R Z5172 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2232,Z5840,Z2232,Z2232⟩,⟨(R u121 Z2963 121),Z6940,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z615,(R Z4356 u117 117),(R Z7848 u52 52),Z615⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5299 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u63 Z2415 63),Z6144,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3325,Z7245,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3637,(R Z7434 u28 28),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),Z4614,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1862 100),(R Z5564 u93 93),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2651,Z6484,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z311 7),Z3827,(R Z7630 u52 52),(R u7 Z311 7)⟩,⟨(R Z1128 u94 94),(R Z5070 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2075 100),Z5772,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2874 u117 117),(R Z6769 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4182 u84 84),(R Z7762 u28 28),(R u76 Z481 76)⟩,⟨Z1361,Z5215,Z1361,Z1361⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5869 u117 117),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u121 Z3046 121),(R Z6996 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4396 u93 93),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R Z1653 u94 94),(R Z5429 u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2452 u127 127),Z6220,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3385,Z7268,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R (R Z7459 u31 31) u52 52),(R u1 Z40 1)⟩,⟨Z969,Z4650,Z969,Z969⟩,⟨(R (R Z1918 u102 102) u117 117),Z5609,(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,⟨(R u100 Z2700 100),(R (R Z6533 u28 28) u31 31),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z330 71),Z3863,Z7678,(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2131,Z5796,Z2131,Z2131⟩,⟨Z2916,(R (R Z6839 u28 28) u31 31),Z2916,Z2916⟩⟩,⟨⟨(R u76 Z573 76),Z4226,(R (R Z7789 u31 31) u52 52),(R u76 Z573 76)⟩,⟨Z1392,Z5239,Z1392,Z1392⟩,⟨(R u100 Z2285 100),Z6017,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R Z3120 u122 122),Z7048,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z740 71),Z4438,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),(R Z5477 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2493,Z6281,Z2493,Z2493⟩,⟨Z3456,(R Z7298 u31 31),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3737,(R Z7512 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,Z4682,Z1049,Z1049⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z5628 u117 117),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨Z2772,(R Z6584 u31 31),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z362 71),Z3885,Z7713,(R u71 Z362 71)⟩,⟨Z1206,(R Z5152 u84 84),Z1206,Z1206⟩,⟨Z2193,Z5818,Z2193,Z2193⟩,⟨(R u57 Z2939 57),Z6911,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4319,Z7824,(R u76 Z589 76)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5278,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2339,(R Z6065 u31 31),Z2339,Z2339⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7186 u52 52),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z791 76),Z4463,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1758,(R Z5503 u117 117),Z1758,Z1758⟩,⟨(R u121 Z2535 121),(R Z6344 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3521,(R (R Z7353 u28 28) u31 31),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3594,Z7398,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z4592,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1850 100),(R Z5551 u93 93),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2630,Z6436,Z2630,Z2630⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3789,(R Z7591 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1102,Z4723,Z1102,Z1102⟩,⟨(R u71 Z2022 71),Z5756,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 Z2833 63),Z6672,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4168 u84 84),(R (R Z7746 u28 28) u52 52),(R u65 Z428 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5178 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2237,Z5845,Z2237,Z2237⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6957 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z647 u78 78),Z4363,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5304,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2423,Z6172,Z2423,Z2423⟩,⟨Z3335,(R Z7250 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R Z7442 u52 52),(R u65 Z28 65)⟩,⟨Z926,Z4624,Z926,Z926⟩,⟨(R u100 Z1866 100),(R Z5569 u93 93),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2659,(R Z6496 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z317 7),Z3833,Z7635,(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5096 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),Z5777,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2878,(R Z6783 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z506,Z4196,(R (R Z7766 u28 28) u52 52),Z506⟩,⟨Z1373,(R Z5222 u93 93),Z1373,Z1373⟩,⟨(R u100 Z2273 100),Z5964,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z3059 121),(R Z7003 u31 31),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R (R Z4408 u93 93) u117 117),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R Z1658 u94 94),Z5436,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2461,Z6236,Z2461,Z2461⟩,⟨Z3413,Z7278,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,Z7474,(R u65 Z63 65)⟩,⟨Z982,Z4656,Z982,Z982⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5613 u117 117),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u100 Z2709 100),(R Z6552 u28 28),(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z334,Z3873,(R Z7690 u28 28),Z334⟩,⟨Z1184,(R Z5118 u84 84),Z1184,Z1184⟩,⟨(R Z2157 u46 46),Z5800,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2923,(R Z6843 u28 28),Z2923,Z2923⟩⟩,⟨⟨(R u76 Z577 76),Z4235,(R (R Z7796 u31 31) u52 52),(R u76 Z577 76)⟩,⟨(R u90 Z1424 90),(R Z5243 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2295,Z6032,Z2295,Z2295⟩,⟨(R u62 Z3192 62),Z7069,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z748 71),Z4443,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),Z5482,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2501,Z6296,Z2501,Z2501⟩,⟨Z3472,(R Z7322 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3750,(R Z7523 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4687,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1986 7),Z5633,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2781 62),(R (R Z6596 u31 31) u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4121 u84 84),Z7717,(R u71 Z366 71)⟩,⟨Z1212,(R Z5157 u84 84),Z1212,Z1212⟩,⟨Z2200,Z5823,Z2200,Z2200⟩,⟨(R u57 Z2946 57),Z6920,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z593 76),Z4336,Z7829,(R u76 Z593 76)⟩,⟨(R u62 Z1509 62),Z5283,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2346,Z6084,Z2346,Z2346⟩,⟨(R u126 Z3303 126),(R Z7193 u31 31),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z803 76),Z4562,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1788 u36 36),(R Z5512 u93 93),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2548 121),Z6360,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3527,(R Z7359 u28 28),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,Z7412,(R u1 Z15 1)⟩,⟨(R Z885 u26 26),Z4598,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u100 Z1854 100),(R (R Z5555 u93 93) u117 117),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2637 u52 52),Z6445,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3805,(R (R Z7595 u28 28) u52 52),(R (R Z295 u78 78) u102 102)⟩,⟨Z1109,(R Z5060 u84 84),Z1109,Z1109⟩,⟨(R u38 Z2044 38),Z5762,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z2839 63),Z6685,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z440,(R (R Z4173 u84 84) u117 117),(R Z7751 u28 28),Z440⟩,⟨(R u90 Z1322 90),(R Z5184 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2241,Z5854,Z2241,Z2241⟩,⟨(R u57 Z3021 57),Z6974,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4372 u93 93),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1637,Z5310,Z1637,Z1637⟩,⟨Z2432,Z6188,Z2432,Z2432⟩,⟨Z3351,(R Z7256 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R Z7448 u28 28),(R u65 Z32 65)⟩,⟨Z942,Z4632,Z942,Z942⟩,⟨(R u100 Z1870 100),(R Z5575 u93 93),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2663,Z6508,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z321 71),Z3840,(R Z7646 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z5100 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),(R Z5783 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6807,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z519,Z4203,(R Z7778 u31 31),Z519⟩,⟨Z1379,(R Z5228 u93 93),Z1379,Z1379⟩,⟨(R u100 (R u76 Z2277 76) 100),Z5984,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7021,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4415 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z5466,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6252,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3425,Z7287,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R Z7481 u52 52),(R u65 Z67 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z4662,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u38 Z1928 38),Z5619,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2732,(R (R Z6561 u28 28) u52 52),Z2732,Z2732⟩⟩,⟨⟨(R u7 Z338 7),Z3877,(R Z7694 u28 28),(R u7 Z338 7)⟩,⟨Z1195,(R Z5122 u84 84),Z1195,Z1195⟩,⟨Z2171,Z5805,Z2171,Z2171⟩,⟨Z2927,(R Z6847 u28 28),Z2927,Z2927⟩⟩,⟨⟨(R u76 Z581 76),Z4243,Z7808,(R u76 Z581 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5269,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6044,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u126 Z3198 126),Z7121,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z758,Z4451,Z758,Z758⟩,⟨(R u38 Z1729 38),Z5488,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2505,Z6308,Z2505,Z2505⟩,⟨Z3501,Z7339,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3760,(R Z7559 u52 52),(R Z164 u36 36)⟩,⟨Z1079,Z4698,Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z5639 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6633,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4132 u84 84),Z7729,(R u71 Z370 71)⟩,⟨Z1224,(R Z5162 u84 84),Z1224,Z1224⟩,⟨Z2212,(R Z5828 u117 117),Z2212,Z2212⟩,⟨(R u121 Z2955 121),Z6926,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z597 76),Z4343,(R Z7835 u52 52),(R u76 Z597 76)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R Z5288 u117 117),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R u126 Z2386 126),Z6100,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3317,(R Z7200 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),Z4570,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1793 100),(R Z5516 u93 93),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2582 u52 52),Z6380,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3534,Z7372,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,Z7418,(R u65 Z19 65)⟩,⟨(R u90 Z907 90),(R Z4606 u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u100 Z1858 100),(R Z5560 u93 93),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2645,(R Z6460 u31 31),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z302 7),Z3823,(R (R Z7603 u31 31) u52 52),(R u7 Z302 7)⟩,⟨(R Z1123 u94 94),(R Z5066 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2062 100),Z5768,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2857,Z6708,Z2857,Z2857⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4178 u84 84),(R (R Z7757 u28 28) u52 52),(R u90 (R u76 Z469 76) 90)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5190 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2248,Z5860,Z2248,Z2248⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6982 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4387 u93 93),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1642,(R Z5425 u93 93),Z1642,Z1642⟩,⟨(R Z2448 u127 127),Z6204,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3357,(R (R Z7263 u31 31) u52 52),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R Z7452 u28 28),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),Z4639,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1879 38),(R (R Z5581 u93 93) u117 117),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2694,Z6521,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z326 71),Z3859,Z7660,(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R (R Z5107 u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z5790,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2910,Z6817,Z2910,Z2910⟩⟩,⟨⟨(R u76 Z529 76),Z4219,(R Z7782 u31 31),(R u76 Z529 76)⟩,⟨Z1388,(R Z5232 u93 93),Z1388,Z1388⟩,⟨(R u76 Z2281 76),Z6004,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3105,Z7030,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z723 7),Z4431,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1678 1),Z5473,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2484,Z6268,Z2484,Z2484⟩,⟨Z3443,(R Z7292 u52 52),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,Z7490,(R u65 Z71 65)⟩,⟨Z1038,Z4668,Z1038,Z1038⟩,⟨(R u38 Z1937 38),Z5623,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2741 u61 61),(R Z6572 u31 31),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z3881,(R Z7698 u31 31),(R u7 Z342 7)⟩,⟨Z1201,(R Z5148 u84 84),Z1201,Z1201⟩,⟨(R Z2186 u122 122),(R Z5811 u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2933 57),(R Z6883 u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u76 Z585 76),Z4247,Z7819,(R u76 Z585 76)⟩,⟨Z1455,(R Z5273 u117 117),Z1455,Z1455⟩,⟨Z2325,Z6057,Z2325,Z2325⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7165 u52 52),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u14 Z773 14),Z4458,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1746,(R Z5495 u117 117),Z1746,Z1746⟩,⟨(R u57 Z2512 57),Z6328,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3510,Z7346,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z194,Z3776,(R Z7576 u52 52),Z194⟩,⟨Z1086,Z4703,Z1086,Z1086⟩,⟨(R u71 Z2007 71),Z5644,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2813 126),(R Z6645 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4139 u84 84),(R (R Z7735 u28 28) u31 31),(R u1 Z392 1)⟩,⟨(R Z1231 u84 84),(R Z5167 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2224,(R Z5833 u117 117),Z2224,Z2224⟩,⟨(R u121 Z2959 121),Z6933,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u14 Z605 14),Z4348,(R Z7844 u52 52),(R u14 Z605 14)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5294 u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u63 Z2404 63),Z6120,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3321,(R Z7217 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z840 65),(R Z4576 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1799 100),(R Z5542 u93 93),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2602,Z6404,Z2602,Z2602⟩,⟨Z3551,(R Z7381 u52 52),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z7392,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z4583,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1847 100),(R (R Z5547 u93 93) u117 117),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2611 u122 122),Z6424,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3784,(R (R Z7588 u28 28) u31 31),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1099,(R Z4715 u117 117),Z1099,Z1099⟩,⟨(R u71 Z2018 71),Z5753,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2830 63),Z6661,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4163 u84 84),(R (R Z7740 u28 28) u31 31),(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),(R Z5173 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2233,Z5841,Z2233,Z2233⟩,⟨(R (R u121 Z2964 121) u122 122),Z6941,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z625,Z4358,Z7850,Z625⟩,⟨Z1606,Z5300,Z1606,Z1606⟩,⟨(R u63 Z2417 63),Z6148,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3326,(R Z7246 u52 52),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,Z7436,(R u65 Z25 65)⟩,⟨Z917,Z4615,Z917,Z917⟩,⟨(R u100 Z1863 100),(R Z5566 u93 93),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2655,(R Z6488 u52 52),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z314 7),Z3828,(R Z7632 u52 52),(R u7 Z314 7)⟩,⟨Z1129,(R Z5071 u84 84),Z1129,Z1129⟩,⟨Z2076,Z5774,Z2076,Z2076⟩,⟨(R (R Z2875 u117 117) u127 127),Z6779,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4183 u84 84),(R Z7763 u28 28),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5218 u117 117),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2269,Z5886,Z2269,Z2269⟩,⟨(R u121 Z3047 121),(R Z6997 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R u14 Z674 14) u46 46),(R Z4399 u93 93),(R (R u14 Z674 14) u46 46),(R (R u14 Z674 14) u46 46)⟩,⟨(R Z1654 u94 94),Z5433,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2453 u127 127),Z6224,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3386,Z7271,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,Z7462,(R u1 Z41 1)⟩,⟨Z971,Z4651,Z971,Z971⟩,⟨(R Z1919 u102 102),Z5610,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2703,(R (R Z6536 u28 28) u31 31),Z2703,Z2703⟩⟩,⟨⟨(R u71 Z331 71),Z3864,(R Z7680 u52 52),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R (R Z5112 u84 84) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z5797,Z2136,Z2136⟩,⟨Z2917,(R Z6840 u28 28),Z2917,Z2917⟩⟩,⟨⟨(R u76 Z574 76),Z4227,(R Z7791 u31 31),(R u76 Z574 76)⟩,⟨Z1393,Z5240,Z1393,Z1393⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6020,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R Z3121 u122 122),Z7052,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z742 71),Z4439,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),Z5478,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2495,Z6284,Z2495,Z2495⟩,⟨Z3458,Z7300,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3738,(R Z7513 u31 31),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1072 u117 117),Z4683,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1977,Z5629,Z1977,Z1977⟩,⟨(R u62 Z2774 62),(R Z6588 u31 31),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z363 71),Z3886,Z7714,(R u71 Z363 71)⟩,⟨Z1207,(R (R Z5153 u84 84) u117 117),Z1207,Z1207⟩,⟨Z2194,(R Z5819 u117 117),Z2194,Z2194⟩,⟨(R u57 Z2940 57),Z6912,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z590 76),Z4330,(R Z7825 u52 52),(R u76 Z590 76)⟩,⟨(R Z1472 u61 61),Z5279,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2342,(R Z6068 u31 31),Z2342,Z2342⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7187,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z794,Z4464,Z794,Z794⟩,⟨(R Z1763 u102 102),(R Z5504 u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2541 121),Z6348,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3522,(R Z7354 u28 28),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3595,Z7400,(R u1 Z10 1)⟩,⟨Z859,Z4594,Z859,Z859⟩,⟨(R u100 Z1851 100),(R Z5552 u93 93),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2632,Z6440,Z2632,Z2632⟩⟩,⟨⟨Z247,Z3792,(R Z7592 u28 28),Z247⟩,⟨Z1103,Z4724,Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R Z5757 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2834 63),Z6677,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4170 u84 84),(R Z7747 u28 28),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R Z5180 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2238,(R Z5847 u117 117),Z2238,Z2238⟩,⟨Z3018,(R Z6961 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4364,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5305,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2428,Z6176,Z2428,Z2428⟩,⟨Z3337,(R Z7252 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,Z7443,(R u65 Z29 65)⟩,⟨Z938,Z4627,Z938,Z938⟩,⟨(R u100 Z1867 100),(R Z5570 u93 93),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2660,(R Z6497 u31 31),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z318 71),Z3835,(R Z7641 u52 52),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z5097 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R Z5779 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2882,(R Z6791 u52 52),Z2882,Z2882⟩⟩,⟨⟨(R Z514 u12 12),(R Z4199 u93 93),(R Z7767 u28 28),(R Z514 u12 12)⟩,⟨Z1375,(R Z5225 u93 93),Z1375,Z1375⟩,⟨Z2274,Z5968,Z2274,Z2274⟩,⟨(R u121 Z3060 121),(R Z7004 u31 31),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R Z4411 u93 93),(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨Z1659,(R Z5439 u117 117),Z1659,Z1659⟩,⟨Z2463,Z6240,Z2463,Z2463⟩,⟨Z3417,Z7279,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,Z7478,(R u65 Z64 65)⟩,⟨(R Z991 u28 28),(R Z4658 u117 117),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R Z1923 u117 117),Z5614,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2714 u84 84),(R Z6556 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 Z335 7),Z3874,(R Z7691 u28 28),(R u7 Z335 7)⟩,⟨Z1187,(R Z5119 u84 84),Z1187,Z1187⟩,⟨(R Z2159 u46 46),Z5802,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2924,(R Z6844 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R u76 Z578 76),Z4236,Z7798,(R u76 Z578 76)⟩,⟨(R u76 Z1426 76),Z5244,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2310,Z6036,Z2310,Z2310⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R Z7073 u31 31),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),Z4446,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),(R Z5484 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2502,Z6300,Z2502,Z2502⟩,⟨Z3488,(R Z7333 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3754,(R Z7526 u28 28),Z141⟩,⟨Z1076,Z4688,Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R Z5634 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2783 62),(R Z6600 u31 31),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4123 u84 84),Z7723,(R u71 Z367 71)⟩,⟨Z1217,(R Z5158 u84 84),Z1217,Z1217⟩,⟨Z2206,(R Z5824 u117 117),Z2206,Z2206⟩,⟨(R u57 Z2947 57),(R Z6922 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z594 76),Z4338,Z7831,(R u76 Z594 76)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5285,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2347,Z6089,Z2347,Z2347⟩,⟨(R u126 Z3304 126),Z7197,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z804,Z4564,Z804,Z804⟩,⟨(R Z1789 u36 36),(R Z5513 u93 93),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2556 u117 117),(R Z6364 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3528,(R (R Z7360 u28 28) u52 52),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,(R Z7413 u28 28),(R u1 Z16 1)⟩,⟨(R u90 Z895 90),Z4600,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u100 Z1855 100),(R Z5556 u93 93),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2640,Z6448,Z2640,Z2640⟩⟩,⟨⟨(R Z296 u102 102),Z3806,(R Z7596 u28 28),(R Z296 u102 102)⟩,⟨Z1114,(R Z5063 u84 84),Z1114,Z1114⟩,⟨(R u38 Z2046 38),Z5763,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z2840 63),Z6688,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z4175 u84 84) u117 117),(R (R Z7752 u28 28) u52 52),(R u14 Z447 14)⟩,⟨(R u90 Z1328 90),(R Z5185 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2242,Z5855,Z2242,Z2242⟩,⟨(R u57 Z3022 57),Z6975,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4382 u93 93),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1638,(R Z5418 u93 93),Z1638,Z1638⟩,⟨Z2434,Z6192,Z2434,Z2434⟩,⟨Z3352,(R Z7260 u31 31),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,(R Z7449 u28 28),(R u65 Z33 65)⟩,⟨Z943,(R Z4633 u117 117),Z943,Z943⟩,⟨Z1871,(R (R Z5577 u93 93) u117 117),Z1871,Z1871⟩,⟨Z2664,Z6512,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z322 71),Z3841,(R Z7647 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R (R Z5102 u84 84) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R Z5784 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2902 u64 64),(R Z6808 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u76 Z523 76),Z4204,(R Z7779 u31 31),(R u76 Z523 76)⟩,⟨Z1384,(R Z5229 u93 93),Z1384,Z1384⟩,⟨(R u76 Z2278 76),Z5988,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7027,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4416 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1674 1),Z5467,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6256 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3427,(R Z7288 u52 52),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,Z7482,(R u65 Z68 65)⟩,⟨Z1023,Z4663,Z1023,Z1023⟩,⟨(R u38 Z1931 38),Z5620,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2735,(R (R Z6564 u28 28) u52 52),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z339 7),Z3878,(R (R Z7695 u28 28) u52 52),(R u7 Z339 7)⟩,⟨Z1197,(R (R Z5123 u84 84) u117 117),Z1197,Z1197⟩,⟨Z2180,(R Z5807 u117 117),Z2180,Z2180⟩,⟨Z2928,(R Z6876 u52 52),Z2928,Z2928⟩⟩,⟨⟨(R u76 Z582 76),Z4244,Z7811,(R u76 Z582 76)⟩,⟨(R u90 Z1433 90),Z5270,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6048,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 Z3201 126),(R (R Z7128 u28 28) u31 31),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u14 Z761 14),(R Z4454 u117 117),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R Z1736 u36 36),Z5489,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2506,(R Z6312 u28 28),Z2506,Z2506⟩,⟨Z3503,Z7340,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3762,(R Z7564 u52 52),(R (R Z166 u12 12) u36 36)⟩,⟨Z1080,Z4699,Z1080,Z1080⟩,⟨(R u7 Z1995 7),Z5640,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2790 62),Z6636,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z386,(R (R Z4134 u84 84) u93 93),(R Z7732 u52 52),Z386⟩,⟨Z1228,(R Z5163 u84 84),Z1228,Z1228⟩,⟨Z2215,Z5829,Z2215,Z2215⟩,⟨(R u121 Z2956 121),Z6927,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z598 76),Z4344,Z7836,(R u76 Z598 76)⟩,⟨Z1584,Z5289,Z1584,Z1584⟩,⟨(R (R Z2396 u78 78) u102 102),Z6104,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3318,Z7201,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z817 1),Z4571,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1794 100),(R (R Z5517 u93 93) u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2585,Z6392,Z2585,Z2585⟩,⟨Z3545,Z7376,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,Z7419,(R u65 Z20 65)⟩,⟨(R u90 Z908 90),(R Z4607 u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u100 Z1859 100),(R Z5561 u93 93),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2646,Z6468,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z304 7),Z3824,(R Z7604 u31 31),(R u7 Z304 7)⟩,⟨(R Z1124 u94 94),(R Z5067 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2064,Z5769,Z2064,Z2064⟩,⟨Z2858,(R Z6712 u52 52),Z2858,Z2858⟩⟩,⟨⟨(R u76 Z470 76),(R Z4179 u84 84),(R Z7759 u28 28),(R u76 Z470 76)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5208 u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2254,(R Z5863 u117 117),Z2254,Z2254⟩,⟨(R u57 Z3032 57),Z6985,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4391 u93 93),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1649,(R Z5426 u93 93),Z1649,Z1649⟩,⟨Z2449,Z6208,Z2449,Z2449⟩,⟨Z3359,(R Z7264 u31 31),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3674,(R Z7456 u31 31),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),Z4642,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1885,(R (R Z5582 u93 93) u117 117),Z1885,Z1885⟩,⟨(R u100 Z2695 100),Z6524,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 Z327 71),Z3860,Z7668,(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R (R Z5108 u84 84) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),Z5791,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2911,(R Z6819 u28 28),Z2911,Z2911⟩⟩,⟨⟨Z532,Z4220,(R Z7783 u31 31),Z532⟩,⟨Z1389,(R Z5233 u93 93),Z1389,Z1389⟩,⟨(R u100 Z2282 100),Z6008,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3117,(R Z7032 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z733 71),Z4432,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),Z5474,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2485,Z6272,Z2485,Z2485⟩,⟨Z3451,Z7294,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3732,(R Z7491 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,Z4675,Z1044,Z1044⟩,⟨(R u38 Z1943 38),Z5625,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2743 u61 61),(R Z6576 u31 31),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z3882,(R Z7701 u31 31),(R u7 Z343 7)⟩,⟨Z1202,(R Z5149 u84 84),Z1202,Z1202⟩,⟨(R Z2187 u122 122),(R Z5812 u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2935 57),(R Z6892 u31 31),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4248,Z7820,(R u76 Z586 76)⟩,⟨Z1464,Z5274,Z1464,Z1464⟩,⟨Z2332,Z6060,Z2332,Z2332⟩,⟨(R u63 Z3228 63),(R Z7178 u28 28),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u14 Z774 14),Z4459,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u100 Z1752 100),Z5496,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2515 57),Z6332,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3512,Z7348,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3778,(R Z7578 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1087,Z4704,Z1087,Z1087⟩,⟨(R u71 Z2010 71),Z5645,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2816 126),(R Z6648 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4140 u84 84),(R (R Z7736 u28 28) u31 31),(R u1 Z398 1)⟩,⟨(R Z1233 u84 84),(R (R Z5168 u84 84) u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2226,Z5835,Z2226,Z2226⟩,⟨(R u121 Z2960 121),(R Z6937 u31 31),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u14 Z606 14),Z4350,Z7845,(R u14 Z606 14)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5295,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u63 Z2407 63),Z6124,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3322,(R Z7218 u31 31),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z843 65),Z4578,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,(R Z5543 u93 93),Z1805,Z1805⟩,⟨Z2605,Z6408,Z2605,Z2605⟩,⟨Z3572,Z7382,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R Z7393 u52 52),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z4584,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1848 100),(R Z5548 u93 93),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2612 u122 122),Z6428,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3786,(R Z7589 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1100,(R Z4716 u117 117),Z1100,Z1100⟩,⟨(R u71 Z2019 71),Z5754,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2831,Z6664,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z424 65),(R Z4166 u84 84),(R Z7742 u28 28),(R u65 Z424 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5175 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2234,(R Z5843 u117 117),Z2234,Z2234⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6942,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z638,Z4360,(R Z7851 u52 52),Z638⟩,⟨Z1620,Z5301,Z1620,Z1620⟩,⟨(R u63 Z2418 63),Z6156,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3328,Z7247,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,Z7437,(R u65 Z26 65)⟩,⟨Z919,Z4616,Z919,Z919⟩,⟨(R u100 Z1864 100),(R Z5567 u93 93),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2656,Z6492,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z315 7),Z3829,(R Z7633 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R Z5089 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2080 u102 102),(R Z5775 u117 117),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z2876 u127 127),Z6780,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4184 u84 84),(R (R Z7764 u28 28) u52 52),(R u90 Z486 90)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5219,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u100 Z2270 100),(R Z5918 u31 31),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z3048 121),(R Z6998 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R Z4403 u93 93),(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R Z1655 u94 94),Z5434,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2454,(R Z6228 u52 52),Z2454,Z2454⟩,⟨Z3388,(R Z7276 u52 52),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3692,Z7463,(R u1 Z44 1)⟩,⟨Z973,Z4654,Z973,Z973⟩,⟨(R (R Z1920 u102 102) u117 117),Z5611,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u100 Z2704 100),(R Z6544 u28 28),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u71 Z332 71),Z3866,(R (R Z7688 u28 28) u31 31),(R u71 Z332 71)⟩,⟨Z1177,(R (R Z5113 u84 84) u93 93),Z1177,Z1177⟩,⟨Z2145,(R Z5798 u117 117),Z2145,Z2145⟩,⟨Z2920,(R Z6841 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u76 Z575 76),Z4228,(R (R Z7792 u31 31) u52 52),(R u76 Z575 76)⟩,⟨(R u90 Z1421 90),Z5241,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u76 Z2287 76),(R Z6024 u52 52),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3123 u122 122),(R Z7058 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z745 71),Z4440,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),Z5479,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2498,(R Z6288 u52 52),Z2498,Z2498⟩,⟨Z3469,Z7304,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3739,(R Z7520 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4684,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1981 7),Z5630,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2777 62),(R Z6589 u31 31),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z364 71),Z3914,Z7715,(R u71 Z364 71)⟩,⟨Z1208,(R Z5154 u84 84),Z1208,Z1208⟩,⟨Z2196,Z5820,Z2196,Z2196⟩,⟨(R u57 Z2941 57),(R Z6915 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z591 76),Z4332,Z7826,(R u76 Z591 76)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5280,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2344,Z6076,Z2344,Z2344⟩,⟨(R u126 Z3301 126),Z7189,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z801 76),Z4554,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1765,Z5506,Z1765,Z1765⟩,⟨(R u121 Z2542 121),Z6352,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3524,(R Z7356 u28 28),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R Z7401 u28 28),(R u1 Z12 1)⟩,⟨Z864,Z4595,Z864,Z864⟩,⟨(R u100 Z1852 100),(R Z5553 u93 93),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2634 u52 52),(R Z6441 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z3801,(R Z7593 u28 28),(R u38 (R u14 Z267 14) 38)⟩,⟨Z1105,(R Z5058 u84 84),Z1105,Z1105⟩,⟨Z2024,Z5758,Z2024,Z2024⟩,⟨(R u63 Z2836 63),Z6680,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4171 u84 84),(R Z7749 u28 28),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R Z5181 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2239,(R Z5848 u117 117),Z2239,Z2239⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6962 u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4370 u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R Z1630 u31 31) u64 64),(R Z5307 u117 117),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2429,Z6180,Z2429,Z2429⟩,⟨Z3339,(R Z7254 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R (R Z7444 u28 28) u31 31),(R u65 Z30 65)⟩,⟨Z940,Z4630,Z940,Z940⟩,⟨(R u100 Z1868 100),(R (R Z5573 u93 93) u117 117),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2661,(R Z6500 u31 31),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z319 71),Z3837,(R (R Z7643 u28 28) u31 31),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R (R Z5098 u84 84) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z5780,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2888,(R Z6796 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R Z515 u12 12),(R Z4200 u93 93),(R (R Z7768 u28 28) u52 52),(R Z515 u12 12)⟩,⟨Z1376,(R Z5226 u93 93),Z1376,Z1376⟩,⟨(R u76 Z2275 76),Z5972,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3069 u127 127),Z7017,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z705,(R Z4412 u93 93),Z705,Z705⟩,⟨(R u1 Z1663 1),Z5441,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,Z6244,Z2472,Z2472⟩,⟨Z3422,Z7283,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,Z7479,(R u65 Z65 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4659 u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u38 Z1925 38),Z5615,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2723,(R Z6557 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R u7 Z336 7),Z3875,(R Z7692 u28 28),(R u7 Z336 7)⟩,⟨Z1191,(R Z5120 u84 84),Z1191,Z1191⟩,⟨(R Z2161 u46 46),(R Z5803 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2925,(R Z6845 u28 28),Z2925,Z2925⟩⟩,⟨⟨(R u76 Z579 76),(R Z4239 u117 117),Z7802,(R u76 Z579 76)⟩,⟨Z1427,Z5245,Z1427,Z1427⟩,⟨(R (R Z2316 u46 46) u61 61),Z6040,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3195 126),(R Z7097 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4447,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1706,Z5485,Z1706,Z1706⟩,⟨Z2503,Z6304,Z2503,Z2503⟩,⟨Z3498,Z7336,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3756,(R Z7528 u28 28),(R Z162 u12 12)⟩,⟨Z1077,(R Z4695 u117 117),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z5635,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u38 Z2786 38) 62),Z6620,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4124 u84 84),(R Z7725 u52 52),(R u71 Z368 71)⟩,⟨Z1222,(R Z5159 u84 84),Z1222,Z1222⟩,⟨Z2207,Z5825,Z2207,Z2207⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6923 u31 31),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z595 76),Z4340,(R Z7832 u52 52),(R u76 Z595 76)⟩,⟨(R u62 Z1515 62),Z5286,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2377 126),Z6092,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3305 126),Z7198,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z808 u78 78),Z4566,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1790 u36 36),(R Z5514 u93 93),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2560,(R Z6368 u31 31),Z2560,Z2560⟩,⟨Z3531,(R Z7361 u28 28),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3616,Z7416,(R u1 Z17 1)⟩,⟨Z897,Z4602,Z897,Z897⟩,⟨(R u100 Z1856 100),(R Z5557 u93 93),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2643,Z6452,Z2643,Z2643⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3808,(R Z7598 u31 31),(R (R Z297 u78 78) u102 102)⟩,⟨Z1115,(R Z5064 u84 84),Z1115,Z1115⟩,⟨(R Z2055 u36 36),Z5765,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z2842 63),(R Z6704 u52 52),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u14 Z458 14),(R (R Z4176 u84 84) u117 117),(R Z7753 u28 28),(R u14 Z458 14)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5187 u84 84) u117 117),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2243,(R Z5857 u117 117),Z2243,Z2243⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6976,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4383 u93 93),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1640,(R Z5423 u93 93),Z1640,Z1640⟩,⟨Z2438,(R Z6196 u28 28),Z2438,Z2438⟩,⟨Z3353,(R Z7261 u31 31),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R Z7450 u28 28),(R u65 Z34 65)⟩,⟨Z958,(R Z4635 u117 117),Z958,Z958⟩,⟨(R u38 Z1873 38),(R Z5578 u93 93),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2665,Z6516,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z324 71),Z3854,(R (R Z7650 u28 28) u52 52),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R (R Z5105 u84 84) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z5786,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6814,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),Z4214,(R (R Z7780 u31 31) u52 52),(R u76 Z525 76)⟩,⟨Z1385,(R Z5230 u93 93),Z1385,Z1385⟩,⟨(R u100 Z2279 100),(R Z5992 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7028,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4429,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1675 1),Z5468,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6260 u31 31),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3428,Z7289,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,Z7485,(R u65 Z69 65)⟩,⟨Z1028,Z4666,Z1028,Z1028⟩,⟨(R u38 Z1934 38),(R Z5621 u117 117),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2738,(R Z6565 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z340 7),Z3879,(R Z7696 u28 28),(R u7 Z340 7)⟩,⟨Z1199,(R Z5124 u84 84),Z1199,Z1199⟩,⟨(R Z2183 u122 122),Z5808,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2929,Z6880,Z2929,Z2929⟩⟩,⟨⟨(R u76 Z583 76),Z4245,Z7814,(R u76 Z583 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5271,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2321 u61 61),Z6052,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3202 126),(R Z7132 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u14 Z762 14),(R Z4455 u117 117),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u100 Z1740 100),Z5491,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2507,(R Z6316 u31 31),Z2507,Z2507⟩,⟨Z3505,(R Z7341 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3763,(R Z7566 u52 52),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1081,Z4700,Z1081,Z1081⟩,⟨(R u7 Z1996 7),Z5641,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6641,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨Z387,(R (R Z4135 u84 84) u93 93),(R (R Z7733 u28 28) u31 31),Z387⟩,⟨(R Z1229 u84 84),(R Z5165 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2220,Z5830,Z2220,Z2220⟩,⟨(R u121 Z2957 121),Z6928,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z599,Z4346,(R Z7838 u52 52),Z599⟩,⟨Z1585,Z5290,Z1585,Z1585⟩,⟨Z2401,Z6108,Z2401,Z2401⟩,⟨Z3319,Z7204,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z823 1),(R Z4574 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1796 100),(R Z5518 u93 93),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2586 u52 52),(R Z6396 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3547,Z7377,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7420,(R u65 Z21 65)⟩,⟨Z909,(R Z4608 u117 117),Z909,Z909⟩,⟨(R u100 Z1860 100),(R (R Z5562 u93 93) u117 117),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2648,Z6472,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z305 7),Z3825,(R Z7625 u52 52),(R u7 Z305 7)⟩,⟨(R Z1126 u94 94),(R Z5068 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2073 100),(R Z5770 u117 117),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6737,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4180 u84 84),(R Z7760 u28 28),(R u90 Z476 90)⟩,⟨Z1341,Z5212,Z1341,Z1341⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5864 u117 117),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u57 Z3033 57),(R Z6990 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4392 u93 93),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1651,(R (R Z5427 u93 93) u117 117),Z1651,Z1651⟩,⟨(R Z2450 u127 127),Z6212,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3382,Z7266,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R Z7457 u31 31),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),Z4643,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,(R Z5584 u93 93),Z1897,Z1897⟩,⟨Z2697,(R Z6528 u52 52),Z2697,Z2697⟩⟩,⟨⟨(R u71 Z328 71),Z3861,Z7669,(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R (R Z5109 u84 84) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),(R Z5792 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2913,(R Z6829 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z535,Z4223,(R Z7787 u31 31),Z535⟩,⟨Z1390,Z5237,Z1390,Z1390⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6012,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R Z3118 u122 122),Z7033,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z736 71),Z4434,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),Z5475,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,Z6276,Z2487,Z2487⟩,⟨Z3452,Z7296,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3733,(R Z7499 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R Z4679 u117 117),Z1046,Z1046⟩,⟨(R (R u38 Z1948 38) u46 46),Z5626,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R Z2744 u61 61),(R Z6580 u31 31),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z3883,(R (R Z7703 u31 31) u52 52),(R u7 Z344 7)⟩,⟨Z1203,(R Z5150 u84 84),Z1203,Z1203⟩,⟨(R Z2188 u122 122),Z5814,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2936 57),Z6901,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4314 u93 93),(R Z7821 u52 52),(R u76 Z587 76)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5275,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2334,(R Z6061 u28 28),Z2334,Z2334⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7179 u31 31),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z783 u12 12),Z4460,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u100 Z1753 100),Z5497,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2516 57),Z6337,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3517,Z7349,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3780,Z7581,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R Z4711 u117 117),Z1088,Z1088⟩,⟨(R u71 Z2012 71),(R Z5647 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2825,Z6652,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z415 65),(R Z4150 u84 84),(R (R Z7737 u28 28) u31 31),(R u65 Z415 65)⟩,⟨(R Z1234 u84 84),(R Z5169 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2228,Z5838,Z2228,Z2228⟩,⟨(R u121 Z2961 121),Z6938,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u14 Z609 14),Z4352,(R Z7846 u52 52),(R u14 Z609 14)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5296,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u63 Z2409 63),Z6128,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3323,(R Z7239 u31 31),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z845 65),Z4579,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,(R Z5544 u93 93),Z1817,Z1817⟩,⟨(R Z2607 u122 122),(R Z6409 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3574,Z7383,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,Z7394,(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z4590,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1849 100),(R Z5549 u93 93),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2613,Z6432,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3787,(R Z7590 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1101,Z4722,Z1101,Z1101⟩,⟨(R u71 Z2021 71),Z5755,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2832,(R Z6668 u52 52),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z427 65),(R Z4167 u84 84),(R Z7745 u28 28),(R u65 Z427 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5176 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2236,Z5844,Z2236,Z2236⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6945,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4362,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R Z1627 u28 28) u31 31),(R Z5303 u117 117),(R (R Z1627 u28 28) u31 31),(R (R Z1627 u28 28) u31 31)⟩,⟨(R u63 Z2420 63),Z6160,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3333,(R (R Z7248 u28 28) u31 31),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,Z7440,(R u65 Z27 65)⟩,⟨Z922,Z4623,Z922,Z922⟩,⟨(R u100 Z1865 100),(R (R Z5568 u93 93) u117 117),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2658,(R Z6493 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z316 7),Z3830,(R Z7634 u31 31),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R Z5095 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z5776,Z2083,Z2083⟩,⟨(R (R Z2877 u117 117) u127 127),Z6782,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z493,Z4195,(R Z7765 u28 28),Z493⟩,⟨Z1372,Z5220,Z1372,Z1372⟩,⟨(R u76 Z2272 76),Z5956,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z3058 121),(R (R Z6999 u28 28) u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R (R Z4407 u93 93) u117 117),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R Z1656 u94 94),Z5435,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2459,Z6232,Z2459,Z2459⟩,⟨Z3390,Z7277,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,Z7467,(R u65 Z62 65)⟩,⟨Z976,Z4655,Z976,Z976⟩,⟨(R (R Z1921 u102 102) u117 117),Z5612,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u100 Z2706 100),(R Z6548 u28 28),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z333 71),Z3868,(R Z7689 u28 28),(R u71 Z333 71)⟩,⟨Z1182,(R Z5117 u84 84),Z1182,Z1182⟩,⟨Z2151,Z5799,Z2151,Z2151⟩,⟨Z2921,(R Z6842 u28 28),Z2921,Z2921⟩⟩,⟨⟨(R u76 Z576 76),Z4231,(R Z7793 u31 31),(R u76 Z576 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5242,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6028,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7059 u31 31),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4442,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),Z5481,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2500,Z6292,Z2500,Z2500⟩,⟨Z3471,Z7306,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3741,(R (R Z7522 u28 28) u31 31),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4686,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1984 7),Z5632,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6592 u31 31),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u71 Z365 71),Z3923,(R Z7716 u52 52),(R u71 Z365 71)⟩,⟨Z1210,(R Z5155 u84 84),Z1210,Z1210⟩,⟨Z2198,Z5821,Z2198,Z2198⟩,⟨(R u57 Z2945 57),Z6916,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z592 76),Z4334,(R Z7828 u52 52),(R u76 Z592 76)⟩,⟨(R u62 Z1504 62),Z5282,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2345,Z6080,Z2345,Z2345⟩,⟨(R u126 Z3302 126),(R Z7192 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z802 76),Z4556,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1787 u36 36),(R Z5511 u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2547 121),Z6356,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3525,(R Z7357 u28 28),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,(R Z7409 u52 52),(R u1 Z14 1)⟩,⟨Z877,Z4596,Z877,Z877⟩,⟨(R u100 Z1853 100),(R Z5554 u93 93),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2635 u52 52),(R Z6444 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z294 u78 78),Z3803,(R Z7594 u28 28),(R Z294 u78 78)⟩,⟨Z1108,(R (R Z5059 u84 84) u93 93),Z1108,Z1108⟩,⟨Z2030,Z5759,Z2030,Z2030⟩,⟨Z2837,(R Z6684 u52 52),Z2837,Z2837⟩⟩,⟨⟨Z436,(R Z4172 u84 84),(R Z7750 u28 28),Z436⟩,⟨(R u90 Z1316 90),(R (R Z5183 u84 84) u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2240,Z5850,Z2240,Z2240⟩,⟨(R u57 Z3020 57),(R Z6972 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4371 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5308 u117 117),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2431,Z6184,Z2431,Z2431⟩,⟨Z3341,(R (R Z7255 u28 28) u52 52),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R Z7446 u28 28),(R u65 Z31 65)⟩,⟨Z941,Z4631,Z941,Z941⟩,⟨(R u100 Z1869 100),(R Z5574 u93 93),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2662,Z6504,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z320 71),Z3839,(R Z7644 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5099 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),Z5781,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6804 u52 52),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),Z4202,(R Z7771 u31 31),(R Z518 u12 12)⟩,⟨Z1378,(R Z5227 u93 93),Z1378,Z1378⟩,⟨(R u100 Z2276 100),Z5980,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3071,(R Z7020 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z707 7),(R Z4414 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z5465,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6248,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3424,Z7284,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,Z7480,(R u65 Z66 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4660 u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u38 Z1927 38),Z5618,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2729,(R Z6560 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R u7 Z337 7),Z3876,(R Z7693 u28 28),(R u7 Z337 7)⟩,⟨Z1193,(R Z5121 u84 84),Z1193,Z1193⟩,⟨(R Z2162 u46 46),Z5804,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2926,(R (R Z6846 u28 28) u52 52),Z2926,Z2926⟩⟩,⟨⟨(R u76 Z580 76),(R Z4240 u117 117),Z7804,(R u76 Z580 76)⟩,⟨(R u76 Z1430 76),Z5268,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6041,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z3197 126),(R Z7119 u31 31),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z754,Z4450,Z754,Z754⟩,⟨Z1712,Z5486,Z1712,Z1712⟩,⟨Z2504,Z6305,Z2504,Z2504⟩,⟨Z3500,Z7338,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3759,(R (R Z7529 u28 28) u52 52),(R (R Z163 u12 12) u36 36)⟩,⟨Z1078,(R Z4696 u117 117),Z1078,Z1078⟩,⟨(R u7 Z1992 7),Z5636,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2787 62),Z6632,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4130 u84 84),(R Z7728 u52 52),(R u71 Z369 71)⟩,⟨Z1223,(R Z5160 u84 84),Z1223,Z1223⟩,⟨Z2208,Z5826,Z2208,Z2208⟩,⟨(R u121 Z2954 121),Z6925,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z596 76),Z4342,Z7834,(R u76 Z596 76)⟩,⟨(R u62 (R u14 Z1516 14) 62),Z5287,(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨(R u126 Z2380 126),(R Z6096 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3306 126),Z7199,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z811,Z4567,Z811,Z811⟩,⟨Z1791,(R Z5515 u93 93),Z1791,Z1791⟩,⟨(R Z2581 u52 52),Z6376,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3533,(R Z7365 u31 31),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,Z7417,(R u1 Z18 1)⟩,⟨(R u90 Z899 90),Z4604,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u100 Z1857 100),(R Z5559 u93 93),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2644,(R Z6456 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3809,(R Z7601 u31 31),(R (R Z298 u78 78) u102 102)⟩,⟨Z1121,(R Z5065 u84 84),Z1121,Z1121⟩,⟨(R u100 Z2061 100),Z5766,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2848,Z6705,Z2848,Z2848⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4177 u84 84),(R Z7756 u28 28),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5188 u84 84) u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2245,(R Z5858 u117 117),Z2245,Z2245⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6980 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4386 u93 93),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1641,(R Z5424 u93 93),Z1641,Z1641⟩,⟨Z2440,(R Z6200 u31 31),Z2440,Z2440⟩,⟨Z3355,(R Z7262 u31 31),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3671,(R (R Z7451 u28 28) u52 52),Z35⟩,⟨Z961,(R Z4636 u117 117),Z961,Z961⟩,⟨(R u38 Z1876 38),(R Z5579 u93 93),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z2693,Z6520,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z325 71),Z3858,(R Z7656 u31 31),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R (R Z5106 u84 84) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),Z5789,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2908,(R Z6816 u52 52),Z2908,Z2908⟩⟩,⟨⟨(R u76 Z526 76),Z4216,(R Z7781 u31 31),(R u76 Z526 76)⟩,⟨Z1386,(R (R Z5231 u93 93) u117 117),Z1386,Z1386⟩,⟨Z2280,(R Z5996 u31 31),Z2280,Z2280⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7029 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4430,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1677 1),Z5471,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2482,Z6264,Z2482,Z2482⟩,⟨Z3430,Z7291,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,Z7487,(R u65 Z70 65)⟩,⟨Z1032,Z4667,Z1032,Z1032⟩,⟨(R u38 Z1936 38),Z5622,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2740 u61 61),(R Z6568 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z341 7),Z3880,(R Z7697 u31 31),(R u7 Z341 7)⟩,⟨Z1200,(R Z5125 u84 84),Z1200,Z1200⟩,⟨(R Z2185 u122 122),Z5809,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2930,(R Z6881 u52 52),Z2930,Z2930⟩⟩,⟨⟨(R u76 Z584 76),Z4246,Z7818,(R u76 Z584 76)⟩,⟨(R u76 Z1439 76),Z5272,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2323,Z6056,Z2323,Z2323⟩,⟨(R u126 Z3207 126),(R Z7140 u31 31),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u14 Z772 14),(R Z4456 u117 117),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R u100 Z1741 100),Z5492,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2509 57),Z6324,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3508,Z7342,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3775,(R Z7568 u28 28),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1082,Z4702,Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z5643 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2809 126),Z6644,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4138 u84 84),(R (R Z7734 u28 28) u31 31),(R u1 Z389 1)⟩,⟨(R Z1230 u84 84),(R Z5166 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2222,(R Z5832 u117 117),Z2222,Z2222⟩,⟨(R u121 Z2958 121),Z6931,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u14 Z603 14),Z4347,Z7839,(R u14 Z603 14)⟩,⟨(R Z1600 u93 93),Z5292,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2402,Z6112,Z2402,Z2402⟩,⟨Z3320,Z7216,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z828 1),(R Z4575 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1797 100),(R Z5519 u93 93),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2599,Z6400,Z2599,Z2599⟩,⟨Z3550,Z7380,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R Z7421 u52 52),(R u65 Z22 65)⟩,⟨(R u90 Z910 90),Z4610,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u100 Z1861 100),(R Z5563 u93 93),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2649,Z6476,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z306 7),Z3826,Z7629,(R u7 Z306 7)⟩,⟨(R Z1127 u94 94),(R (R Z5069 u84 84) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2074 100),Z5771,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6753,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4181 u84 84),(R (R Z7761 u28 28) u52 52),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1355,Z5213,Z1355,Z1355⟩,⟨(R (R Z2266 u12 12) u36 36),Z5866,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u57 Z3034 57),(R (R Z6992 u28 28) u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4394 u93 93),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1652,(R Z5428 u93 93),Z1652,Z1652⟩,⟨(R Z2451 u127 127),Z6216,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3384,Z7267,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R Z7458 u31 31),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),Z4644,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1908,Z5608,Z1908,Z1908⟩,⟨(R u100 Z2698 100),Z6532,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u71 Z329 71),Z3862,(R Z7671 u52 52),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R (R Z5110 u84 84) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z5794,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2914,(R Z6837 u52 52),Z2914,Z2914⟩⟩,⟨⟨Z545,Z4224,(R Z7788 u31 31),Z545⟩,⟨Z1391,Z5238,Z1391,Z1391⟩,⟨(R u76 Z2284 76),Z6016,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R Z3119 u122 122),Z7042,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z739 71),Z4435,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),Z5476,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z6280,Z2489,Z2489⟩,⟨Z3455,(R Z7297 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3735,(R Z7510 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1047,(R Z4680 u117 117),Z1047,Z1047⟩,⟨(R (R u38 Z1949 38) u46 46),Z5627,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R Z2745 u61 61),(R Z6581 u31 31),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z3884,(R Z7704 u31 31),(R u71 Z361 71)⟩,⟨Z1205,(R Z5151 u84 84),Z1205,Z1205⟩,⟨Z2189,Z5817,Z2189,Z2189⟩,⟨(R u57 Z2937 57),Z6909,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u76 Z588 76),Z4318,Z7822,(R u76 Z588 76)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5277,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2336,(R Z6064 u28 28),Z2336,Z2336⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7183,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z790 76),Z4462,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u100 Z1754 100),Z5501,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2518 57),Z6340,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3519,(R Z7351 u52 52),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3782,Z7584,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1097,(R Z4712 u117 117),Z1097,Z1097⟩,⟨(R u71 Z2013 71),(R Z5648 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2826,Z6653,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z418 65),(R Z4154 u84 84),(R (R Z7738 u28 28) u31 31),(R u65 Z418 65)⟩,⟨Z1235,(R Z5170 u84 84),Z1235,Z1235⟩,⟨Z2230,(R Z5839 u117 117),Z2230,Z2230⟩,⟨(R u121 Z2962 121),Z6939,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z612,(R Z4355 u117 117),Z7847,Z612⟩,⟨(R Z1604 u127 127),Z5298,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2413 63),(R Z6136 u31 31),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3324,Z7240,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z847 65),Z4580,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1845 100),(R Z5545 u93 93),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2608 u122 122),(R Z6412 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3575,(R Z7390 u52 52),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41917 ok41917)
