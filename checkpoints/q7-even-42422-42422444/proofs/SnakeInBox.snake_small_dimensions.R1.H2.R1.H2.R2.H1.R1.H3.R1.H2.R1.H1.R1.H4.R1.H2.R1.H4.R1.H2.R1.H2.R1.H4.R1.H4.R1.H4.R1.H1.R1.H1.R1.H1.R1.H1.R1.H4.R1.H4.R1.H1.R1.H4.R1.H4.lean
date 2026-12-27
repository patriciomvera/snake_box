import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s19644 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 119854821228596) (lf 548883) (lf 548883)) (node (lf 59928820162635) (lf 130854232637476) (lf 59928820162635) (lf 59928820162635)) (lf 3260687) (lf 981868289704280088)) (node (node (lf 101165808427158) (lf 125356808634454) (lf 101165808427158) (lf 101165808427158)) (node (lf 119311307448473) (lf 8560289163674697580624) (lf 119311307448473) (lf 119311307448473)) (lf 3391835) (lf 918820093944234012)) (node (node (lf 22542605918217) (lf 1026940568519524438) (lf 22542605918217) (lf 22542605918217)) (lf 135805324288199) (lf 1053928081825431563) (lf 1053954470104891432)) (node (node (lf 1107986675685277846) (lf 14495809548) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 16040927441) (lf 126451891093515) (lf 954857684774584364))) (node (node (node (lf 9887797112474236461066) (lf 981894682144096328) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 6375989319) (lf 118759605190694) (lf 6375989319) (lf 6375989319)) (lf 3522845) (lf 7527046286976412385308)) (node (node (lf 15944730714125) (lf 918844283200045128) (lf 15944730714125) (lf 15944730714125)) (lf 122060489244826) (lf 3359079) (lf 8634103132980131954716)) (node (node (lf 129205167055019) (lf 1053968764695822438) (lf 129205167055019) (lf 129205167055019)) (lf 57731273498665) (lf 94566053412875) (lf 1035953265466703912)) (node (node (lf 14295867593) (lf 96760244764692) (lf 14295867593) (lf 14295867593)) (lf 811059) (lf 981868287690604568) (lf 1026915281094344748))) (node (node (node (lf 5435957257) (lf 116560447340628) (lf 5435957257) (lf 5435957257)) (node (lf 5436448785) (lf 1071975469979385898) (lf 5436448785) (lf 5436448785)) (lf 3350935) (lf 85769960456220)) (node (node (lf 14966579351) (lf 1035937873511891016) (lf 14966579351) (lf 14966579351)) (lf 23623090256) (lf 3424627) (lf 5771788328)) (node (node (lf 11068532859376786243596) (lf 114354578292744) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 61030076801099) (lf 112162668904455) (lf 102266796605484)) (node (node (lf 98531217785703672605851654) (lf 999917874599149590) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121147495) (lf 1026904284635496472) (lf 119859250413620))) (node (node (node (lf 1237015) (lf 1053952276450590792) (lf 1237015) (lf 1237015)) (node (lf 5839151123) (lf 1044949475108126800) (lf 5839151123) (lf 5839151123)) (lf 3391821) (lf 1026922980091658268)) (node (node (lf 2885984291) (lf 1026932873280389196) (lf 2885984291) (lf 2885984291)) (lf 59930430971941) (lf 3506557) (lf 125356808634408)) (node (node (lf 11879686289) (lf 114361557975048) (lf 11879686289) (lf 11879686289)) (lf 7315693645) (lf 1053954470104891399) (lf 1053944578929672236)) (node (node (lf 14564270279) (lf 8781650066171335786528) (lf 14564270279) (lf 14564270279)) (lf 3195139) (lf 7527172385566955733016) (lf 1053954470104891444)))) (node (node (node (node (lf 319495) (lf 1053968763756265524) (lf 319495) (lf 319495)) (node (lf 12249124497688531386380) (lf 1044949469739221028) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3227925) (lf 85765396955164)) (node (node (lf 1270030489893355530) (lf 1026940574290968666) (lf 1270030489893355530) (lf 1270030489893355530)) (lf 14564262040) (lf 3539291) (lf 8486457122796149047324)) (node (node (lf 57727112241161) (lf 1053967664244621398) (lf 57727112241161) (lf 57727112241161)) (lf 135805726941383) (lf 116553870016519) (lf 1026937269984591912)) (node (node (lf 12416630936) (lf 122058139484172) (lf 12416630936) (lf 12416630936)) (lf 16040730801) (lf 702645108243398680) (lf 8634031084182186917932))) (node (node (node (lf 1695889) (lf 109963377573960) (lf 1695889) (lf 1695889)) (node (lf 14027448519) (lf 972886382303821862) (lf 14027448519) (lf 14027448519)) (lf 3195179) (lf 8412490002516081475612)) (node (node (lf 1279038238836817932) (lf 954873080219074632) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1826911) (lf 3342697) (lf 1053928082765594652)) (node (node (lf 128655344124075) (lf 2416082952) (lf 128655344124075) (lf 128655344124075)) (lf 66527500738633) (lf 5771788299) (lf 126451891093544)) (node (node (lf 1745097) (lf 999892582073188372) (lf 1745097) (lf 1745097)) (lf 2023635) (lf 774702702281457688) (lf 112162400469044))) (node (node (node (lf 14027071633) (lf 1026940574022533210) (lf 14027071633) (lf 14027071633)) (node (lf 14027448521) (lf 1044936280431722544) (lf 14027448521) (lf 14027448521)) (lf 3522881) (lf 954863187030343708)) (node (node (lf 2214830105) (lf 8412670172889455689804) (lf 2214830105) (lf 2214830105)) (lf 23622975520) (lf 3424633) (lf 8053489704)) (node (node (lf 1417386) (lf 130849265975304) (lf 1417386) (lf 1417386)) (lf 13355938164705535279146) (lf 125356808634375) (lf 100067101556780)) (node (node (lf 15436677319) (lf 118759605092378) (lf 15436677319) (lf 15436677319)) (lf 7986798679) (lf 900819991233363992) (lf 918844280247222324))) (node (node (node (lf 100615985504407) (lf 981896881435787340) (lf 100615985504407) (lf 100615985504407)) (node (lf 14631469267) (lf 1044957171689521246) (lf 14631469267) (lf 14631469267)) (lf 3244369) (lf 7527172387765978988572)) (node (node (lf 29140078370853) (lf 1026937269984608340) (lf 29140078370853) (lf 29140078370853)) (lf 13134604257418382426148) (lf 3408255) (lf 918844280247222312)) (node (node (lf 3557187603) (lf 118760543928328) (lf 3557187603) (lf 3557187603)) (lf 1957999) (lf 1026937269984591883) (lf 900814489246040108)) (node (node (lf 1663051) (lf 118758396182564) (lf 1663051) (lf 1663051)) (lf 3514795) (lf 900803496411463704) (lf 1026937269984591924)))) (node (node (node (node (lf 9740205143287027277830) (lf 112162669772876) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 13960323274) (lf 1044957166320730148) (lf 13960323274) (lf 13960323274)) (lf 3162395) (lf 954848888546983964)) (node (node (lf 120409073885339) (lf 1053967669613379684) (lf 120409073885339) (lf 120409073885339)) (lf 1558297154224275530) (lf 3440993) (lf 1026906483659030556)) (node (node (lf 57727649128457) (lf 128650914381910) (lf 57727649128457) (lf 57727649128457)) (lf 9076870068535266394278) (lf 102266124468235) (lf 119852807929896)) (node (node (lf 12550815898) (lf 999913472794427404) (lf 12550815898) (lf 12550815898)) (lf 1712305) (lf 702645112806801432) (lf 1035922479141011500))) (node (node (node (lf 113261375897744) (lf 1026932877441138764) (lf 113261375897744) (lf 113261375897744)) (node (lf 16040714443) (lf 1044953871946678310) (lf 16040714443) (lf 16040714443)) (lf 3457325) (lf 100066027536412)) (node (node (lf 10738704538) (lf 1053952271081717832) (lf 10738704538) (lf 10738704538)) (lf 778319) (lf 3457387) (lf 954857684640038952)) (node (node (lf 26941055082509) (lf 87963346403336) (lf 26941055082509) (lf 26941055082509)) (lf 13282196222757367775272) (lf 8053489675) (lf 918828887084269612)) (node (node (lf 1876173) (lf 999907975236206612) (lf 1876173) (lf 1876173)) (lf 1728691) (lf 8412490000317058220056) (lf 125356540198964))) (node (node (node (lf 1812111379) (lf 1053967669344944228) (lf 1812111379) (lf 1812111379)) (node (lf 941365585509941392) (lf 936857586492899398) (lf 941365585509941392) (lf 941365585509941392)) (lf 3227975) (lf 1035927980323160092)) (node (node (lf 270353) (lf 981896874993303628) (lf 270353) (lf 270353)) (lf 6778806307) (lf 3539321) (lf 12214517800)) (node (node (lf 11745452199) (lf 118758396182536) (lf 11745452199) (lf 11745452199)) (lf 129207851638955) (lf 12483231755) (lf 100067101835308)) (node (node (lf 57729796874311) (lf 1044923081459793952) (lf 57729796874311) (lf 57729796874311)) (lf 206716307161204) (lf 100065759658008) (lf 1026930672914726964))) (node (node (node (lf 18143619768341) (lf 112162669264972) (lf 18143619768341) (lf 18143619768341)) (node (lf 186924762046484) (lf 999917877820375110) (lf 186924762046484) (lf 186924762046484)) (lf 3473749) (lf 8633977032190565351452)) (node (node (lf 1368103) (lf 8412697198885266473044) (lf 1368103) (lf 1368103)) (lf 61029942616135) (lf 900803493189845003) (lf 1026930672914726952)) (node (node (lf 1387172460461703188) (lf 127557845188616) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1648378493627318350) (lf 8053768203) (lf 8633977040986658373676)) (node (node (lf 129206509478091) (lf 101166478606372) (lf 129206509478091) (lf 129206509478091)) (lf 3326217) (lf 918817894920978456) (lf 119852807929908)))) (node (node (node (node (lf 352267) (lf 125356809306212) (lf 352267) (lf 352267)) (node (lf 7449747535) (lf 8560081975002093977638) (lf 7449747535) (lf 7449747535)) (lf 3391773) (lf 85769960357916)) (node (node (lf 119859250970779) (lf 7822338331533634011208) (lf 119859250970779) (lf 119859250970779)) (lf 122610245066907) (lf 3391845) (lf 8412697168098940895260)) (node (node (lf 1342130965958639626) (lf 1035947769116541018) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 9076870067985174806694) (lf 954857684640038923) (lf 8053768232)) (node (node (lf 401441) (lf 118757590777876) (lf 401441) (lf 401441)) (lf 974947) (lf 102264782258200) (lf 8634058105779951190060))) (node (node (node (lf 3288473613) (lf 981901279213862996) (lf 3288473613) (lf 3288473613)) (node (lf 8781650092566125297862) (lf 118759605223466) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3391797) (lf 981870486713958428)) (node (node (lf 10805829783) (lf 981894677983346760) (lf 10805829783) (lf 10805829783)) (lf 14967062686) (lf 3309935) (lf 94566053412904)) (node (node (lf 11068262641749675245580) (lf 1044923081459761160) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 15638241481) (lf 112162400468999) (lf 1026915279751774252)) (node (node (lf 47833655337027) (lf 828753600967917590) (lf 47833655337027) (lf 47833655337027)) (lf 958549) (lf 900803493190074392) (lf 109963645616180))) (node (node (node (lf 46731190542357) (lf 918844287629230152) (lf 46731190542357) (lf 46731190542357)) (node (lf 5704933443) (lf 1071965575314260038) (lf 5704933443) (lf 5704933443)) (lf 3424585) (lf 918836589034569756)) (node (node (lf 88521290514576) (lf 8412697194487219961932) (lf 88521290514576) (lf 88521290514576)) (lf 15772459235) (lf 3391869) (lf 109963645616168)) (node (node (lf 3288703017) (lf 101166881308680) (lf 3288703017) (lf 3288703017)) (lf 129207784521898) (lf 109959216431111) (lf 102266124812332)) (node (node (lf 1477237857751474246) (lf 999900283084193824) (lf 1477237857751474246) (lf 1477237857751474246)) (lf 7986864223) (lf 981886983549435928) (lf 112155958018100))) (node (node (node (lf 101715631349911) (lf 1035944475010842708) (lf 101715631349911) (lf 101715631349911)) (node (lf 12618104422856248672326) (lf 8560289160376162697290) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3408215) (lf 8043699236229295472668)) (node (node (lf 15436464295) (lf 1026937271326900308) (lf 15436464295) (lf 15436464295)) (lf 108203214782563847118798886) (lf 102265050595339) (lf 954875276826345512)) (node (node (lf 101717107859607) (lf 1071984262045827080) (lf 101717107859607) (lf 101717107859607)) (lf 16040911055) (lf 119854821228551) (lf 8043699245025388494892)) (node (node (lf 128656686547147) (lf 111063023042596) (lf 128656686547147) (lf 128656686547147)) (lf 3293453) (lf 981868287690981400) (lf 8053768244))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1035953265466703924) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 44535388921869) (lf 118760543928356) (lf 44535388921869) (lf 44535388921869)) (lf 3293455) (lf 1026904285978066968)) (node (node (lf 118757994471574) (lf 126456320278614) (lf 118757994471574) (lf 118757994471574)) (node (lf 14564360392) (lf 8781650092559614853200) (lf 14564360392) (lf 14564360392)) (lf 3440987) (lf 954848888681562140)) (node (node (lf 57727112241189) (lf 1053962166686400598) (lf 57727112241189) (lf 57727112241189)) (lf 131407143526599) (lf 85769960259595) (lf 112158239719464)) (node (node (lf 1107986675685179542) (lf 101166210138124) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16040927409) (lf 128650914381831) (lf 8043735273822407524396))) (node (node (node (lf 9887797121270329483274) (lf 1026930678417883208) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7449731143) (lf 999900283486847014) (lf 7449731143) (lf 7449731143)) (lf 3162407) (lf 7822194192156302082076)) (node (node (lf 18143888187405) (lf 8043735289215570313288) (lf 18143888187405) (lf 18143888187405)) (lf 122060489179290) (lf 3424615) (lf 1026906485001322524)) (node (node (lf 102266259734699) (lf 87968782221324) (lf 102266259734699) (lf 102266259734699)) (lf 66527500755017) (lf 12482674699) (lf 1053967664244621352)) (node (node (lf 15369609417) (lf 12348325908) (lf 15369609417) (lf 15369609417)) (lf 679987) (lf 1026904284635398168) (lf 1035922480349102124))) (node (node (node (lf 5436088337) (lf 125356540198998) (lf 5436088337) (lf 5436088337)) (node (lf 5436416017) (lf 8560289142783976652842) (lf 5436416017) (lf 5436416017)) (lf 3408193) (lf 102266796474396)) (node (node (lf 999887088878043286) (lf 1053952272021405768) (lf 999887088878043286) (lf 999887088878043286)) (lf 23623090208) (lf 3252619) (lf 119852807651368)) (node (node (lf 11812577450) (lf 14495809544) (lf 11812577450) (lf 11812577450)) (lf 61030076604459) (lf 112162668904459) (lf 900819992575541292)) (node (node (lf 127007486189767) (lf 972865490777276442) (lf 127007486189767) (lf 127007486189767)) (lf 8121147479) (lf 1035911484024455192) (lf 125356808634420))) (node (node (node (lf 1252013892092182534) (lf 109963646009416) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 6107586627) (lf 122060287705182) (lf 6107586627) (lf 6107586627)) (lf 3457357) (lf 1035930179346415644)) (node (node (lf 24741763391523) (lf 1035940072535146572) (lf 24741763391523) (lf 24741763391523)) (lf 13134604257418583777378) (lf 3539325) (lf 126456320278568)) (node (node (lf 97318457409680) (lf 14497021960) (lf 97318457409680) (lf 97318457409680)) (lf 7315693613) (lf 1053954470104891403) (lf 102266125090860)) (node (node (lf 119311039013063) (lf 792724797103849508) (lf 119311039013063) (lf 119311039013063)) (lf 3227907) (lf 8043681219631762702360) (lf 112158239719476)))) (node (node (node (node (lf 581639) (lf 126451891093556) (lf 581639) (lf 581639)) (node (lf 1495254455082893324) (lf 122060286967844) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 3162391) (lf 102265050693660)) (node (node (lf 10404368996933625331722) (lf 1053962172055240794) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 119311240331416) (lf 3318163) (lf 8634031075386093895708)) (node (node (lf 26940786647049) (lf 125352379449430) (lf 26940786647049) (lf 26940786647049)) (lf 131407143297191) (lf 116553870016523) (lf 1035944469373550632)) (node (node (lf 12416630936) (lf 999907975236206604) (lf 12416630936) (lf 12416630936)) (lf 1908945) (lf 7379400274593406222360) (lf 954857687056285740))) (node (node (node (lf 1433759) (lf 954875283403079756) (lf 1433759) (lf 1433759)) (node (lf 14966989007) (lf 972891879862042662) (lf 14966989007) (lf 14966989007)) (lf 3260715) (lf 8486276978811053899804)) (node (node (lf 1279039888305586188) (lf 981894675970048072) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 6376087639) (lf 3359083) (lf 102266124468264)) (node (node (lf 1417261) (lf 91262015406088) (lf 1417261) (lf 1417261)) (lf 66527500738601) (lf 119852807651339) (lf 128650914381864)) (node (node (lf 1876169) (lf 114361557975060) (lf 1876169) (lf 1876169)) (lf 2023603) (lf 837764098891808792) (lf 116560447045684))) (node (node (node (lf 14027202705) (lf 1053962171786805338) (lf 14027202705) (lf 14027202705)) (node (lf 14027432137) (lf 999917876343980080) (lf 14027432137) (lf 14027432137)) (lf 3547567) (lf 100066027814940)) (node (node (lf 2214830097) (lf 8486457149184428113996) (lf 2214830097) (lf 2214830097)) (lf 1859683) (lf 3449251) (lf 109963377180712)) (node (node (lf 1441965) (lf 792724797103849480) (lf 1441965) (lf 1441965)) (lf 13355929156955920744490) (lf 125356808634379) (lf 981884785868357676)) (node (node (lf 126457663258823) (lf 8191264180520473935898) (lf 126457663258823) (lf 126457663258823)) (lf 16577781943) (lf 918834389742878744) (lf 954873077803057204))) (node (node (node (lf 10604445847) (lf 1026932877709574220) (lf 10604445847) (lf 10604445847)) (node (lf 1744981) (lf 1071978769453793374) (lf 1744981) (lf 1744981)) (lf 3375445) (lf 8043681221830785957916)) (node (node (lf 55528357437477) (lf 1035944469373567060) (lf 55528357437477) (lf 55528357437477)) (lf 13134604257418583777316) (lf 3506559) (lf 954873077803057192)) (node (node (lf 12550856883) (lf 118761215098888) (lf 12550856883) (lf 12550856883)) (lf 7449960551) (lf 1053958868151468043) (lf 8043681230626878980140)) (node (node (lf 58829979623499) (lf 999890383049900068) (lf 58829979623499) (lf 58829979623499)) (lf 3383707) (lf 8412634115505134338072) (lf 1035944469373550644)))) (node (node (node (node (lf 9740205152083120300038) (lf 116560716283988) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 5436465227) (lf 1071984262045827108) (lf 5436465227) (lf 5436465227)) (lf 3244315) (lf 85767678656540)) (node (node (lf 120409073901723) (lf 125356808798308) (lf 120409073901723) (lf 120409073901723)) (lf 1558297154224275482) (lf 3490145) (lf 1035913683047989276)) (node (node (lf 10920940892388331929608) (lf 8486529214475047567450) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 8781695141208057757862) (lf 900814488306286599) (lf 125351037157416)) (node (node (lf 12550750362) (lf 122060286967820) (lf 12550750362) (lf 12550750362)) (lf 130857454665904) (lf 774702701744554008) (lf 1053936877918928940))) (node (node (node (lf 1187857) (lf 1053954475205410892) (lf 1187857) (lf 1187857)) (node (lf 14966972615) (lf 1071975469710950438) (lf 14966972615) (lf 14966972615)) (lf 3522861) (lf 900805692213329948)) (node (node (lf 1286298) (lf 109959216545864) (lf 1286298) (lf 1286298)) (lf 6376087639) (lf 3178861) (lf 981879282806915112)) (node (node (lf 59926672416805) (lf 747685501624123400) (lf 59926672416805) (lf 59926672416805)) (lf 13282196222757233557544) (lf 12483739659) (lf 954857684640104492)) (node (node (lf 1876181) (lf 999910174259494932) (lf 1876181) (lf 1876181)) (lf 135255098540210) (lf 774702706844860440) (lf 126456051843124))) (node (node (node (lf 1812127763) (lf 125356540362852) (lf 1812127763) (lf 1812127763)) (node (lf 1728595) (lf 118760544862278) (lf 1728595) (lf 1728595)) (lf 3260743) (lf 1053942378832674844)) (node (node (lf 88521357631641) (lf 1026932871938097228) (lf 88521357631641) (lf 88521357631641)) (lf 7181492323) (lf 3187075) (lf 125356540198952)) (node (node (lf 16040452267) (lf 999890383049900040) (lf 16040452267) (lf 16040452267)) (lf 130857656139978) (lf 1026930672914726919) (lf 900822191598796844)) (node (node (lf 44535120453641) (lf 828753601639006240) (lf 44535120453641) (lf 44535120453641)) (lf 206716307144808) (lf 900822190256619544) (lf 1053952271081603124))) (node (node (node (lf 13745439023113) (lf 116560715497556) (lf 13745439023113) (lf 13745439023113)) (node (lf 14564368595) (lf 1044953874094161990) (lf 14564368595) (lf 14564368595)) (lf 3490133) (lf 900805695434719260)) (node (node (lf 1324080283297005574) (lf 8634058127770183745620) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 61029942616103) (lf 774704900767711239) (lf 1035937872303685672)) (node (node (lf 11363716796102272647188) (lf 130856380121096) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 16040943847) (lf 1026940568519524363) (lf 900814491527741484)) (node (node (lf 129207314784459) (lf 101166881308708) (lf 129207314784459) (lf 129207314784459)) (lf 3178765) (lf 8412670144302153367576) (lf 125351037157428)))) (node (node (node (node (lf 614411) (lf 126456320933990) (lf 614411) (lf 614411)) (node (lf 5302214727) (lf 891813892429758502) (lf 5302214727) (lf 5302214727)) (lf 3440925) (lf 774704901304713244)) (node (node (lf 1286173) (lf 918844280918343752) (lf 1286173) (lf 1286173)) (lf 122610245001371) (lf 3424613) (lf 8634058096983858167836)) (node (node (lf 102816082665643) (lf 1053962167626055770) (lf 102816082665643) (lf 102816082665643)) (lf 1908841) (lf 981879282806915083) (lf 1026940568519524392)) (node (node (lf 21475229728) (lf 101165807435796) (lf 21475229728) (lf 21475229728)) (lf 974931) (lf 918817891967893528) (lf 981879284820557868))) (node (node (node (lf 5435957261) (lf 1026937275487649876) (lf 5435957261) (lf 5435957261)) (node (lf 1712209) (lf 999900283755282474) (lf 1712209) (lf 1712209)) (lf 3424565) (lf 1026906483658752028)) (node (node (lf 14966595743) (lf 8486529204579442917448) (lf 14966595743) (lf 14966595743)) (lf 122610177917086) (lf 3482023) (lf 12214239272)) (node (node (lf 11068532859376786292772) (lf 91262015537160) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 128108541542600) (lf 12214517771) (lf 1035922479140732972)) (node (node (lf 56630687899719) (lf 118759605059606) (lf 56630687899719) (lf 56630687899719)) (lf 958517) (lf 918817891967991832) (lf 112162668904500))) (node (node (node (lf 46732801155093) (lf 954873084648259656) (lf 46732801155093) (lf 46732801155093)) (node (lf 5704933395) (lf 118760813297738) (lf 5704933395) (lf 5704933395)) (lf 3457353) (lf 954865386053599260)) (node (node (lf 88521290481808) (lf 8634058123372137234508) (lf 88521290481808) (lf 88521290481808)) (lf 15772475619) (lf 3416479) (lf 112162668904488)) (node (node (lf 3288670225) (lf 118759067353096) (lf 3288670225) (lf 3288670225)) (lf 7315742821) (lf 954875276826345483) (lf 981886984891613228)) (node (node (lf 1477237857281687560) (lf 8191246169420499304480) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 909407) (lf 1026922979823222808) (lf 981896874993221684))) (node (node (node (lf 119307817394327) (lf 1053958873520357460) (lf 119307817394327) (lf 119307817394327)) (node (lf 12618104422856248672278) (lf 999917878491463760) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3424599) (lf 8412634117704157593628)) (node (node (lf 15436529831) (lf 8634112170965712289876) (lf 15436529831) (lf 15436529831)) (lf 108203214755541699262988326) (lf 954848888546885643) (lf 112155958018088)) (node (node (lf 100617327796375) (lf 14495678476) (lf 100617327796375) (lf 100617327796375)) (lf 16040911023) (lf 119854821228555) (lf 8412634126500250615852)) (node (node (lf 128657491853515) (lf 14497021988) (lf 128657491853515) (lf 128657491853515)) (lf 3162383) (lf 1026904284635775000) (lf 1026940568519524404))))) (node (node (node (node (node (lf 73735) (lf 1053967664244621364) (lf 73735) (lf 73735)) (node (lf 59928820162573) (lf 1044943972181000228) (lf 59928820162573) (lf 59928820162573)) (lf 3326223) (lf 1053925883742339096)) (node (node (lf 972878685320454294) (lf 128655343566934) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 14564360344) (lf 8781695128555888640080) (lf 14564360344) (lf 14564360344)) (lf 3473755) (lf 8043735265026314502172)) (node (node (lf 26940786663433) (lf 119854821228630) (lf 26940786663433) (lf 26940786663433)) (lf 131407143526567) (lf 3489988619) (lf 116554004594728)) (node (node (lf 1107986125593821334) (lf 999892582073188364) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1958097) (lf 128650914381835) (lf 8412670155297269645356))) (node (node (node (lf 1216014781417340934) (lf 1035937877672640584) (lf 1216014781417340934) (lf 1216014781417340934)) (node (lf 7449862223) (lf 1044936279760633894) (lf 7449862223) (lf 7449862223)) (lf 3309863) (lf 774704903586414620)) (node (node (lf 1279039888305635348) (lf 8486457146985404858440) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 120410617757850) (lf 3457383) (lf 8634112140179386712092)) (node (node (lf 128654538801323) (lf 114357061681164) (lf 128654538801323) (lf 128654538801323)) (lf 66527500754985) (lf 109955995041799) (lf 125352379449384)) (node (node (lf 1679561) (lf 792724797103849492) (lf 1679561) (lf 1679561)) (lf 13651122103079349665842) (lf 1053925882802274328) (lf 1053936878858616876))) (node (node (node (lf 5436219409) (lf 128655075131478) (lf 5436219409) (lf 5436219409)) (node (lf 12396576851988690042896) (lf 118759605272624) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3440961) (lf 900819991501799452)) (node (node (lf 1318945) (lf 954875276960628812) (lf 1318945) (lf 1318945)) (lf 193520355377184) (lf 3375481) (lf 125351036878888)) (node (node (lf 11812577450) (lf 122052099211272) (lf 11812577450) (lf 11812577450)) (lf 13355938164705535475786) (lf 116560715481099) (lf 918834391085056044)) (node (node (lf 13826064583) (lf 828753601236353050) (lf 13826064583) (lf 13826064583)) (lf 974951) (lf 83570937200664) (lf 128655343566900))) (node (node (node (lf 10256777027746147745798) (lf 954875283671515212) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 6107586579) (lf 127557845844072) (lf 6107586579) (lf 6107586579)) (lf 3490125) (lf 1053944577855930396)) (node (node (lf 29139809902627) (lf 1053954471044661324) (lf 29139809902627) (lf 29139809902627)) (lf 107598678076773038304280612) (lf 3359103) (lf 128655343566888)) (node (node (lf 1466419) (lf 122058139484168) (lf 1466419) (lf 1466419)) (lf 7315497005) (lf 112158239719435) (lf 7527172396562072010796)) (node (node (lf 14564335817) (lf 101166210138148) (lf 14564335817) (lf 14564335817)) (lf 3318163) (lf 8412616101106624823320) (lf 116554004594740)))) (node (node (node (node (lf 40134926082057) (lf 128650914381876) (lf 40134926082057) (lf 40134926082057)) (node (lf 1495254455284244492) (lf 127557845188644) (lf 1495254455284244492) (lf 1495254455284244492)) (lf 3227927) (lf 900805692213231644)) (node (node (lf 102815008792731) (lf 119859250659418) (lf 102815008792731) (lf 102815008792731)) (lf 1794139) (lf 3375457) (lf 954848890963263516)) (node (node (lf 57727649128485) (lf 1053968763756265558) (lf 57727649128485) (lf 57727649128485)) (lf 135805189808295) (lf 8053391371) (lf 1053958868151468072)) (node (node (lf 1515672) (lf 999910174259494924) (lf 1515672) (lf 1515672)) (lf 1908913) (lf 8412417942723020161048) (lf 981879282807259180))) (node (node (node (lf 1695903) (lf 112162400550988) (lf 1695903) (lf 1695903)) (node (lf 13893198023) (lf 8560226090190170095654) (lf 13893198023) (lf 13893198023)) (lf 3309867) (lf 8633850931400998748188)) (node (node (lf 10738704538) (lf 1026930672914841672) (lf 10738704538) (lf 10738704538)) (lf 778331) (lf 3391851) (lf 900814488306286632)) (node (node (lf 26941055131685) (lf 96760244633608) (lf 26941055131685) (lf 26941055131685)) (lf 57731139051561) (lf 125351036878855) (lf 102266124533804)) (node (node (lf 15369674957) (lf 14497021972) (lf 15369674957) (lf 15369674957)) (lf 1859795) (lf 7379472332187444281368) (lf 12214517812))) (node (node (node (lf 114361021759633) (lf 119858982223962) (lf 114361021759633) (lf 114361021759633)) (node (lf 14027432081) (lf 1044953872617766960) (lf 14027432081) (lf 14027432081)) (lf 3457347) (lf 981884784794615836)) (node (node (lf 270365) (lf 8634031101774372962380) (lf 270365) (lf 270365)) (lf 6913040483) (lf 3473785) (lf 112162400469032)) (node (node (lf 11879702699) (lf 101166210138120) (lf 11879702699) (lf 11879702699)) (lf 13355938164155175485482) (lf 126456320278539) (lf 1026920782142144556)) (node (node (lf 15436726471) (lf 8191291202118238208026) (lf 15436726471) (lf 15436726471)) (lf 1693419988264583272) (lf 1026920780799967256) (lf 109956934729780))) (node (node (node (lf 12215107735) (lf 1035940076964331596) (lf 12215107735) (lf 12215107735)) (node (lf 186924762046546) (lf 1071984267011932264) (lf 186924762046546) (lf 186924762046546)) (lf 3391829) (lf 8412616103305648078876)) (node (node (lf 55528894308389) (lf 1053958868151484500) (lf 55528894308389) (lf 55528894308389)) (lf 15571132642) (lf 83565568262155) (lf 109956934729768)) (node (node (lf 12483739827) (lf 1044949469739221000) (lf 12483739827) (lf 12483739827)) (lf 7449960527) (lf 116556286296071) (lf 8412616112101741101100)) (node (node (lf 99740291179273090748661770) (lf 1044926379994693668) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3178761) (lf 8486421091800106762264) (lf 1053958868151468084)))) (node (node (node (node (lf 106507) (lf 12483739734) (lf 106507) (lf 106507)) (node (lf 5436465223) (lf 828759099599880230) (lf 5436465223) (lf 5436465223)) (lf 3277083) (lf 981870486713860124)) (node (node (lf 102265185861787) (lf 126456320426086) (lf 102265185861787) (lf 102265185861787)) (lf 1558297154224209946) (lf 3514795) (lf 1053928081825906716)) (node (node (lf 1400875) (lf 8634103167064992415834) (lf 1400875) (lf 1400875)) (lf 9076843046387410583718) (lf 918828887084204043) (lf 126450683002920)) (node (node (lf 102816283967642) (lf 127557845188620) (lf 102816283967642) (lf 102816283967642)) (lf 958563) (lf 83566373699608) (lf 94566053756972))) (node (node (node (lf 1140957193) (lf 112162400829516) (lf 1140957193) (lf 1140957193)) (node (lf 16040714439) (lf 8560289140584953397286) (lf 16040714439) (lf 16040714439)) (lf 3178801) (lf 918820090991247388)) (node (node (lf 1310877) (lf 8412697192288196706376) (lf 1310877) (lf 1310877)) (lf 14967062734) (lf 3195245) (lf 1026915279751708712)) (node (node (lf 59926672416781) (lf 101165807435784) (lf 59926672416781) (lf 59926672416781)) (lf 15638257893) (lf 109963377180679) (lf 94563771777068)) (node (node (lf 125358554317000) (lf 999913472794427412) (lf 125358554317000) (lf 125358554317000)) (lf 991349) (lf 100065759100952) (lf 128655075131444))) (node (node (node (lf 29139004465171) (lf 126456051990630) (lf 29139004465171) (lf 29139004465171)) (node (lf 5839167571) (lf 999907981276201030) (lf 5839167571) (lf 5839167571)) (lf 3293511) (lf 100066028093468)) (node (node (lf 88521223381137) (lf 1053954470104973388) (lf 88521223381137) (lf 88521223381137)) (lf 6913024067) (lf 3219847) (lf 126456051843112)) (node (node (lf 16040452263) (lf 1044926379994693640) (lf 16040452263) (lf 16040452263)) (lf 130857656139946) (lf 1026930672914726923) (lf 918836590108311596)) (node (node (lf 57729259986953) (lf 8560036935707285307424) (lf 57729259986953) (lf 57729259986953)) (lf 958573) (lf 918836588766134296) (lf 109959216431156))) (node (node (node (lf 18143619768329) (lf 981901279482298452) (lf 18143619768329) (lf 18143619768329)) (node (lf 14497259730) (lf 8191291228506517274698) (lf 14497259730) (lf 14497259730)) (lf 3539285) (lf 7822338307344378200092)) (node (node (lf 127005875364007) (lf 981901275053113428) (lf 127005875364007) (lf 127005875364007)) (lf 57731273252903) (lf 774704900767711243) (lf 1053952271081603112)) (node (node (lf 1387172460461588500) (lf 1044957166320730120) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 16040943823) (lf 1035947767908483083) (lf 7822338316140471222316)) (node (node (lf 129207314800843) (lf 118759067353124) (lf 129207314800843) (lf 129207314800843)) (lf 3195149) (lf 8486457120597125791768) (lf 126450683002932)))) (node (node (node (node (lf 42334217805837) (lf 12483739768) (lf 42334217805837) (lf 42334217805837)) (node (lf 6375989323) (lf 909828290939273254) (lf 6375989323) (lf 6375989323)) (lf 3473693) (lf 819749700650762268)) (node (node (lf 18143888236565) (lf 8412634141893413404744) (lf 18143888236565) (lf 18143888236565)) (lf 120410684874907) (lf 3457381) (lf 981870488727535644)) (node (node (lf 129204361732267) (lf 1035953266674679908) (lf 129204361732267) (lf 129204361732267)) (lf 66527500755045) (lf 1026915279751708679) (lf 1053962166686400552)) (node (node (lf 5033746499) (lf 118757993480212) (lf 5033746499) (lf 5033746499)) (lf 974899) (lf 954846689523728408) (lf 8486529189186280128556))) (node (node (node (lf 2214731785) (lf 1035944474742407252) (lf 2214731785) (lf 2214731785)) (node (lf 5436465225) (lf 8191291210914331230250) (lf 5436465225) (lf 5436465225)) (lf 3473717) (lf 1035913683047710748)) (node (node (lf 10671579287) (lf 8634103157169387765832) (lf 10671579287) (lf 10671579287)) (lf 14966964382) (lf 3359091) (lf 12482674728)) (node (node (lf 11068532859376786292748) (lf 96760244764680) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 1925227) (lf 128655075131399) (lf 1053936877918650412)) (node (node (lf 56630687883331) (lf 8191246163922941165590) (lf 56630687883331) (lf 56630687883331)) (lf 2023543) (lf 954846689523826712) (lf 116560715481140))) (node (node (node (lf 46732801187861) (lf 109963645730888) (lf 46732801187861) (lf 46732801187861)) (node (lf 6107619411) (lf 999910180299456586) (lf 6107619411) (lf 6107619411)) (lf 3490121) (lf 102265051070492)) (node (node (lf 88521156264080) (lf 981896877006602316) (lf 88521156264080) (lf 88521156264080)) (lf 1876069) (lf 3441021) (lf 116560715481128)) (node (node (lf 1369121227708629008) (lf 1044931877552914440) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 7315742797) (lf 981896874993221643) (lf 1026922981165400108)) (node (node (lf 12101532530700077023240) (lf 8191291205416773091360) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 210014640652382) (lf 1053944577587494936) (lf 1026932871938015284))) (node (node (node (lf 119309428007063) (lf 116560715776084) (lf 119309428007063) (lf 119309428007063)) (node (lf 12618104419007622332438) (lf 1044953874765250640) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3490135) (lf 8486421093999130017820)) (node (node (lf 126456052433063) (lf 1035944470581657684) (lf 126456052433063) (lf 126456052433063)) (lf 128108608643271) (lf 981870486713761803) (lf 1026932871938015272)) (node (node (lf 828762948696850582) (lf 118757590777868) (lf 828762948696850582) (lf 828762948696850582)) (lf 131407411994831) (lf 125352379449355) (lf 8633995055385167888428)) (node (node (lf 128657491869899) (lf 122058139484196) (lf 128657491869899) (lf 128657491869899)) (lf 3211535) (lf 83570937479192) (lf 1035947767908483124))))) (node (node (node (node (node (lf 188423) (lf 125352379449396) (lf 188423) (lf 188423)) (node (lf 1495254455284244554) (lf 118761215098916) (lf 1495254455284244554) (lf 1495254455284244554)) (lf 3178773) (lf 774704900767809564)) (node (node (lf 1269787) (lf 12483231830) (lf 1269787) (lf 1269787)) (node (lf 119311240331416) (lf 1044957173837004894) (lf 119311240331416) (lf 119311240331416)) (lf 3490139) (lf 8412670146501176623132)) (node (node (lf 57727649128487) (lf 1035953265466703958) (lf 57727649128487) (lf 57727649128487)) (lf 127008828350631) (lf 12482576395) (lf 981901273039798312)) (node (node (lf 1515702) (lf 14497021964) (lf 1515702) (lf 1515702)) (lf 1958065) (lf 702645107438092312) (lf 8486457131592242069548))) (node (node (node (lf 1302673) (lf 1053952276182155336) (lf 1302673) (lf 1302673)) (node (lf 14027448523) (lf 1071957877524906022) (lf 14027448523) (lf 14027448523)) (lf 3457321) (lf 8043555121041219354652)) (node (node (lf 1279039888305635340) (lf 8634031099575349706824) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 999919527894007962) (lf 3228009) (lf 1035913684256079900)) (node (node (lf 128655344107691) (lf 122052099014664) (lf 128655344107691) (lf 128655344107691)) (lf 57731273269289) (lf 116553870114827) (lf 1053968763756265512)) (node (node (lf 15369674953) (lf 101166210138132) (lf 15369674953) (lf 15369674953)) (lf 2023651) (lf 83570937102360) (lf 109963377180724))) (node (node (node (lf 11879587985) (lf 12214796374) (lf 11879587985) (lf 11879587985)) (node (lf 14027448525) (lf 999900284157935664) (lf 14027448525) (lf 14027448525)) (lf 3506497) (lf 918834390011314204)) (node (node (lf 2214830105) (lf 8043735291414593568844) (lf 2214830105) (lf 2214830105)) (lf 193520355377184) (lf 3408249) (lf 128649974415400)) (node (node (lf 11812577450) (lf 127550328438792) (lf 11812577450) (lf 11812577450)) (lf 13355938164705535475754) (lf 119859250413579) (lf 954863188104085548)) (node (node (lf 126457663258823) (lf 8191120065332397817882) (lf 126457663258823) (lf 126457663258823)) (lf 974935) (lf 102266796441624) (lf 12483231796))) (node (node (node (lf 10256777027746147745798) (lf 112162668986444) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 14698586323) (lf 130856380727406) (lf 14698586323) (lf 14698586323)) (lf 3178833) (lf 102265051349020)) (node (node (lf 55528357404707) (lf 981901273039814740) (lf 55528357404707) (lf 55528357404707)) (lf 13134604255219359170596) (lf 3383707) (lf 12483231784)) (node (node (lf 3557187619) (lf 127555697704968) (lf 3557187619) (lf 3557187619)) (lf 13429720636300764741676) (lf 981901273039798279) (lf 7822320301741961707564)) (node (node (lf 1044953874766045382) (lf 936839987327189028) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 3350935) (lf 8633977029991542095896) (lf 981901273039798324)))) (node (node (node (node (lf 9740061028098951421958) (lf 109963646517320) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 14027432139) (lf 130856380121124) (lf 14027432139) (lf 14027432139)) (lf 3277079) (lf 918820090991149084)) (node (node (lf 120407194837147) (lf 1035953271103864932) (lf 120407194837147) (lf 120407194837147)) (lf 50033349713947) (lf 3408225) (lf 981870486714236956)) (node (node (lf 57727112224777) (lf 126451891093590) (lf 57727112224777) (lf 57727112224777)) (lf 9076870068535266394310) (lf 94561490010123) (lf 116556286296104)) (node (node (lf 12550815914) (lf 1044946171204288524) (lf 12550815914) (lf 12550815914)) (lf 15638077617) (lf 8486204919017992585240) (lf 1026915279752052780))) (node (node (node (lf 1695919) (lf 981896881167351884) (lf 1695919) (lf 1695919)) (node (lf 14966972619) (lf 999917875672891430) (lf 14966972619) (lf 14966972619)) (lf 3391789) (lf 774704905868115996)) (node (node (lf 10738704538) (lf 1035937872303800392) (lf 10738704538) (lf 10738704538)) (lf 778327) (lf 3441003) (lf 918828887084204072)) (node (node (lf 24741897609229) (lf 891795194289242120) (lf 24741897609229) (lf 24741897609229)) (lf 66527500509225) (lf 125351036878859) (lf 900814488306352172)) (node (node (lf 1745101) (lf 122058139484180) (lf 1745101) (lf 1745101)) (lf 1859763) (lf 7527046284777389129752) (lf 119858981978164))) (node (node (node (lf 1543675923) (lf 1035953270835429476) (lf 1543675923) (lf 1543675923)) (node (lf 14027399313) (lf 1071975470382039088) (lf 14027399313) (lf 14027399313)) (lf 3162439) (lf 1026920781068402716)) (node (node (lf 270361) (lf 954875279242330188) (lf 270361) (lf 270361)) (lf 7181475939) (lf 3506553) (lf 116560447045672)) (node (node (lf 11879702695) (lf 936839987327189000) (lf 11879702695) (lf 11879702695)) (lf 131407411765419) (lf 128655343566859) (lf 1053942379906416684)) (node (node (lf 1646665) (lf 747685501624156192) (lf 1646665) (lf 1646665)) (lf 1693419988264583272) (lf 1035927980054724632) (lf 981894675969933364))) (node (node (node (lf 1253401) (lf 1053954475473846348) (lf 1253401) (lf 1253401)) (node (lf 1531287650685304852) (lf 972891882009526342) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3424597) (lf 8486403079600620503068)) (node (node (lf 55528894341157) (lf 116556286312532) (lf 55528894341157) (lf 55528894341157)) (lf 1892455) (lf 900803493189844999) (lf 981894675969933352)) (node (node (lf 1387172460461703204) (lf 122060286967816) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 7449927759) (lf 128649974693899) (lf 8486403088396713525292)) (node (node (lf 120410416455883) (lf 1071947978161569828) (lf 120410416455883) (lf 120410416455883)) (lf 3227913) (lf 8633995044390051610648) (lf 116556286296116)))) (node (node (node (node (lf 221195) (lf 119859251167322) (lf 221195) (lf 221195)) (node (lf 6376005711) (lf 972874287675736102) (lf 6376005711) (lf 6376005711)) (lf 3375389) (lf 1026906483658653724)) (node (node (lf 119857371906203) (lf 128655343681642) (lf 119857371906203) (lf 119857371906203)) (lf 1558295504352788506) (lf 3539297) (lf 85769960734748)) (node (node (lf 1342096881098178570) (lf 1026940569861783642) (lf 1342096881098178570) (lf 1342096881098178570)) (lf 9076870068535266164902) (lf 954857684640038919) (lf 128649974693928)) (node (node (lf 102816283967642) (lf 130856380121100) (lf 102816283967642) (lf 102816283967642)) (lf 958547) (lf 100065759002648) (lf 8412697176895033917484))) (node (node (node (lf 2214731789) (lf 116560447062100) (lf 2214731789) (lf 2214731789)) (node (lf 16040845519) (lf 8781695105466144456742) (lf 16040845519) (lf 16040845519)) (lf 3244337) (lf 954848888547082268)) (node (node (lf 10805829787) (lf 8634058121173113978952) (lf 10805829787) (lf 10805829787)) (lf 122610177917086) (lf 3285391) (lf 1035922479140667432)) (node (node (lf 59926403915789) (lf 999887084514967560) (lf 59926403915789) (lf 59926403915789)) (lf 15638257865) (lf 109963377180683) (lf 981879282806980652)) (node (node (lf 1630279) (lf 122060286967828) (lf 1630279) (lf 1630279)) (lf 958565) (lf 102264782356504) (lf 12214796340))) (node (node (node (lf 29139004497941) (lf 128655075246186) (lf 29139004497941) (lf 29139004497941)) (node (lf 6107603027) (lf 1044943977549987910) (lf 6107603027) (lf 6107603027)) (lf 3342663) (lf 900822190525055004)) (node (node (lf 88521290514584) (lf 112158239801420) (lf 88521290514584) (lf 88521290514584)) (lf 15504023779) (lf 3375485) (lf 128655075131432)) (node (node (lf 1450033) (lf 1071947978161569800) (lf 1450033) (lf 1450033)) (lf 130857655943338) (lf 1053952271081603079) (lf 954865387127341100)) (node (node (lf 57729796874249) (lf 118759605141536) (lf 57729796874249) (lf 57729796874249)) (lf 25502318700) (lf 102264782635032) (lf 954875276826345524))) (node (node (node (lf 18143619751945) (lf 1026937275756085332) (lf 18143619751945) (lf 18143619751945)) (node (lf 52232641372183) (lf 999917878088810570) (lf 52232641372183) (lf 52232641372183)) (lf 3359063) (lf 918820091662532636)) (node (node (lf 12215238823) (lf 8634103163766457532500) (lf 12215238823) (lf 12215238823)) (lf 61029808136231) (lf 85765396856843) (lf 109959216431144)) (node (node (lf 101717107957927) (lf 1071978764487606280) (lf 101717107957927) (lf 101717107957927)) (lf 16040943791) (lf 1053962166686400523) (lf 918828887755554860)) (node (node (lf 119860593524939) (lf 1044931877552914468) (lf 119860593524939) (lf 119860593524939)) (lf 3244301) (lf 954846691940007960) (lf 128649974693940)))) (node (node (node (node (lf 9887652997286160605194) (lf 954873084379824200) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7449731147) (lf 936849888703545382) (lf 7449731147) (lf 7449731147)) (lf 3490077) (lf 7379472334386467536924)) (node (node (lf 18143888236557) (lf 8633995070778330677320) (lf 18143888236557) (lf 18143888236557)) (lf 122060489244874) (lf 3506533) (lf 8486529180390187106332)) (node (node (lf 129205167038635) (lf 1053967665184194660) (lf 129205167038635) (lf 129205167038635)) (lf 57731273498697) (lf 1026915279751708683) (lf 119854821228584)) (node (node (lf 11880144581317376917571) (lf 91262015537172) (lf 11880144581317376917571) (lf 11880144581317376917571)) (lf 811091) (lf 83568655400984) (lf 8634103141776224976940))) (node (node (node (lf 3288473609) (lf 1053958873251922004) (lf 3288473609) (lf 3288473609)) (node (lf 5436448841) (lf 999917875941326890) (lf 5436448841) (lf 5436448841)) (lf 3522869) (lf 1053928081825628188)) (node (node (lf 14966579355) (lf 1026930674257133640) (lf 14966579355) (lf 14966579355)) (lf 6376005665) (lf 3391859) (lf 109955995041832)) (node (node (lf 11068532857727317475340) (lf 12348325896) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 61030211084363) (lf 12214796299) (lf 94566053478444)) (node (node (lf 98530627489893313900199942) (lf 8191291199919214952470) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 991351) (lf 83568655499288) (lf 12482953268))) (node (node (node (lf 10182981046451145187346) (lf 1026930678686318664) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 5839151171) (lf 118761215950928) (lf 5839151171) (lf 5839151171)) (lf 3293515) (lf 981886983817871388)) (node (node (lf 2617548835) (lf 8634103159368411021388) (lf 2617548835) (lf 2617548835)) (lf 59930162520101) (lf 3473789) (lf 12482953256)) (node (node (lf 11879702701) (lf 108863999754248) (lf 11879702701) (lf 11879702701)) (lf 7315742765) (lf 1026932871938015243) (lf 1035930180420157484)) (node (node (lf 14027399367) (lf 8560289137286418513952) (lf 14027399367) (lf 14027399367)) (lf 3187075) (lf 102264782913560) (lf 1035940071326974004))) (node (node (node (lf 119309428072601) (lf 119859250413654) (lf 119309428072601) (lf 119309428072601)) (node (lf 12618104422856248573974) (lf 1071975472529522768) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3359067) (lf 8633995046589074866204)) (node (node (lf 26940786663461) (lf 1053958869091172436) (lf 26940786663461) (lf 26940786663461)) (lf 128108608643239) (lf 1035913683047514123) (lf 1035940071326973992)) (node (node (lf 1107986675685277862) (lf 118757993480204) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1958121) (lf 126451891093511) (lf 918828890037256236)) (node (node (lf 1679437) (lf 127555697704996) (lf 1679437) (lf 1679437)) (lf 3244303) (lf 8412697165899917639704) (lf 1053962166686400564))))))
set_option maxRecDepth 524288 in
private def p19644 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa425a5c25704dd2d260f5834a968f09bc0b8843f08e92d1613382a49687113424e82e2968312ac1a34071843601c2568cad1068d2a8e12b82ad15452cfe1568292967b2bcc2184b3b963e09b24bfc0a112fd2ce60a880f8966f0e641cf8278826f0eec21c84a7026e05d259ac4811667123c1614b318036087422543f795320f321f7c2cf05d109161f78244803f0fdc00f4b2f892612d208bc04104260196003806481c303840978116965b0f2c1d9406d817a01b2595c22d038d2ca61a38b27822a063a592c39907b92c8e0b5818e964309541374581892613aa27fc4ff0b0102a621080a8963f11cc25a4b1d855a0b0a58dc26704e913fe27f84c715e1138e1ad84e289ff120427f801700362bea58cc3b5094d15d6236849905c615361cf826c89ff15d420c854d162e137427f4b17812202ca58ac2d905d90d2626b84a906912c4e15782c296231134255834a961f0eb41764b0d81222c2e0f982a49613047c0ca4b0795f209ba582c2d906a52c0e0f9829e9603107c25a4aff81220a8257ecab507a12bee156829495f311cc57bc4cf07a12bd612b848315e711bc1374af1877e0f42577c23b05812bb6133829e881b057c2064aeb80ba02a2568c4ab0899263e08f835489cf047c0c744e38036006426544e1897a12ba26fcadd07a1137600b801509b7033405344d995c2135624184d3897a0f42265c2cf06950fee12b829687e707840e24071833a07540e083fb002500de0038037099601c420583f28997028c00f44c385b60d4a14cc299012d0c2611582bc86070c0c18483b28803006420044c1871e263a211c0df15a2108c079402187ee008225fc2cd05d112ee1ba8030845308a412844b987f2007a0e5c235039512ce55582e8830712d424982c082fb05f41d58182880b005420243e784360f9a009c0050025003e002800e8023001400842e7876e0b9a174c3b705d1022600b808881e700240794023802a008a045c0170115070600581c0803f005400f41ed803607b20dfc00b037d019e0038066804300540104173877605ca0b8c3bb02e105d61dd817484e30ee4138426f877209ba0b7c3bb02dd09b61dc826c85d70edc17542e3876e0b8a172c3b705c912c626584c08947132c251447b899611ea22cc4cb08b1126e265849a894f136c259446189b61182217c4db085d106626d84188007130c00144958986129a204c4c30811112e26984be8893112c224443f889610fa219c44b086510862258420892712542494487892a121a23ec49508f911ce24a847288cb1254232445d892a117220fc495083d067e25d819e895712ec25844a589761292231c4bb08c5116e25d845a893b12ec24e44a989ce12aa250c4e70941110622084a88917122c25c43e389aa0f8a1ebc4e307ad12d627083d6896713641eb444d89be0f5a218c4dd07ad0d9e259836687c712d41b3419f889a067a001c3e30005018e0038062882b12ec21841198032022420a8118885702ec15e441588561052574c2af0f191046269841088d3005401c8131003d01c6027807100c510a605f8468880310a408c428f851e115a012c40100492b9e12e8aa288d3012c1158030880b101401143fb889e0fb21efc02507be0fea1f3c00500360f9c2344903855e240a206c16100610196012840d00c92b96437836b10d911a61098005033a074c0e043ef87de11a225fc3fb00490e9626d84bf07492b460028101001d10de1f7843687c3000c0128ad107c11016202802487fb0ff40124ae395be066a1fbc3ef07ed2b8612e82ab0525045e00c8116953b0ed454e44b782b2066a215c4b7085510b611481c487f310b424583f895bf12f422243cf879e2b761eb84c709b61362213c4bb084d0fa61f4847295b72ad41614a9d877e0f3a240c4db0901132615987f6897b132c264440388060092236c4db08d910a60128ad108510fbe26183ee87eb13541fa4435886a057222bc3a507ae2a7425e440587f6134c1f943e788ae00941f3840487ff0ffc01244518986114256cc05315af2b5c012440d881a130c1ff4ad78802103c0314ad586d61cea205c4d308152b4e0078ac9804a2b241f64425896e1052211c4250845113e269844e95a313541fe4acf804e058a566c40b084b134c1f643e587ca1092565c4e9095b136c2564435804a10d4564c4d307f5139654983cc87d713941f584d789ae0f5a1f4c3e9099d032606482c288cf0f0419183cc8873136c21c43df87be119c1224ac780920362562c3c9037609e2554c3d7058a2aa426c4ac3858211b4554c4db091d10ee0b883d7155210ea1e8c3b507a1130626083a49583106c237c4cb08dd11fe23f84e7082d11ae2358abf89ce11fa23bc4e708ed2af609281929577132c21d4ab982a2049255bc2c1156b1324265849095670ee412a826c956308b40fe4aaf8df2233c19588c892d725ac0e88968881f12dc2074aad876e0bac555c3d709362aa626584dc954f08b40e24aa5845e07f215bc0bb056d037615682c481af037401380d6857308b40fb42b5857200b415a4aa383d60d74550c291153f0f5c23f8a9d89ce135a54dc3b5079e0b9454cc4c70933136c24c4a9782762a561eb84310976137a549c4c51523139c2724a8f876a0f0c1e843d3876a0cbc1e94a8d85562a2e12e8290951308fc54443cd876a0f32544c1bb03b1) (ReplayFast.packedGroup 6 0x299a2c0c5810581163606780cd0b192ad61618ab5079930ce1618c31855e2402612c097005a07f2610c3b5076e201a60bc3d1098e133c26884190926112426d82c90586066c10b80450809304e1e184de967b0ee459e4a6b94d6066a5ddcc1315390f4e1e9834c926f0e340a5487b90f624dc5dd81150362305c6128c2d184130be57183d0985b0efc0f482ad07a2131c267848109262bec615c2c3010e03140584c21877607a46108bd111f1132e1ad84ca984b06c408a8c25077e0f44268814b089230a60ab8c1d983a066a612c3bb03d22f4448b4c1790f624dc0d881e9182e308447f88f7184a2bec613c0870165309624184bd153a308e195870c9843095c0f482ad16b2120460fc48f0586307606280b4982f06c45dd88f3122a246c1df8c1718370f442638c13087230661d1816e982f03b438e4c1581a600c25ddc1b11775304e5cd84c6977704540f48bd9077226ac5dd44eb890e13ac1ee4bbb8ffe2f443fd4937926e21ec609439797760e541cb834b16d20a5a5ddc4d716222afc5dd4c13825200bc0fe4c11877e303e26a8b8a981b02f404b4c0b87a22f56263843908da2f52604c3a304dd11ae546846b16412de65bc8a9c95e72c44218839f15e530161dd8bd1094e2c4435184c707320f425ffc08717c92f9e043819095eb2bd45c54a9f953e2e2a473c2ad055e239a5f1c2d3162124de43d893718090c5e18b84c69717095c5ac4b89855a0dac5f14937848e00b4014814b01b224da4b5c96b171126ae12b8b5908d609b249bcab103d2025c0d881a5126e26ac1dd811b022a07a45ba818717162f4441d4b8b87762f445ff864e9357046c5ba8187107e26ac02e8652926f04545fa8937071a2e2c5f3828312d52e2e5e887d0926f1ffc31f87d3055a03345c58936980f0ab44814c0590f607f2600c04507bd2ffe02e89aa95bf066c56f83cc97f309545ff448d957e123243dc87b135e2fbe094814d02952f6e55a8a9c960f2ad416449af81222ff243dcbdb05420eb45fe89af022a07a43de887b17da0eec5f749af97b62ff415083ad04a6300458389ae869b0b4c1b5834c960f2fb41dc811503d22f445838bf900ba19825fccbf91125300e23d8278960f1a44485805d077e2c1a4d7c11503d22fb41dc89ae98032f6c5fe82a104a61f144428665112e2ffe02e8bf897fb0a845fdc3b103212fe61e18b0697ef0efc1e387f897eb0ed41dc87ee97e702dc0184bf1877e0dac16989c3069913862638a9c87a713841e94bdf877e2a6a5edcbdb17bd2fbe5e8887697db052c5f5c38d05d92fa626383cc97cf0a0c5c44bdd855e1fda4d7cbd10f85054e0a98392935726ac4cd82bf135d2f6e0f78bdd17b52b0602e8be5158209c25f2c0cd01492f8e06689e097c305440944bdf825200ac04a4bdd82c2052a5edc11b012600c25ecc7e90fda2f5e1db8bd186b62f425eac26f17a70e8c0b84bd1859e2c425e7c4e1153902a61dc805d01512f361df84de97972b7454e4bc9900e0d6c4064baf819a2eba5e3c4bd15392f160668b2e978702dc06c41ed843e07b25b3c31d16cd0f9e02083e6882701442094ba386b62d8a15dc0bf05750fbe1ad83ee85ff0bfc5d14299817e0a625e0c15102452efe0928bbd805e07e25ddc39f052d2ee604882a2976f02445dac2a1076206525d9c23702a600c25d8c23307e52ebe1eb8421014d15be00d856f151a15da5d6c0ef027d2eae048860897532a5409e414f82d605fa07ec14f01f9270e27083d092ff0ebc18a48c7918e0d943c1497d92fa25fc4e14a7d87960b5c187496b94fa25aa5c4c97114fb29f45c4460984ce0a82272c3bf09ca0f7200fc035003e003a15dc22f0575181e30386090c3603b4314460981d203ac31d46078c0e185c0778608974f011c06d4ba5823e050a5d1c14f01f10b8e1b082e296cf0f041668b6707992e8612b826c973f11b424782c8973b095c5cd4a9387ba2a4c1e84b2f965e0b225cdc46d04d925f6051809d12f92e6606282c8972f133c062849305912e560cd82c914d7124c2234a3b94d629741a18a3a972709dc0334af78786117613c847d15ed104e050805e8813102420940f386be137a06fc0df01e5076654e845d03b12e4621f817494fb074c0ea8a7c884704042114b8f826210d25c6c09116e52e2e4ee81d313b52e2653781d714e52576263846d04e125564ae895488bb11742674b87859a0b8a18bc43902e90c4e18b83a706252e1655b8a9c9707102c0314b81953a0fa61f48ab296ff0e8c1ce827896fb0efc1ee4b7b83e60d4a15dc29b05752de62638b33887205ba4f3c49908f1256e2368b32887b03fc080895a886f10f40b7415d886e05724aec0ff12b925064f3810912812dde082810113e525b6080896c86a311dc246434f869e0d441874b7582522dce0b5819096e300b4014807b01b52dbe1be82db061d117e02880a1011507b60f683710916117a5b6c00708052dae22684ab06892da625584848be72da42f9858d00b61a1a2f9c05700ba17ca5b4c5c10c7601643f44b67898e12641714b6587820f325b0c36116c12d8e16782e2968f0e6c1ce8b4696c30ca41714b5f86ca00745aec44d08c608325adc1f104212d66156829096af0d8c075815902812d561da84de96a711dc13d4b51965e0b0a21ec49d087902a605483d6969f0b3c1724b4d83d6)) (q (ReplayFast.packedGroup 6 0x1a5a30dc3bf07a2131c2368be30c360d7c55986948c370efc1e884c708da2acc31240f381520f4c4d7864107720efc30d80f30c7d082618d8bcb153a0d7c26886c7089212da054c209015201741e98b3b019a1f4c4ad89109677033402e895b0f291f4e1dc835f07ae12d42108473014a314c137420987a602a439f80cd101a0ee41af8b51055e1fe2054c7df041202a459d8bc70f6a03345df81a30fa6202423384cf09262f741614bc786be19a25dfc2d7079605ac0c8829d07652cee10480a9019a083c1e980a903460a0c3978aa70e6a0abc1618a7114f612440e88bc68a9b0ee459d4209841215345df89af0d512efe104854d07a607a45df8bfd0c8218bc077835b18170ee45c84bbf935e1a8a104c54d07a608245df89af0c5a0d8c3344bbf935e1a82104c54d07a62efc1044bfd976e04545eb4bbf86b619a2104c9af0772082431449c3822a270c2654b91889a12741f748df812206422a6c3d30a9a237c3ef805d0772247c3d28b6581de0d8c5c848df87a615341dc81e911be2d945e8811507720d6c6274b9b81de0fba5b2c05d07721e841af843108de2c8448548df87a61f7c2a6c54d0e7a20141b188de950b03140cd48df87722f34406454d877207a42a6835b16d612d424988cb819a0f6c16146a586522e8a2a6c3b9100e1ce4104c3bf01e502a65df8bb707a602a4104863707761a2c311835f03d2113425583450d12153460286868a9b1a2c232c35f077610c424d82cf01de0b945b2868c84130f4c05482090f1223343f6836511bd08260548bbf07a607a41048c0508ca0eec2a6835f07ae113421084ab068a232c00e8c0a8a9b1dd462a878688cb31343f58bf51769082605483d303d215343f783bb03d230e43c584b508ca0f5c21988f901de2dac61e83690636233c00e8209028219f611d867c8a9b30e4560854c8cfb055c1c9454d876a30e43998b9b0fad02a65df8bb707a602a45fe867d0cfe18b41b2854d0d42301435286a907822f8c354454d86ca03bc1dc84b5086211cc24d854d05d119f61e98bbf176e02a45fe83b903d219f46028a850d021a9c62ac35d17692a165428c5186be2b02542cb1f0c4119f61e98bbf176e02a433e862f03d21a0454286a28cfb2edc33e4bfd877207a431a861b0c7e0d745fe8c05176a18f25fec63f03d218d431d8a8586ba0ee425a843117a2119424d820b025f04bc1f740a9977e0f4c5428bfd0fbe23943d2836501512e465c883d697fb07a45fe4a85977e0f4c5428c51180a0ee40f487df18aa0d7422684ab01520d143d14c558efe238c1af8bb5889a12ac1a240a9803a02a40438bb498a32a145df83d318a1314e1298087054131461dc8c39189f0f5c210805d17fe2ed261cc35b18712a161e98c4d0772313c25a846503d2311c5424c4f989a0ee425a8493189d0d16169836b0689313e06682c3055e1cd2626c35f06ba1cc2623c01d0415310e00e873e98172ed404384da91bf302c476479f805e2af23bec79f06c60d843be479f8f3e0d9446f4c3986be0d743bd413f86ca007454a813e977f0f4c5df4bfd87721cf43f08b9f86ca2e6e00e84b508ca082a5b2c32b0c212c7e1ae8ac0960f0c745b24af386ba0d6c3ee4ac1877e2f8a542c0cd09260b0c15787d895030d8433443d387a605224aec087032522661ae835b11c119f6257866885c70b8c54c8a9c895f0d741ad867a87a730e458f83d3022a2c5c60284af11fe233434588fb019a06ac453823f160e119a257c1e90cfa0eec25788cf173623f2257c3bb03d212bc1ae8b1107322d52257c1e911960d340d584af113212f4233467d97ea1f5c5cd87ea87a72c7c61c8b1707a619f44ae88e50d5201740d580cd118608fc5cf827092bb30e458f83d30cfa2c5c60287df0cfe1a940d5867102960c8c11f838d07220e1c54283db15011f7e02e83bf12ba0f4233ecb17101a0efc3f0863f07722ff4043860f819a137c1e884c7099e106424984db040a0b221e9cb1f18721f7c1dc8115162e07a460283d306ba183c33e8b9b0d4d19f61ae866987722f32307c3b900ba2bca1e9cc05022a2c5c0f48c4302960e3417683ad0542021c0d58ac10cfa183c1e9866898871a04471805d069a12bc2378b2111ad2fc60668c2e8fbf2c7c61c811503d21f7c1ae83b9096a11cc2a68b108fbf07a43f18bf10fbe301616b833505d92f6611381f8963f2f6408a8c3903d22c7c6028bd7119a23b41b08c0b878e2f8c47f4c05919223dc47483c706ba23e45f1c3bb09bd2e6e1ae8be296eb03344adc2af12b62c8258fcbd9022a30e458b81e916ea2f5c1dd8b9b00ba2fe44728361163e09c25fccb4718152e6e1dd86a90d2a19fc1e18c4296eb2f6408d8c39162e07a45ba891f12122fe43504b75822a301402e8ac1010e2e6c5ba885297370eec5a384df07a20d7426388d304aa2e6a602c67b06ba3012621c36109bd2f660f48c39022a2c5c5ec8c41188e31341dc8c42989b201419586c69887310c5e8863b0fe6312e0668c49855e2d42623cc410772311c40287e106c22f2a623cc4317950d266218348988b08b40fc4c4386ba2f5c3ee4c41900e2f5c4064c2590f630e46128192987f021c14a4c3990f607bc5da8093187130f6167835b18772aac1724c39881a051a5b5c2cf06b62daa61bc4c709022a32390c32f06461c8261aca6307b6) (ReplayFast.packedGroup 6 0x33456f42e3875e063a0b9c49b05d104be19586cc804702a40d9802281c32a9c189402381522eac0b9826705420b8c09783bb0a3a0d240d080230ce61a941968618804707a413382a103fe021c1ad83bb086212d45eb849b083e136c5e283ef007603bc07083f900450d2628e835b01522eac0b9826705420b8c09783bb069218bc0778b908c77126c1f743498152099c5d582a102e60b8c09781e9069114760548bab02e6099c15082e3025e1e841af8bab0d460eec0668c49121504be04381e90e7e19044038bc9184210c425a8c41019a126c20f812f014d119600e8bae85c705cc05482e308ca14740548bab1582186e1ad835f0c51147656081ff04ce0a84043835b06be1474269c0cd077e305a232c17318722efa171c3b502e602a45d5846505c618ec21884bd077e134c0d0863306520f32269c0a9175607a430d863d076a2dac1b4843109360b3c31a84d316c218ca30dc3b51769134e0fc8337005e270a171c1730152099c15081af08ca0ed404381e9096a107c06684db0d8e1f7400e873882e705cc0cbc1af015105ce0548bab02e6065c0f482e30caa0d2644c83bb096a124c06682c3055e242c1ed8b6a85c7226413381e902d62c9c1dd84d709522f441a68b11123a0b2c596419782e6065c0544209850209d20cbc3bf07762eac0cb84af09bd065e1df80cd0296055c6174173984205cc3d88c4503d22dac5eb836906d604545de818f07560ebc17187b282e730840b580a9175607a40b9816b164e2f5a0b9caf30c7603340c781150c360d22054c173032e23fc0b981970152082460288fb078223cc0f4883f02d6134c4efc48317ce2bea104c173032e23dc10487ed11fe2cec3c4420982e6065c47f8173032e0efc1048c2307990826268844904122b5243dc3a316b11fa61ae835b119112c61dd84a6832f02a42588173032e02a43f4835b077607a443d88f5096a121c54688ee90f721ec0f482cf06b60eec5888115077612d424389db92ba2bea43dc35b10f50fde1ad83f716c521ee1df83bb086212f41e6832b0e0d1fa60548173032e07ec47888f915820d7c3c28c2d184908266128c2904110d160ab8a84832f02a40b987e7055a065c0d881e90fae0d7460283450fd5065e0b980a90fce0ab45fa81e90fd20d6c5e887ab096a04540b58487187e065a1a2c345159612e2404c363094d201661b83cc8e3b2aac5b1445589161152171c0f7063105ce0b980a905c607a44d587990ffe1c740748804899310fc26442e381520b8c0fd480592360efc60d47d386c22b02352c62f17fa1a8a265c35f096906560438115032912e61b583c507b905ce0b980a9096306c40fd445784ae15321ecc0eb153505ce0b980a903d212c425c825707723044629835b059e2dac5eb84d7022a2afc14883fb07b2021c22b44b983d2132c3cd8c5301de12e2265c7d318a21e5a258c4cb08ca12c2265c46507722f3440044c9873a05ba22bc6a508ad12c61dc8a9e841321ec0a3417382e602a410482e3096112e61ad8c54896307a4258889902560ee45518a9f09722372258c3bf181e1f4c58f88d8841302a410482e390f60522104c1e905c6201c400825704110b8e1df84b1059e303c3ed82e306561b0a258c3bf181e1fea235c05b17f1082613684710956132c08a814882e702a40b98b89096207f41188ab1180a00b4014809b03d20364104805d0fbe246c235891084130ee43ff873d101a202406682ad0412276c4ef82f113c112c60b980a91712132402e81e909620ee45b28af50f3113261dc81e90ffe201439e825706c6135c55f84c905212e2604d80a9184a07ea258caf5122905ce04d8ad5184a0ee405481e9178e05cc0fe8029005a08c460280d909620d7c26b8abf09520d145c5891889631e8c5c4879a82e72f1c04d8ad5184a12c405481e900ba0ee4629835b17a210c426b84b5022a2aec55f841f18ae03bc0b9816517fe065262bcb8b0f35314e1dc87a1122e0d7c54f4bfd81de30f25e3c7df09612b5605481fa95470ee44708aa3122d12c604d80a9096207ec61283b903d22b5426b8abf17162002352c165032912c61dc80a9156207a45e3835b059e2f445b5843106d2126c3528bfd077e2c9c1dc816507560ebc258830f04ae0cdc3e74bfd86b60ee426b84a9157e2ff25e3c09b077202a40f481fb184a2b5426b8abf09522f1c6028bfd868a2e2c3fe4bc78ff6095c5e3829095ab026c1af84650e6e07f4014802d0462301456a80d9019a0ab44f04bc785661fca25cc3b9089a2f4424e846307de082c10380e1007612e25dbc2af07b9270e014822702c60e4a250c4a1098911961ad835f0e710f4e1e087b281530f4c0548bc708ca26bc311868b06be1a340f483bf07a2131c2568345180a1a22232c0a9178e11944d7868a88cb07a41e980a9178e2ff44e189af08ca1a1a4e1c7850f121e2c31183bf13862eda5fec9af0c6d2f1e05483d317fa0eec6298bc711fe0d7c06683d7089212dc3874bc787a6314c1df8bc7019a0f44267849305860abc4764c5587760f5c21f816f074205945938b1098a71e2c1df80cd07a2133c2498c4f85860abc3c04bfd81520f4c39987ed0fde2f1e1af8bbf877e2d5259dc36315811f4e1ad8ac08d8f2dac30dc3db16a103ce2398ab2815303cc1e989af0152186c1dc86a90c5e0d7c25a84731566))) (q (q (ReplayFast.packedGroup 6 0x35460a4adf864a2a7256cc18d16c92b5616c811f06aa0e1c0a34a01823e08c61ac8355046207da4fcc257051d27c6077839c93870244152479f831a05f23a7c9f114020d0c4fc446783d6235a1fcc43f18310a3e56a84d682e70f1c42340a988ce05cc14780a908ce05cc147890908ce05cc14783f915be245448f873d87860aac5f243f988ce05cc147891f077e23dc4848255055e0fe40b5879f179a24521fcc46702e62144147c28f02e6119c1fc816b177e0d7c3a643f9851e05cc23383f915be1cf41af878f0f2e2ba41df8be48e7b2efc14743f9851e05cc23388df177e0d7c3c2878f0f2e09541df8ae917990d061da8c12851f05cc23389c302e6119c3d0880707760d7c1a08adf122e0ab45cd890a82e705cc14783f902d6059439e83630e9d1cf61db83d7087e05bc077874e87f30a3c1db880d17161cf2147c3f902e605ac3a8828f059e0d6c1db80ef09650a3e0b983b1051e2b644004317862e0b925cdc25d096a121c5e34b6b85662f223c9c16f010e0e8c149417396d605cc5cd82ad077e1e4c5f3c3b717151e4e3c98be584ba2f325e8c36315e92f365e483d09797095c5e4c4c709022f1e5f3829287b30b3c1ad83d8977b010c1ef4b9b86b605cc1db8bcc96d705cc1df8b9b11be2dac3cc835b17c52dae1b18b6a96a72d4c2624b9b82e60edc46f873717170d8c5e64437886e0fba57ac3b7153303bc265c431088b126c55d816f07420ba20b9c445051a2ebc1db828f0862135c55f82ad0322021c57a829301de0e7c0b9428f975e0edc406873f0ff20b3c26582ab04ba121c1478290888b064404888010f3603bc222463b86b62a62222c91b0f361c7c0ac863b08890f6619583d88683119c5c58341138705ac4294347855a245a1a0cb8b08ce23e41dc891f0f420d7c46f891713860d1c1a0828f12152e2e5d783b70f3e2e2c3d2879b059e270c147879497171e7c5c58baf173605ac42683b709ae2afc61388a497372ebc1db8b8b09ae2afc3cf8b9b1236229442b8bb5810e2dca5cdcb8b175e1e7c1db84d7089a127455f8191010e22945cd8800975f0d8c1ad87a497230ab43004b8b91fe0b3c3c483b7171623d44e1828f11dd2e2e0488b7310812e260ac8724969f011421a478986c60d6c3c44a99879a2a645a74b6b876e137a352c0ed0d492cd604380ae964b03bc0ac813a851f135c55f83c715c20a3c0438165032113a659a8a8c87370e6c1494347855a0ee4253834709d22c924aec05b095310c421d846f18110d1e26b8abf095222944ae834695d30ab457445f9855a0abc2fc4b63859e0d1a56cc09115b22bfa5a2c0eb0b292d0622682cf1681120e2418b6a967f02445a2477d98721df2596c3b7187913661e184d895f300b41284ad5957e0a4a561c0cf16a12ade11f8ac31741120e241846f174126be1e288ae88cf06c44d784669547129c27483dc935f02444d7819107621f2e1528471845e07e2233c1ab0f9606c42338aa30f5e1f5c3d487a704ae11c40f587b495471f2c0d984670f551f2e23381b10f9511c611f826d040e118c23847cb83661f2c5518ab108ae2132551cac115461ff61df8af917411f2e1dd84d50f962f3447a47cb89aa1f2a3f0cab707a11f2e1dd8ac115a9135626a836506ba1e2226ac8cd06be1dd2233c1b309aa05ac0d887cb17ea1f5c0b584a7098e1f8423388008fc31f5c22b44678f9e119c2a68b2d0ff91f5e62687e10e791f2e0d987d70f961f9c3f681eb055a08fc5f38b6289ab06c426a8b3e96d7095c1494b3f83662cfc55883bb02d6064425a848708e6021c4528ab312092cfe55883bb11ea2b5647f8ad5119d2cb61298b2c89ab06c459f816b09aa064259fc1b302d606c41dd8bcd118e0ab41df83d1098a133c25e8a910926277c1ee82c1067e08044664b2d85ae2cb226ac087077e2b0455184d511492a8e551835d06be1de2452c257167d1c2e3858323064a1baa385c8a5065e1c2a4f0c3c110791e7e4d7809113c21e7c15e4b6580d605f25b1c2c1091a0a5259dcc0309212ca615782ad0fe12c061da8bca8fc30d943f04af58f362b843ca4117809e006c08b443b877610ea579c14d02492b7e1338bab01222b66152822f13c20af256ac1eb13852b2e0038ad8957b0b4c1b58b2895632ac41ae835f0efd2ac63d2836511c9257608a895c955708fc53a4aa38f320d9446d4a9f81d205ba54dcab903252a1618a8311046b08d40e249e180562af24e1c4d7157e11342558afb16b2021c1cf834b022a064a3eec2af09c911162228c1c8fa701745f2460f894e1586221819a81930abc06444d3826205d2232c27908f6120a1ceca9d1536131c1d08b32862f0e7421b4197862e2a72011c197004607ea054c16b10a1008e0cb802308ca203401180a9175618fc3f082670542021c1df83b50c1d11961dd802301522eac0cb82670542021c0d9846509a6247c47286a906c212d420f8be500ae2c6c3028281178a08fc46144d384ce0a845d584d30d421f4c33f44d382560eec04383bf0c1e158426944658152008c5d582670542021c0cb81b307761df43ee88e50d5211943d248fb87762c023eec0a90046065c0d9877d15811ece35083630c591ce61568c308d8f03bc07686b88d6708fc16046a581de1aca28ec193022a2c421e7c3b5079d0fe61ad8bbe8047008c0cb81fa8693) (ReplayFast.packedGroup 6 0x18e0f884c2801f018c566800e94d708ac21549e380f601aa4e7cb63029109460f28250856f08bc15b494b846e0af24a4c19102510c36183830d076524fe00c83fe927b083c5ec45b18b6224ee1b285ea8b5f0d842d7439d960e1284166839c9267013c2694689921e0cac38a463d86e62cba000c001037d163e2c789ff144a04044b3458f8b1e0424081893e8b1f2794087894c81fb03f45b1854c80b7163c344805b0c7924c6081810912910436067810c925f273c08489308223043c0818932821b03342c34107925e04340888107125e0434088893c821b24bc086810f0206252a083c107127526be1dd8b5e92fb0f1c4d7444186c21d9221dc0cf14d60b0a1f8c05d181210ea04fc97d013d0cce1d583af061d004e199801308820fc2106c01d041904460848111021e278a60fc25d0525183e066860e92ff0eac4bf439f873e0ba260dc35d094d27b619589ec80ab05a402a817085ff2ce417f8354982b1264599cb3307420b9a15bc29b056d0c5e1b0831697ff0b9c5fdc3a102dd2d36023814a9493008c14f471d86b61c7250cc5c501de180a4fbc68d00b619024f8c3cb030927b6076831692ab07cc5dc4947817e0642497c92f12aa251a497c92f020a04044fb492f93da042c50c4007800a001c005892e933b0efc1b189f08e5b0ab45be46ab8eba1cb407686aa933309745a6454d85b615324bdc3730985004e01a801287bb0f744ff8a4901fe28921eec3dd021a040c50a43dd93e6041c4f2439b855a2a4455f839b07b9027e4bd8999013e26725f7c7250d9203bc35c4beb81d203ac403407592c601d44dd4ba7845e07da007c10b001d2e2e0ef842c8383067410d81c096c7054407b41cd845a073222ac45506e12d6e112821905810e7618e82fa862f0e741cc831682bb00fc0ae801296831ddc3bf86af06560cbc3bd8765034e2b8c3ba42a1875a1f2c1504b2f85b60c42572c3b716812b8e1f48af085e70bdc1798a5695af247c55bc36111c9293e10d819d037d263e16d898e949b0d845aa4a4b81222fea520c3c707a2133c24984c508ee131c240825d09b22a34160827b002e084c56542c789a21124267849301a20b1c51fc04503350986027826104f528ce0f4835294630da45494a0f943609dc5114a0d82d6139a4cbc98f023e0b8a185c30b02a926561ad8b628ac30eec61044d3800e2b5a09bc4d3026b04d409b856089a7129c21884431576134c0cd4809876e20224c3c0cd058525ce1aa8bc1063102065438a7103aa25ba036c0ad00da020218ac3cb0629007e0d9801e92e32f844b88310803f301400f497186e60dec094401f803e25c44b940b7816e02624b8c971003e052c1c682ed075e064405a808d174d26061238b5a92e724dc17682d910dd25c600f828300de04ac04d814902962ce41c682ed075e0e9c05a897100f22ffa4b8c96313f6261c0808a20910b28344b88101146121be5f781488edf0abc0c1475f864e1b9a385c36506be21ba2a6c37306a904f636f832f10b9007e0d9801f027a02a43b18c2317ea21f42a683a30e1605bc3e3470b887e30941eb44df894e307a09ecb15036204f45fa801f016a03143b1886310e2108e1b2823f165d04f65f5833505b2007c1c5837f06aa2c1459c80b3016a0aec04881f717162adc037828308460f6c3af412d8576064200fcc05027a007c3b7870b0152137a00fc01f15c6221409e812c910b0a0c5268995026228323b7cc1b0ede30da00fc1b1003d1d7e50589930262292a096c0a9148228ca093ca0f07b6282a00fc13d06360cd4571837f050602a457281270552026c61a818d00de0f6c51f8a4f141e25cc4cb812d0216007a09ecb150362305444281f705b20dfc1aa8335022a0efc0f4831b153a134422480b501660314048819b0ebe04f409a8b54910b0c6c0fa8a9d09a2112426383b5016a031414188850336129c09a813313012216267849315d20b0a26fcaf1099e0efc1da84df06be03cc4424c5387220842571c157016a03145718af0979b00bc5e64beb85b22faa628c14d02452be60138af8989b02f40354acf80562b3a5e6c02902c5119e48284671221019e027806684630b641184ab78efe1e6c3c58bcd156d31060ac871e956f2adc3b94bf587762fd261ec17f00fa061261cc233038d2ffe0c2818694830abc3ac4a3f94820f6c51f4415855a2ffa09cc485082a04e261bcc1b0d591dbe192876e81a702340698069018530c637b823f0e0530b6157888698530d940a0413d898e118409e86db16ef0d94105413d898e10bc0ac8c27027a0d943dd495992b224fc5bb89e4984f03a40ac81388a9b1534612c35f112d308e3e380e90dcd306e60d832f1845257e0e881d712bd308e19186b698371e8c19386b898330d641bb8122982f0abc549475f899a116c3a9875f0eb22a243aa4a3395261d7c1b587608847283c5278973146629fc0228422982b0dfc5824bcd855a1e6a4accbcd12b1303e115825082ab055407c4a93877e2a4a601c23f05912ffe157890497fb28844fd810112c52b9654e84e5099e124c16083bf079e2b9411f835d10c12f9644b836b11292f3608580ff12992f2612e82b31589205e40b83dc978f01a40414817855a205a5cdc0d30185261e4b1801f130d256650a8b7712b105ce1df8172971700a401680da96cb09d403f80b481ab)) (q (ReplayFast.packedGroup 6 0xca439c422b95e2131c23682a908ba008c115832f06521c24559871284570aa41df8a09177208aa18ac3cb031a0c54235c16b18420642115cb550d561c320dac1b508d60af4115822f16811aae5a986f288d70f2c18d81b514f20c3c16d8287817602fc55580af081102160bb8084836b11ac1418c35167a05dc1e5831b061e0b6c0da86ab048e0a1a355c31b0d5627dc10846ab9572049c0c786ab12d61f4436c4287850e2cf407a81b5049a00c411d82830fd22f1a5a0c21103692cf618d831308d720340da4287831a0a1c2f28b61056a2e3418acb41062a11ac59e4b61831a0a1c61a460797f2017425788a50d351026204832b16c1117618a8607158211741ae832f10c1179606b89d7021a0cac19785e485c305940b583bf15e2131c21c831502de2f8c22e82e1065e217a5b0c45d177d1fa65cb8af08e1b1fa43864b53947a0d7444e4b4f877e0ab43f04b4190ee0ca442d4b3d8ba60ca42ed43158f720ca43e1427d86f2070c189414186ca0502030c3cb04a60eb41d88315030a06dc030827c966f31340c24b3580d200c2572c0cd15970abc3e24a09855a2822261cb6301c108b61be8b6f045a130a521ca4309852aae0b58946952b30340c24a8385562d4253cc233038922ee19288ba8fa303a407587d094eb2c6c05bc0b701650d1605a83450295292e15587c494872a9c18c444186c6110251ec36106b6227a2f2c0cf0bc928be1b1835b0ee125ce16d89728de718fc33887df118515d6195831d0de513862ba84e085c7047c17183589387292c4e140b7816e02d2007c03f001d282e0a5815f02c202d40598bf3048e08440f8822f13ef008c43749dd84aa2cf24eac36108612696505896f020228ba4d0c2ad13a924b64d2892d020226824a8c10b12a126fe08f8192936b099c04b431f863e26d448e832d118126d61938321117d0c7e37b8725063e1ca24c8c2af1569181e42c832910d508963038126806f26444df89dd006e26d210fc219044a087c53a49cf802e2b2a4e6c3b50c75272e1db83b911f1271e1448b1a804f00a401382bc916f0b3407688b69367008c57649a997d61b9a4c2c3ab075e0c42470c98511c20d943d0498586c60d843bf491f975e1e841af891e92ef0d8c1b08b4092e307cc26148b786420b9a38ec3b70e391ed619483610f69226e01d889a91570d844ba489b8406084c2024059913627dc02c80570fdd226e2fb859100ba17121cec3c1073918ee0668b5088bb1b841ad86e4885b02ac10282c488131f0c43b86610fbe224a094c3af075625c204cc281154e07244bd8099050206bc09441d984ba0aac13c4129954e07141198aed039210b40db81290812076422e889b180a234c194846586b62c0222ec2ad06ba07ac53a823f15821f32204c1c9036e076445888d5055a08fc5c28329180a24220ecc3c304ba0aac22e412983b20974155812911ca230c35983c71675076623388b311ae1054555412985560f1c094883502d621c2094c25d08ca266204cc1d905020714553823315da00bc0e48235013222ac45c83c312f622dc60288b502520c6c31d86ef01da1f3a094c97b116e22e4377832b09ca0ebc1d5831114f20d0c5218129024a05ac4e7409985022a9c21682350392071411981d912f628f404c8a8309ca075c4bb409985022a9c0e28233085a08d40ec81c912f628f4016802f035e2bb44bd826b00de2a5409489a90132271c2048984935326d44d48ae5136526164c6899115ca26124e3c9c713962734572c343047e236a54ac16b15e2133c24986b3105d28f6576802f12362a540d788dd047e29d41a18a3d025205ac4264a95950608fc0d788dc83b30a040e28aa704662bb40db81af141210540ec832f055e1c420ecc4151412076450482af047e23422bac3610ae90b4e1e282d294830f1c5db49e38172278a51bc035002102f605e8098946b08645a74a2d86c2302a509c36317591c86194872094130abc455480d954e10b4108445f876a0eec400441383be08a2204c45f0812104a3ffc039171d1fde14d8aa48f6b0ed421883cf09360e645b0470d8e1a0cac47b463f97ba1fdc40687c50fee0abc066863f019e03444068a410f6a1ffa4f7c1a7003d1fb60668b948f8b2b6c547420984ce08223dac80d151e133c07987ed04ce1f1460487b493d72d4c1e649d584ae2cd4149427180ba09c217cc05d01490b4e169836b05f1050600e8a95028127461b284a692f30864600497581da0b961dd844d07ae127421f8bfb05c925b659783ad161525761dd895c8beb030415e43c987922cdc17d405b80b617d402c805d0b8517d62fa80570fd5255e19c8b1492a70ce4176494f800a0414569494586ca0d843cb494191ba0d943cd448d858612341484939823e0522498c36106b6236a497c35b15c904460888a37142604044bc41119262255c08789ee820724e4081892f02220afc4a0411193d604244a241038222043c0818953057e253a49cc93913a2284415f8a08927325b449c810113aa0afc51a493992720afc4ba496d92da28b2612c97b0a9a0ae41a7498f86e6263a25dc377097507f60fe8210984705ac04c415582aa0d52610cc4d030101d603a89d6981305ac0964b6b84ba2daa57fc1a3003d04b657f812d13850d6608f8358965f07cc1ac49f9877227e2583c3af074e05fa566c2170895) (q (ReplayFast.packedGroup 6 0x1b0a01bc2670765001e00381a9006e0aa45188007006e0aa41e5831b009a00a412481c3045e08b41c9830f056a2f341d682a500c202d41df83d1098e133c249806908da0844559809680d3261c309832b0d2101861d68bc300a73024437404d879600dc15e80bb017e0c6c0268393159e02bc15a8157077e014c16d854d023e2dec18781b7013d014e01b8aab081101360038053006e0ad402682bd0176030415483cb0636018416d830f0302078c042810e80c300dc14382bc809b0c6c0038037055228c413e898502f900de029806b006e03d41df83cb06360134030807505b608b42a6837316f60c3c0918393036e055c2068069013f027c5aa80ad155e0d8443b40ad84aa0abc57b409f985e033432e4075809a01d42044097876a1c342534075809a00dc5f0806b063601d4029803701ea1f42034c069013d018600383cb063601840d28c2480c3013401b8be100d60c6c030807586f2045a030c06100d607f2030c3bf009a05fc01b8be102910136035803701ea001c1e5816b009a025c011806100ea1bca04bc31b05b60dcc4bd830f061a0a740c84061877e0f44263846d00460a7c129826d0e1a2d52026c007034a01ac0b58191000e0c6c1e58c25010e05ac02983bf07a2131c240803701ea0134069806115c62dac473870d139a1a12030c06111ce1a0c38689cc80c3229403087f0809b008c03a8097009a02a203ac379038608e2026c0d500621034026406b800e014c1df83d1099e124c124803701ea093c0188069079608ec0358075013e0c6c20482db06e625ec18781e3186a05dc1d9829d1732030a04fc08f173501d61df807500f30abc3f04075969e1f8439c832b0e2101ae0038249006e03d41278031049608ec02983cb02d6034c0bc831b184a064404383bf07a2131c24087e11652239c030c607158100de0358053000e0f2c18d803712fe30f40f34037800e01e41df831b07a2131423b83cb0c7a01d401b8061034a311414f4079800e014c035831b00ea01e41e5863d077e02b40818161013d02b6003805306360f2c31e814f025202b20a7c3cb187a079c134830282070c6c1e5800700a601ac13e807500f20dec31e83bf006201a44f88129015a21bc0b140ad8286027e0d2817e80f30c6c13e83cb062226141c98b07030a30f403c8069017a1034056809f044901d618d83cb02d6001c029827d00d60efc0a78185187a01e403483d103ce01d426384c508da11dc181825300c2040a09ec2710d81040e13681030e0901d618d863d0726063c2068af280d7001c127831b04fa014c1e5806b062625fc1bd8b35030901ae0ef800680a7001c1e5831b00a609241bc81c304fa0c3c14281b480a704f4154800707960c6c0e0828500d60ebc0bd817713760af405d80bf1392005c029820514be079c0bb89d7008605ec4dd830b14ce086403a84d2840b0c6c0ef8a31061d01ae09e83cb00d5043e0db830d04a6043a0e0c13d057a03043cf417d879617d40c2413d850a063409e800702fa0c6c61a830b03cd06d618381e682fb0a140c6813d14be298c15f89d702fa02e456c417f8efa2d5209ec00707960c6c09e82db06e605fa0c0c16b02f3024c0c8413d877e0f442678493050a06345318007049608ec0e783cb027a05e40c08389148a06641644181863605fe0ef830e82f30bbc1d78bd914b608740bc8be1060e0c1451c8a5314ce0d0c22a81c082f30f2c0bf413d879611aa087caf7006f1b7c1958880800f001c1b48037000e0dcc1bc8369036a2a4c3558aed035e07e201bc2a91525001e0da831b000e0ec40b58985066605dc553897b025200dc1198083856a0af405f82a4806f2bb43558a3b10c20cbc3724007836a0f2c18d8007006e08b404140d9819a195a041c3bf035e020c19783290d8a1c8c58f86fc81072d54038cb53147a22f201bc31b0796071418782db056a0af405f81af0541001e0da83cb0636001c01b8071010603641168be1021e06bc57884cf09260c6c09e86ab03f62bbc11c413d95da089c08bc39302922f32087caf1098a11dc1df81b7154e0c3457682530d5609e409e40d98636001c0da83cb038a0c3c16d81af08b9020e1e58c3c80e300dc00383cb036a08140388b1b0d56020c0bc8a62810700b4014808314ea0362038c31b021e07141874037836a0a241158b1b0d55001e1e5831b006e08b40118007048e0842003c1b506360f2c01b822d13661aac08b8071187a0644011800703022dc44ec821f033208e41c88a46800f0c6c11689b30d5606445498071077e0bbc03f821f061e0eb4003421f805a0c3405a89b4822f0f2c01b81b500e208140d7831b079608b44d986ab00460efc5788a6314ee13140bc84771382045c087830e822f01bc01481b704520c3453d825304f225bc08b89b6840b0c6c188810f875a09d2038c18d051208ac2f28bab0d5500de1df81b507960bbc18d81c5061e0eb416d89b30d5608ac13a8a93032206bc003c023000e297452a89fd1312259401a810f00e1001e4d98023063601f403f800716ca025c57c8393043e055c5678c2f025600dc02182e1080a08145aa42e19316249c1f3898c845706341448a6280d706340c080c100d506d60da837305c206d41b48a930d560dcc115831505520dec1bc86f308121f4606a80b48de7008c0c880930062093410846ab9412) (ReplayFast.packedGroup 6 0x1822124c5b1062216ba0e1cc05018306ac00f80c082ff05ac59b8190827b0da451940c183660efc0e183cd099e124c26383b5027a03041e7817f04920d740578674849302bc345417f918a306c47640c1827a0efc0e183cd099a116c060893912ae21cc43288791512216a09ec3bf03860f34263846d018204f41e78ab302fe0d743ec87df0ced05fe31f84a10d2904f60e189391566197425087be818303040e18a9d098e10e4236813d160213543eb838104e20e8c54f822e827b04f458040c185b203044ab8b1503860a0c1df83cd098e11b4580813d071a0922092c2870e6502f605e8124820304040bf82d90c920402316c2d90c91128602e8b4717aa0f32169ca9d09420b4a117c22f0c59184e40a880f0376206a080c14d020224e40d98378820330140a68b1505b2184c080837f16f504060a68b150c2606b40c381c3153a131c236866902022c540d68339050519a633486cf174209c436146698c2a2e84308461383862c040a68b150386061c0d98339077e0f34263846d027a0a0c080413d8cd22acc09e86128cd31ac41b286f88ca72a540c8464992a6007a1c1cb39031d0e0613684d485ff083c1c08b048203258c4fd810102162884522838305fd186e1b083630e89185e1b083630d5d0a8e43583650eb908ae115870b0545182635a83650df9181e1b9854d12f62d8c15c83128bf30f0c4f545f598821e6a2f2c60103d617c22bac2db148514f644c8ad6861b03ac1864539819a292a27dc795003a235a261c0cd0d4512ee0668a8289670aac550447182ae052a235c8ef11fa06ec4544465876e12ca22ec0cd0cc10e5e0f5839688ab1e9438e87a0888312ec1aa443d85222a2c12bc25711d110261b083d687d7226455b43e7928a23621c4c8c3114207ac45c437b803a2ea21bcc813102a2b8c40e41cb9656072c1a94343819a1642199c3650cf50c5618a836106c61dd218fc441113a0d943b643158f0a0d94464431186c624ea0c0c81903022072187c2af121d0c361db8c3a838f071c0e58b2b005e0182185cc1906a50c1e1578910860b007461440ff925203fc495430386e625ec261854c85eb0dcc4b942798bf209e20e9c1d3129909e615a8a8683a7286c0e98a1e8493092421e8943020a27d2124ca1712a227a210bc943140e074c501414f829e259c53081d314ad077e52c8a2705ea29b20a6c1df049205340bf86530c7e1f7c0d6883e83bf0534428824903fe05340bf8653025218fc4ce87df107e033429e8129153a131c26784d10832124c22482c9130e066c10b80450552101442284db1496021c0ef424984920534419817f0ca618fc3ef883f108a033454784cf0926300c0d3882684930534428812910660d8413c417f829a21141e18129016a03144c8414d860609240bf8129153a131c236814d0f562acc3d6414d95fe053441b87df0c95053657f8a9d099e124c263846d15660532181c17f035a09260948b0106b6210c54e84cf09260924057864e849302d40628b1282ff04a40bf8b0106ba20ac5c0882c82ff04a40bf8249160105fe0958129060627bc5808a9d06ba05fc26384cf09a214e420c8493089203344c3819b05920aa410b86cd02b6101426d80870c122c744174303860604a413c430386b60d74418421f879a12f410f42e18356007a151c35d0ea90a1e5598734850b137427d427d84ce1f2c304427982e60f3a123c4bd048d09a65528022849f04a4232424d86ca19a2124c35f06ba1d12123c3b5086108e61af84a6845f0d74310422b8e161d82114c3bb183501a6034831e83b30f1c0ec4225876a272a09bc3bb026d087e1db8430840b0014569403f807e253a0fec3631649079e0948b0083c720641b1874083bf18244254163802a1ffa097c83b0f621f7c32740f781ee2612094c12f034a04a2097c1c3077e001c0b1812f06ba2f8c35d832b0f61070e0d581288383024c0e082a30762251a0e0c093054906d608d8142830b008c1514181863a206a0bfc64706ba194a0bec61b0f6504be003812f106105ee3c4878506be23da0b1c00710a20cac36b4155819a12da094c163025205520bcc32f000e1b520b1c129000e0cbc19186d482ab001c36583251049054e0a9876506ba1dc20a9c35f06ca227a0a7c95f12c207545284129980a04a20a6c649015e20da094c129000e0ca419586ca8253001c369832f104504966118184822f0b5c542410f87d62902081c16b1579030e08682c881832ce40aa4079824a05340a94007800e06ac03c40ad819a300a03cc0c1015a001c00f83bf07a201e4267849301860c9445780af0cdd030e30680af0dd901e61df832f0646030c03c871481eb11c401140d395f22b1a061c32f064608fc37f40c18362001a057c2af130d00c61268247006102b66028006812f0efc526408586c2129a03ac3630861001e056816b000e01d40428325012e241c5478b8d16d6244a04bc00700ea0214035c32500d61a7a042c00700ea02b40b58097010a2a3c5b58b8d0e35025e00380750c2e01ae066806b0f8a021203ac007015a05ac195831d012e01d41ad84e70e4d02b6003809f813e1b84192888e813f0c7419586e280d701ac157808480d70abc0354097868201aa042c713064a241a03ac31d06560d8c35b406b863a1a22034c7210aea1c8445d86f080c3048c1ab404d8d4a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c11886a702aa185c1828137826e0ef6055841b083e23ec55d844702ea04cc0cd43058462033435341558e521e8c11886a702aa1e8c40580e902b208c43538443085e0c144718809035a2472118c80b0a720ef426f87a3046204544ab891d0a6e0564394423189be1e8c2ba8919055a0eec1de8231123a0d8c07784c909ae0f5c1b48abf087e0d5c0b781e910f508c657f823089930eec1b180ef07ae13245514581941a21522bac67710a914e600f891d09be1e8c5e8880a89bf0ef4254c93911290ef61de82e112390ef649084a911c60ef447e8a2d0c62202a1dec9210952238c1ae89ef123a0edc26b8abf09be2f5c08a892111c6137c44a8539077a246229cc9db1129137e44a81e903d62cfc48c44a992422bfc48e84a911fa068457f80690e3912a64908aff123a0d6c44a83bd08ae2462234cb4d01690ef65c6885486d70ee425443298776202a181c8a30f9e017433542b98caa017442042a1855e16045204297811a2dca10fc28d056907ee29c873e83ef2fbc0fb8beb0d8e1cfa0fbc72517d61e82070c7cd01c222b445981c301c206c445640e181c222bc459831d12fa0f342638499116e1bb2070cc05115a03841b48373116222cc1df8129029a0f3426384ad132a0454591885c8317001c4ce40e183ee25ec2a68aa703160cd40708a7d16c5062e0c581f78dda22c43e68c05115a0b3c1ad80ed116604a45ef418b8dda22cc456818b0ed2265c42e418b865626743e6416d8576008a016c02d162a07ea04ac76306ca21c2016cb1503f200b40b682bb0356007c011809482db0bb416c82a0824f23041b588c2818f002c00d821b07fd01b6063846880a7013418d8129000e0ca4029806d03c63092036c1a9162e203a029c04d02520c6c0038329076a014c036898f035e25dc0d48a0909bd01b640781a10c0d014e1d4827506e625ec2a681f507e62d8c189404d809a05340d7806d024e099c0294127809a06bc059808716020d6c1b0893109b22352036c2dd0efa2c02026c54d02da0b6c03683cb02d60ecc129811f006e0ad44bd81e906e609cc0598087153a131c2408297009a049a0b6c06d035225ec2a6816d023a02dc0a580b5016607d40b08bf282db0f2c143406d80da15341b9830316c6078c18986070412062c0f08a6480db0cdc2a68b6305ba078c0c3897b00da07dc05b811f179a2564138821e80db25ec1b982db0a9a2d8c2ba816d077a0f342678493030e2c5c40789c700da0314601881082db0c641d982b9162e05b22bac3a90ae91a7e19b8c250796181a25fc33506050d6658483af06b1113e0f48294881703bc25f4221898e13142408a9102790006205844f04ee08840008b92829304740a440c1835a030234aca190b651a2633987730d0705640a0467b89ce14f233bcb8d112919d61b5835f154519be01882108cd30d9411f876e8c9706b40e1464786d2190e16c8b7a8c6b0ab445a40c98b4e186406487188c6303b4394434f863601a41e5854d069e25ea042c3b701091876354805d11fd185e47e805d0d4d14e63c5805d0c5d14d61e5854d178218f2258c21103d226aa1a7caa7069d0fae0768b2c809b013435280eb0e6d07c60f8859301da16a21c8c255055e2b1205fcb0316f62cbc5858027017e2eca0f8c0ef168901860f8806086f30e640544287850e25ea0f1c14d03c624e40f183790722052a1bcc14d03c6052c1c6821103e2061c0d2880f038a053a0f1c14d03c60c6c1bc81a50605078e0f18125029a0e641df8187056a0fac5348ab5071a066452343eb9652267457441e385ba078c5804399961a0eb40f98b7b12aa07044a5430d933a1d5a125c363061906060cd897901b904960c08125063605341f5861706e60b6c4c7854d16f6045429a824b0726055c1cc84b10a6e1d2c29c87488a6f0edc1b180ef152d12c625883630c3914d60a683eb05b62dec092832907d607fc1db87430c8a1e9c41085350a6e0d8c0778a97077e03341568aa312f22aa230bc12506f30cac18e86d4830304941f5832905ba203c321831b029a092c0c08373072605cc0ab8bf0824b04940a6893906f20efc1e684c51522205c26784931196190a1bcc3eb029a07cc1bc826715da2c2c304c0bf0b5f0c241084379829a0fac092845d06f104961f581af0249116e1568986824b0efc2d783cd098e11b422d81248b5f0d8c580413d8e5a04f45ac445d83e60b8a22dc61d09421d1a1f5c6090b5d0d061a0800703860fac199867b077e0d24318877b02b21bf21a0c5af06670ccc2d8845b06660d0222dc1c307d6210a199c61706ca0d7422e81c307d605ac19984e708b61a82199c3eb03860ccc572878e88bb070c1f5845d1596220230bc14d06ca0fac0e1861712721d3230bc1c307d6206222dc1290c610fae1f585b108b50fae22d8617000e070c1ad83eb0efa19fc318c3bf08e20d221f5c63106c6116c30b800712720fac0668acb0eed18c630b8659019a2b2c43343eb87d618d230dc3611601185e22d83610b63001c580445b8b6218241958b010c36116c0a6460986c216c41958b008b631b341b083410da116be32380cd159620b2258c3410c950e6631880cd15961eb210fc3b5043e0e645a1445b927220421f5c99d0c410cce199862887030b741f5431186c212c215ec94705790bd61b48996850f2a9c17a42718c2e) (ReplayFast.packedGroup 6 0x2e843778b170db1054600386ca82631f7c42d412181ee04840aa88290c8a1f7c325881e824303dc4148b150299041e0038a9c81ef208c45f885f0aa615540038a9d098a133c2688a910926112407b81ff000222d43968181018a033405a866c81ef0efc07b831f079d03de411885f02d6139c42f88bf077e001c1e684c7098a12045488b73010e16c445e8071000222d431a8295067e1cb206dc35d169103462278b048177057c0da40b989f61a5a03bc80100ee1fe2051c0ed0e3d01de03b87e280cb0cf41dd860100ca097425940478502011c0d3860301460d840d085f081470a0402381a70c0600f4050c093013303b42d340938776132a045c2cf08c902060ff8332808f011c0d38007050202042e6831d00a6173a040c047034e001c14081250b99011e0d38281008e17ec0408a9d0116176c5c6816b16d617fa045ca9d099e124c2c68b128103011c14081a70b99011e140804703c60efc2e5836117c600f2023c1a1008d01ee0008268808f011c54e82810682014c26380850bde17b41ad8b66808f06840234079898e120454685d8808f2a74140804705ba0a045068249177d011e2638041810a175201ec04100f216ec023803d034e170203cc03d035a1702023c03d0b82007c2e285b9077e2bf40568588808316f42e28ae30b7d00f602380410079011e2e2824f0c7d00f62d485c5077e011c03c831b063a00f42e140798b8a0efc2d48363079d01de4cc863e80db1cfc3c581fb06d5019e02e836a80cb1794302403582d6194a018c2b90f6d004e1b284308023264c0408012800306bc000803500ce06c40d28011006224f401180790fee064a018c011000207041088c53070a00c40368b2300c901b611281b702a2041c189806900da0a7c129807700f500460f9801103820844090803080cf0e2c033821080f700e438c81bb0ded01de1df83cd098e11b4253826d02f5019e1bf8035036e00040f981b1034a0cec01187f703220eac1d78a9b063100d6000837900ce0c6c1c6837f071606c40d2833b042225c401182a90fee06440b5814d006a061c0fb845502b227ca036c1c10b5d019e00081b1034a20341418a0314a629cc0fb8007030d00d60a6872b0d721b241af803480cb05340c381f70e9e215a008c1f312da0d5c04983770cdd000603281ef00ce0a6c0f9814b070e057c206838d128e2dcc0c980f7030e2d8c0a681cd0002004401c406788ba008c032c1c10422314c0da803080b70f1c1578255077231244ee876f096a2a8c021847d043224cc13d404b81a228fc16440498346070a023c63f07b21652020c5b5141a16da01ec18d0b2a30142e0832b13fe07c44c785b680771a5c0dd8672806b1864019c3bb0c7500a60a6881c8043016c4d6401185e6077a000ca210022078400040118002071411a8a27000208cc1ed8a22800300844e980291372286c0008a1d134e011c0088033006a293a019c94d143600ec0e94011929a00cc4dc8a1b0042274c13b8a230176004418481d28023000450e8a1b0436011c01e8a1f00820914008403d804229ac4e9403588a6103c0334033937200cc50f81ff1436260c4a68a21006a269c0278001143a086c00d804703ca04c40324033806601044a640338476000450e8a1b0436002c00d8047129a074c564801080430084019804b00022874010821d0036011c4a6803d009228940368204809725340008a1d0042011c002803d00222cc41f640219442288c5d8802103a6288c0108bb11436253401dc1d5009500865118bb11436011c4a6803d00220fb40008a1d0436002c00d844a800328844d380471306026450d8077143e008401d80a30142274c4e2894d03a600441f689e31372000403d407780ee288203dc2b7144500865108a1f008e25340458a3700420fb40ff8203143a026450d80b914460aec5d389c5051a01ea05cc047057e00044e98029137102660f08aa68117287c4a681cf03a6075c51281c906020bf4141828904e602641d94077841e01da03dc9a7014201441f68411011500a6014807b144100a605c802901b504c60148413181e283a03bc22700520942010ca37006a0082039c0cd0b1501b61c7895880970e2c512404983aa2e2c50d40479442011c4e9804913c626e2024c94d00e6269a023c94d00ee269a019c2bf143d00a60138033143e288c15f89d3130625340238a15005201244ac815c8093285409889e480532884024802907e501260e9803380660e1451340339716286c111804b130601244e98033002a253400283fd07ea28544ac89e500da08120aac339003d04760f98b7b06ae0eb408e8b0b02aa052a118c091137d05561088429053d00e618280390462202c30b86a7019a055447e8895061e11d424b8b4b04de0b0c48c825305522922187c0cd089211c40cd43058952055201cc305123a0edc01c4305835a0c1201cc91d112a055401c835b061d00e611886a7019a22540aa830503fe04ac2bf84a707ae110c210885503362dcc49c816b010e24840c784db059e045401c8ad106da1012182c155025608c435388950afe238c0668329060a24741b083d7084221545b9816b141a021c0c7892109b604545eb892f11360f6c55443058652238c20d8305034e2302182c23f0609106e4718155112a0d74187c58112410c1611886a7019a0c3c55441559016)) (q (ReplayFast.packedGroup 6 0x14cc0a7800705ce152a00dc01500fe150c00d8533000e0c5c0e1854a8037005403f81c30a9600660768506802b04e406a807f08c210bc00d80150032070c0ae8a130a2a0d84105415d88c2006c00a851f16ee157a09cc1af002d035649c81d2816b059427340178832074c0eb80d5002e156c2a2845d016a15a457f8284816b005c0eb855b02ba035200bc1d701aa02d400d801709020fec0e9807f02720d042ae82310a8504e600d801709020fec09c857302bb074c03f815d141a078a09cc1d300fe006c00a81f308ba152c0f1814b0422001c26040b581aa06c405a81d281ab0354217801503be04e428c8b570a1504e60ef842f002a006409c8a1316ae141209cc5150a1e006c00b848107f6146c20c81d3002a2bac288839909e9035620c807f002e00540e180d5085e005400c81390a4e309c28541398036005c24083fb00fe070c0e982d90832192409c800109ba13f209cc1390a45077e2408017003615a42af83fb0ae600042a541d780fe0ed40ff81d703be070c4e8851e83bf006c00b848103be0fec0ff81d300fe070c1a085730462152a0efc1ff00fe070c2b441d780fe0d8412341d383a6075c0ef856300fe053409484e10ad62a742638419090213742b7850104ce30242a741df83a601fc09481de83af074c03f812903ae077e5e784e283af005c03f814d020e131c2a784810036000457d857683a701fc0a681d3002e041c263854f0902106400d8afb09ba15dc5c6850083a701fc0948bcf00fe05340e984ff076a075c602855f020e0d7456e41d780fe05340e984ff180a075c263810683af005c00d84810a96000457d857283a7006c00c834c82e701fc1e1853a8273106400b8015027105762408017003615141fd8546829f150c0d6854482732bac27c40d58a1e14645758aff09e902de1db8408816b24e42a1407f816a140c00b84dd082e2afc03f80d50af501fe05a850309ba154420e84ab0842006c00c80010aca02dc2c2835d00fd02de2b28551083a118c05a8503003624e40ae8520816b154405a8585016e1484506853e816b14c405a857b077604e424384b506b60d742be8aff0ac904e600b80d595c215c205bc531016a15ec00b801b002a00642868afb02b203a409c40b58aa22e3429f407f86960e541eb4053829a074c029807f12721ed4407407f80a62f9c0e987b50e85014e5f381e30e8a074c0a68939101e04940a681e302e6075c0e980b704ea05240a580b508d20a2406a807f03ea2bb40298c39181e0e340a7405380a605ca0ebc3ad04ce280405b41d58f761cc411887da837313640dc8a8c83a706a40b9c1e302e60cac0e986fb151e131c23681e306562acc37c41d386560ed41b08c1315021c120b9c61b03c62f9c3a281d316021ea40a6812504622a7426381e302e62de40b2882d0e7a20ba0b9c17303c605341da82df09ce05941d2882d04aa20aa0e9c1e3102106e604381e906b101860dc81ec805f00bc03040a5814a11fc60f41cd89ba13da0dbc0cd0d01016602c899a836b033c1a1417b859a0c84125410994e628a40848968823b0a6413a410b94de29fc17b8a2a820b1ec402e864e81ff0d84042844307b6066c33e8aa880f324b407f810b020a267a039c0cd0c45010621f8bfa8043175c2ef81b7036a133c2498041055e00843ee85dd06d22c140f4817b0bb2190c2ea802d0d660ce403940418bb606dc0da84c70bae177c0108c170bba0da40e68079023a010203cc5df0bae0abc0da84cf0926176403c825d163a13645a782130bf2010c4e741cd8bbe2f9c2d541b78bbe001c2e341b5953a177a0c0c047051100860c0835d036e17540db818106b6176c0d681b5031a025c60281a3051600820e2c33f13bd06de0e2800103020d6c19e8129036e0cf40e281ad000204a40e6833503460a2c13c41cd812e06d40e281ad03460a2c0c68021867a04a45fe802101e20b4a0e2c341036b06041ae835b036a0b842f541c1855a2f2a0dac1b5067a06041ad812900022bfc0dbc5ff055a2a7427284bd067e277c0b5814c836b06041ad81b515fe176a0dac35d0ba9060658c83bf067a04a45f440738b9217a40038097030203dc03985e7003e0efc2c585d3069205640da41818bd207040db8181007907061958096836f2a74263849908722ffc01e41b5941a16b20c0c0ed012d01ce2f48073067a093c07b4073803e17a41da833d02522a742638c1b0bc2134422484cf0926131454884f109de174c00085e300e60604396410d83e6020c58140c3893203b4599405380a6049204bc5a7018606d42d180970b35030e2d381b50b46078c0038a9d09a2112401e899d0b260d142d381b50b46078c0038a9d099e124c0db818d09da0704023815101ae04340618935048608f410241c19636167c2d0810d149506de2c385a7036a168c0f18007007a12842ce41b58b4e2bc4263803d0b3206d45df8597035a166c1b282290b2628342d241b58b4e167457884cf01e6167a0d2c3c3079a133c2498b130fba0abc1b78bbd058103d623a847308da108425a848f085901ee03d80f482f70f0c402415f86c6102a0aec365188d018e1be806282ab0d94106415182a21ba437b81c301ee0d841da86cb15ba041a0a8c6bf0dee05540d6815101ee267435683bf0db224e41fb86f482ab1bdc0a886eb0fbe2a7430684c708da) (q (ReplayFast.packedGroup 6 0x37607b863f0ce21f7c0d688a681b300cc04c814c804f00cc03880f701320ed40138011020e131c25380d906ba216457f81ad0f72045c01940d980222182038c09900660ed40a68107098a133c25e8a91092601c40ff8431145e0d6c2ab8a0b0ce203841578a4116260b045ad80cb022501c60198099029a041c26382dd076a01c4253409981b203dc019805301b200cc1da8107097a042c04c843101ee0d8401983bf020e133c24984c51522001c08885130c3e1d4c18f8349019a00043b580dd0e5904460888033020e133c24980cd16260382088ca0d0cad026601980d9021602640d78a0b0066041c263846d0ece04445d0876a82230de40af40998066036408384bd098e001c07b83b5022210c41b087c9141a0262088c31f1601042e5f380f681b300cc0858107098e10e406c801f0222054407481750066041c263843902a22a7c1d1801f05b200cc0e1864b022e00041108302822f04c432b4111820e131c1da863313a21ee43e48525020e134422484cf0926131454880010f9e0334396819b01bb04ec06e40d9803e00cc06c861f15ca038206cc01f0066038449c80d91595042e16e812081af024413e403390521f541dd886302d600cc45c855901ae19cc066810b022203dc15684e711860d6c5b983d7096a135c55480870892121c1cd8afb033607ac09d411190c620a40b584e70021042e3b980d70ce603343ea83bb17a203dc0a880e9096e1a2422188a1087205d402e81ad1151035e01988b910521f541dd886302d6042c3b9801f055a03dc1b180ef01ad042e4318939006622e441487d50776218c461801101ee0d6c15684b5090e042c0f4838901760a5c337410b806622e454580e0821324e401340338faa00cc58b8862806700cc3b9815101d219cc1dd868302122282019c7d510c624e4085809100660612085c8c3021222841ae83bb0ce610c423783f1115226cc019c03302d620a2084c00110c500ce00088a10552139c46f88c30ce60d7401987d48143011405040f9800e2eea01dc3c113c20f4c2508650806b2f6c1614029838600440148011180a1f1c1dd888717ca043a014c89706ba21c2013c0290023004401383af17d9009e6028382802306ac49b8011006a009c4bf8313046e0af2013c011056a00040138c0f126e00d401d8237038606cc01c8283021625ac6188127022100ee58781f9010500d649b8233057a0eac0d581170391004649b82ed03560b841d7818f02360b5c1d380f90022053401a8001038500460e4893705ba00e40d982830296055c00881cd12d608ec3f68619007604220e6c2af01c10046543896f134a00420dcc2af0cb9062e0d6828280431c7c01086c2824304843d340b5816a06e448340b5839a00e408384c708721fd40c5871513da03b41ad816f110602d448641cd80a600e20c5c7f50372241c3c8803906c6062a0dcc0390fea070c0d688eb03862bfc3ef8692812f03bc04b41b583760e720d2c001068106360008b8d0681062e4f68714830306c40e1416782ce21da0b9c76315c61d620afc15f0ea5059e18687bc82bf218c07b818b0f71005600a81a482bb0054499405b802a016a0a7c01516d900fe00a803e827b0054566413b802a25e209cc01507c1047600a8a34823300542694113802a0f7a012c0150049035600a83fc819300542014003802a000a050c015086902661888858812f0d8c17240598f062f9c478403d8d361f7c47940218e0e1f7c30a401b807a0084302801b0c060d6c050401b803617c457f81ad00b1006e00d86010042181401e83bb06ba07ac25a8487151a17f2010c021019217c401e83bb012e15344c781150b660d941eb8433180a180c0fe85a6812f008406485f10072025c1b285b3141a174204bc021127200f41dd801b019218041eb84330be210c455d833d0b66035404b8b9101d22a7c0ac80990d0605a40b38119027503562d9803d077610c424d815f0c05032601080c915fe180c06a811f0b661a541b185d102d6006c300803d07762e4406bc3d7096a10fc243879303210356064801b0326063c2e8808d1845032606485f7007a24e42d981ad0c061a541b182e503420d3c2e840c98b2200f402e801b0c022d2c2e8847502d610fc0ba84e7019216ca02cc18d00b1032607485a68037008401e83bb000217c400d80c90b660d941eb844901a206d425b85a681a318b405440c98042006c1708939031a174402c8b731366060408e401b804200042f8803d0776180c1b080d10b66006c2538431091e111407680c88037000401e8231003503463018021000217c401e80ef06c20eec222801280b3035c0da805881330f1426b867515462afc302836901a101fe5b480da80cb2e74258848f15dd006e2f886030c0a019400d85f680cb180c302835b0c0a17f40c08b1b00c9006e04c8a2c80331f8c6218640802f2a742628a91098e1204236801700130ac41b784e4800b00240028112802f00541ff80170fce04f413182650005005e00a826d04b609641f0401580fe0054263810700fe00542638016802b005403f8107002a01fc00bc17307a1005600c8015002e1064287807f17ce07344f7852e8033006400a84810832074c03f81cd046214a40dc852a8033148c00ac01b002a005c00c81ad0a95006600b8015003600640ff807f04d610e424c816f0742) (ReplayFast.packedGroup 6 0x4940f18107098e260450681af0f7a03e45ce8253021a0082097cae1004104960f1863f06b616c2084c29f004100f60928be7007a04240428754824b2f9c0848173035e1d5a084c109026604bc0928107099e124c5f38073189d04ce097813306820cf40d0808100022f9c0138125020e133c24984c508ee131c2408007026b008457484e500c2261c312406184ba07645628061151504ce09781330042049408384cf0926131c16e83b5094e116c0be4133834a04be097810905ba014c5f38007020e05ac580831506f200845b58780825f2c5c0d78053020e12f4010816b17ce0ed4218836116d61dda084c109024a001c5f384e1025e0494098c107098e11b4081c001020504be31087df0e6104260298109024f2e34010410980a605ac0e0810682072e8401040e395b6041a065cba10cb5029640380cb0d46038c47c805d0149038e09387a101c6008406583bb098604242538102824f032c35183bb01c60084485812f024e12ea097c0cb0d46029648580e300420d1c42984c311262ed405240e39126032c261885302d6242c403812f01c6000409388e0825f0eec62440e381961a8c07180010cf61e82081c4430205049e4498127127214f2093c6a300ba06bc47c410991c2247c0d084c3004e242c155825d091a0b0c0f4849112f611ec562803881c704d41de40cb9126214c0b58b8d0322008404380cb12162b8424484491839032e08485610196135c55f8c1f1215032e065889310a6038c085853c822f0eec26b411380020082084c2af1215040e25b872481c7283442940cb97121e82060c107002d00f6263810700a500ee25c8662802f053406c82d9002e24dc08484bf030e00f40e5861314ad005e06c80c1003e0b6408b831b066a00ec1e684cd084e133c2498113098e11b40108ba1107a0ed425e8431024e1d1c002822107462de40814005804204cc07480e3000a18dc58e80cb002d049e0108ba10d9d044e06c81170226048617f81f30421045e58a80d88227070c06c40c181b2030425f814c8183030406c4111926e2c52081c7ab17021eb206cc0530147028c0138843151e133c24982af0d6606bc41840c59086053460b82f51031028e09780a310322bc426384cf0902124c41d874d049a20c40008021163a03144d040a390322bc4263883b029a08c45ce80208027004c435409d8002220204cca9d099e124c263848100b3304458e8afb013a1a1a01ec027007a0c8c3af403d804e05e401c402180b20084051803d029a18b442440598146014c01ec03d00b20d7c0814059807a028c01080590132222457f80d880b30164010803d067a028c081835b01b2042e03d80e1817605ac629866f028e02344a44099807a0cf412780a280b300f419e802101521d6a01ec03d00b21d6c0518059004202643168be7111102664458059807a00840548021013200f40518107099e18b402c80e117ce03cc48040e1804218b43cb82dd01462b8c07041038b62028a04cc03d004227bc05181af01322efa01ec03d1416008201ec1030146041c263803d0216283446d83110c7d042e3e0831110d100f601e89148207028c01080f795fe070a051c8010206245c05180f680830d842328041016d03de426888d0216246c0818917059e03dc46e836108c9042e506880101ee2374081891706c22bd43cd410382062234082cad50021040e01080d1111903de446802115fe245c1db80f712721e6c1b18a99100103de0108a0b015100f65068888806b0c6c4ba402180421a7440080cd006a23d402e895b120900d601e80350042223407b884d141a06b44a040f78d3a033422f8c49120900d601e80210d3a223422f891b00221e6c1af8034807b117c010869d007a245c48d835b0c1e055c44685f508be1a741ad84a7091e0f5c21082cf019a15e40958145022a2b445eb884d07b62dcc16280871136136a01ec021122e223401e879b141a213201ec0210d3a117c1b180359882183a010c035004200f407b81030d322f9c50686268207041c2678493019a283458980e192022f9c3c6403d81ee041c26784930cbe033401e40218042197c0668af1099e124c01ecb1310fd008601a845f0042069c0138af1099e124c49c81ad007a03340568b1311a100f633c86270cd21a3a010c035077e0384010803d0cf22f8c1b28627141a193201ec0210fbe20e42d88a0d118d008616e833d03fe068c0138af1177e133c2688493089200f406687df130e0b242b38243027a0d9c25b8020807b2bc4267868501e61a3a01ac0e108be053408384c7006a040c00884a7021606b401e810506be189a085c14d020e131c22f810b020a1e644e888da82171a6c1ae8678820b0b740a68107098e117c3ef82390f0606b406c4103829a041c263865f11161f7c1148875035a21a201ac14d020e131c22f84a70252040c1ad869b019a240c01a4103829a041c26784930d32033461940e188be1f04081814d0c7e041c26384a701c20d6c00887fa820718e406687c10f5e041c26884490336283439b81590d8503de092884881c318fc1af873681bb0d6c08140d9867a04a4580835d0ef221a400888d881330f9c4a283630ef101fe082883a80e301fc452406584ce04b2019c2ad00c9009e0198099004e01c407b83b501b2041c263801f094e054c06e835f0c3e1cbc3ef81ad0ecd)))) (q (q (ReplayFast.packedGroup 6 0x12c3f98107098a11dc26684a50056200c1e080170076009c19d81bb00920b2c1d783a703920bec53980f1187a0a22024c02706822f2401081f300020c2a002c0170076012c015802505b22a7426384cd099e11b421384930386192c0248b01009a01643f287eb000a191c60b4059974209b40108253017d012601d804903860b640138b1505fe00ac0e5818b042d01360258049004e192c00b802b153a131423b873b0e660e4439a4017809600ac012803d000e0c9400b80491005012e0158025007a012c026805901d201e4035807280f300f42f98175134610fc0c484d1020d01ce037802500b203a4026804b007a2a740cb84c7099e01fc21c8493153e0e8c0398079182e0abc2fc8b5b170a010c0ae40798d2201744744073807a012c1a080e31626027439c4059809a012c0158025007a1e743148785064a1282026c04b007a01343ae8341034200ac034803b00020d040d080c1099e124c2628477098e12040138081067a04d2026c04b06820684015833b00d200f401d802501d201340008739056a2842026c1a1004e071c4478a0503762202025c04b004a03a401d8341009a041c263843902de0e8c16c822100a700840908b1480970d0405681ad00562a74267849303fe00ec19e8025007a012c3c386230a2e01cc1e0898706922c04164815b027a0d9a025c02b153a134422484cf092607fc01d833d007a1f7c31584f31602002402583e301a900ae602803d00a600ac051803b068215341b9869f066e2d8c31e8985075204b440c4053980a00f401580a30076068457884c7090225ec0f481f300421ce421e403780421ce41498c1f04ad00ae6028107098e10e401b816b00a600ec1b98971004200ac4bd81e902ca133c2498481007a01640b887c280b300f450581af00b100ae029803b06e625c4010803712f607a42a6816b079630145e08c51024600ac05e8007004a00f405981af013201e2029c03702d6041c2638c05007a0ed402982a3094d014e01d808500a60dcc1e58007126e08b4536842b07b629a2029c03b12f60dcc01b83cb05b605dc02940858796052c01d838d068208b461280b1011e1032029c63d06320cdc5534037806e301401d83cb05b60ecc129810700a6021419b818d050d02160c68534806f00ec6028037010a00ec16d83cb0766094c08384c708da301401e82af04da23a2042c03b180a041c16d83cb0766094c02982ef067a25ec14e8b09099e124c16182c10086131423b8a91007a0efc5be8b5b06e22204245814f04f5014e2638481007a014a01bc2db07960ecc1298107098e120401e803700a700844bd81e90e720a4201dc053029a041c26781e7010a032401d81ad0f7a03cc3df403b80a6079c04280c9035a014c0448085029a041c2628a910196199460281b90075032e042814d020e133c24987df019a2c4c43940c9805208aa042c08903ce014c008808501921f5c5fc805d045e0d7c1b2867e819304c40a6408580a6004404481e7029a041c2678493010a00040d6802108b6188c1af868a810b014c00881e7010a1352044c2e100a5021604281ad00a502160e1805380a600f404286a102522a742678493015e2422042c085011204a454e80c3899e124c01e80af110102260948a9d098a2a4425e83bf029a05ac04480210e5a277c19f83ce811302140948a9d099e124c2638001015e00f41da8c1b11a502160a68129153a131454884bd00a600f45df84af0cc205ac0008021038a1cb2029c14d00a60214044810702d6049c25e803d16d6277c46981eb12110226085814c810b014c505803d076a053408384c71122306c4354053829a02a4083803d048e22441af875c804b014c0428105010a032408987fd055a03240618053010a2bc45a78a93098e133c10c83690902124c58e8043019607a4148829504ca02242128025035e1422065c1ad160a02a430840c3818603260e180528187014c0568a9d099e124c0428001016b116c01040ad800e0132029c03d015a1bf404286d3000e2c04138835d00a502b65788085007a131c23681af02061c22042c03d0dc203dc05a8085002e041c30584cf0926009c0d680ad0db5021607b8084816b03dc0d380858d7a182c3ef86dc80a72834391404d8346005a01ec053020e131c04280cb007a1eec01e80f90196030c4338a9d099e124c15789870cb2013443680090a82131c24c82c701920f9445b8c1501be06d400a403d807a03e406580c3029a04340b58a9d099e124c26384ad09022dcc0c78087022a046c06e899507b60d040268091016a307c010411b91aa2b841578021130e2cfc33f410d82da2dca01ec03d141a014a07cc00700a5030e0298007160200f4065834101f20d6c1b0828d0256043406181d50c7d043638082310db5030e08384c7000e030a07cc0cb020e12f41da80210b62275407c83b5020e12f44ea84c7000e032c3dd80c30db503e61ad803d020e05ac50682ad17962332065c10d007a078c0038107098e03e409981430236030c24c8ba302d6032c00080211292021c26c871682670434065807b18a5043609981e3020e131c06580f9000e043460a413386b616c40f1412583922a9c4bd40cb835e078c01e8125141628340ab81e3020e134422484c708da04cc010819b019a032a099c1f318a504960a5803c821b03b437240f9807a) (ReplayFast.packedGroup 6 0x9a06bc1d1004d00360068026819f0c9c01340c5865a009a060c1bb004d00861528020815b0a9c010409183e60082008c0910041000600883690186265c0004011815a15840388bf700222a8a056c0c315aa0002038c071015a00f400880cd130e124c22380b5896e00aa056c0ad00120d7c01e8001018501c601b80b500e2002205ac35d06b6037c57f800480e301c40028363007a02b649c80c280e300dc57f80df06ca00f456a80c280230abc078400180120044002856106b601c401b84a7091e02d40388011000a00240608115125e0da42b0835b089a127401b8001015a03345d1831b01fd01c603880c1831e05ac0604071822a030406289c30042011c05f8009002200141678b7301c2021c03880de818b008c15d8b73018102f602e895a816f037c0658127026d02b606f80e5024e02b407180dd055e0b0c24b8449016312dc02640ad815a001449c8028815b05ac16e80b1077610c40568444816304342738100815b03b402640a3819a0322047c54d007101fe06f80ef01c501de11f8026808f00d42b08009000a0d6c00d806500ee011c03f802680ef0aa44d98106808f002401a8561000a0d6c032844d09560b3c0238b1b00ed011e56180468113049c62480dc80ef002425a84870042041c03b808901ba036c08a8b2301ed02260108009096a121c4cc808901c901fe25a849316a21acc093406580020ad4011806198a6052a00dc1af003601fc00d80e5003600d42b080d701ee0024010810715cd006e0048035000a0b3c1ad856100c2019400d8035000a030c042831b1156016200dc08f0186023c0428009006a00142b0835b059e018404784b5086204a4243810f13320da407f8021019e006c222820901da047c0c1408f806a1584004800506b60b3c030806582d60194010810701120084004807701be12140f584ab164e0d2a044c117157e2ed4570406180120374078844d022e12ac55f80f302d60194010810701fa036c0ca8294806b06b40144009806a04c40044035806a03640d780bc806b001431f8089006a03140518361022e2afc0588b73171a021c0974035876e0d84253848f016e11240518009025602b408c80cd021e0b140cd8369047604740ab80350725002609a80c5017a002403080fb019a18fc1dd8b511636301a030c0bd0342009c0ff80090c7e0eec58d81ad0042028c0818060801304d406280bd019a002431f83bb035a040c62480a28013033404780bd01b2044c01380470232002421d411388460eec31f4061878e129c15984d708f22a8c55f8060817b02f40998113020504ce09880bd026600840868001011100260ac8008826b02a404440bd8c7e02f44ae805b014504ce05e8457017a04cc019810c8267044c098c0110111044e04780fb0c7e2bfc0628113014b033409b4005800a0292096c005135100660028018825300146164031800a00c200dc0050035049e00281b680ef001403b40b9800a02e2036c00500d9048e00281fa812b001404a4039800a00e2090c00503ed047e0028c30823700142354119800a0c1a089c0050c390436002853c821700141c04107800a1052081c005123d040600288e081fb001423340fb800a2ac207cc00511dd03de002884681e7001444340f1800a1fe2074c005119d0396002883481c700143bf40df800a1f8a06ec00511ad036600288e481ab001430c40cb800a1a02064c0050c5d031600286a8818700143e340c1800a1eda05fc0050fdd02f600288fe8163001442b40ad800a160a051c0051221027e0028330813b00144204099800a1e2a047c0050f4902260028896810b00144384081800a1d8a03fc005103901e6002887c80e700143a8406b800a199a02cc0050dcd01360028702809700143ca4049800a1c6201ec0050e7d00ee00286b8806f0014320402b800a1b22012c0050d2d007e002870e802b00143464013800a15b2004c0050e55001e1338020800b06040028013141600ac012803d0012001c192884e801300240108a9d099e124c1df8015007a0f3c156886b0d66009c0d48877182208045a74009802a00f44358009055e2202004c025002a00ac01e888f15be133c24984c508ee131c21c84cd077e027c1e780090f861acc013801f02de0e8c0b488810f8a17e416380cf0231007e00a803d0a9200ac447802501ca22043e2801f019e2fe42ed820910ed007e13087e10402090409c825f05aa06f40cf4013803e004c00a803d1031007e0808013800a00ec316803d0026001c00a816711020fa40834013800a27bc0d7803d002a041c25e83b500261d7200ac03b002a18b40024015802a00ac012801f030e00dc59c8958806f007c00a803b030e00ac012818f075e03ec1aa837f07b9007e01d801501fa00940c3838d0b1d005e08f8ba502c2063c1d78441011a064a00ac00502d6237c01e8015020e131c240816b0322021c0d48036802b005406c816b00560cec0128027065e005c1d3838302fe30f44424017800a00ec00a80d9020e131c240816b007a005c1a981e911be06440108739187d005e002801501b205ac0128027065e00f41b488df0e72139200ac01f000b0d040d88015000a041c01e80c30cc1001601d8015141a001200ac03d018a001601e804b000a1ec40028081009600f401588030a5a005c3f98049039e0052024c03d000a)) (q (ReplayFast.packedGroup 6 0x140018101076e01dc02d40018002000c08080a9000900060008059000600144558084800700240058003004a003c06440038012001c1568003000a005c057835103b1003e0078007055a000c00283b706c610c455d880908f203bc5bf816e802f0edc02583630c750026005801301e601ac00382ad000609741e38b3b015d001e00b8015001201ec00381030122008c3048020802f0054004807b001e00141db801718922f440254017800a0054005800900f6003c5e880a2801f002c02440098186002c00a81a1000600141db812900d603cc00b80af078e2d442478491092e0d6c21c845908f61124004805504fe2dfc0cd809112f605c40b7806900ae003c013400b8016007400d8011002a00c40158375005d00c600a81a100360494001821f055a2954043809b002a09ac144806f136201f44de804f00be2e0c203401d803600540d08003101a05244c0802b0fa2087c156828914e1006e00a8009003600141ad82cf0022000c0798081025a04a421b82e913ce2dfa001c003002200740028033000600440188085006f06bc00a4031803a0104002401d8006002e00880c28007000c0008013007600141db808506c210c402c80fd0889000e01d8101000a000c1db83d7089200f4049800b0146066a005c03d01da038c00583b7003a2d7403f821b02c5007600582150141000e01d8101000a0edc0018431006e03bc22240038076040400283b700060f5c22481270161000e01d8101001600141db8003089a00c45af8b9f093a0854021819d03320dec08a893f08a2125400e871d170e023c004401d842a035c06d809f05e2043a001c03b0202001400e800b076e0f5c5af8b9f0892108410a819d014e02ac028805d01ce000c0cd8045018d01761db844d093a2d7c09f814108ca0fbc02282d1080100ee02e80050076018c0328061091e00f40908c1480cb00141b1812105d5018e02e849f0926126c00283b700ea018602580af0191012600283b7016900ee02e80150342035c0028015034203141db803b00920d8c3b7405d802a0684002801300ba031402c405d802a068400980f3018200e4030800912f6005c02e812903d213a2030c013000200141f5805880bb018c015405b8ede02e45ae40538ede0372015c0070122020c011c091004500a6015803b0092013408f83bb06ca1dba011c0070211007e157804a802b005400f80730185007e5fa8029006e0334046401580520054039805300f1005602d8bf5005201b4011801f0029008e4ae80670045016e014805b0026014e4ae805280b7004c03c405380b603ca00fc4a70886033425b801e806703b402c403181d605ec5cf80e1011500a6014803106ca02641ea80330192048c0258b21055e028c07a403380e60202018c031005200cc0398094806701c4018802901c602ec05b4029806200cc014810c806700c4009808506c204440024031806200141b180330132014c0404033806200141ad8009002601e4019809100c1014e025800506c601cc029403195fe00c403880f300f201ac02e8b74806301cc018800906be004c04c804b00a7032405180bd00e100c60d1828315fe00c40928053010e30140388039023603040324087855a087c53840658096009402e80a4806324dc0d18c05020a0724141803900b2033c53980c101e5005e066806a802701ec0828005127200241ad80170002004c1d88191010e0274002835b076e0f5c21080650fa603e2009c105127200c403d8017000a00241ad80010026027600a895d0047016c0124013800a00241ad83b7096a124c1eb842100020b3c4c380cd178a0aa4009802305f2021c0564013819a0f5c210812b002602740b58b73031e021c08a80a711362c42032c00506b60edc625404780ee1dba018c0ff006205ac0c7811500ca021c0828005127200241ad83b7002e02fc218846f0002011c05d8b4b01d102fe1ad8396806301940438105000a24e4004835b076e005c000807b00620f5c156843f17a60a3a03dc939008d019649c8009020a00145b98193022a019403d40bb81d20174065408b81160022059c11f01a902a60908aac80e7005c068801180e6005c002801102420d8c1db843109360e7c15684b5092630ac147408d989203c2039c017015218b400280b3035e0234039816b00220ab40c88087090501ce00b8072816700f400b82dd02020484049408d802e026400f80a90c5a0234002817b0071023600b8099002202a4316897b000a08940f482ad06c602fc07783d707f22a82008c011016501ee0728bd6802f01ec0828005002e0024167808d00220edc0858191076200840f4851c811b02344df807b011a0414002800902162dcc05d80e583d6039205dc2cf076e1472046c087020a001403d808d055a02ec085801b13f203a205dc2ad131e0b8c4cb803903d20da41e284eb15f50236082800506c20234004899700020da41cd8116811b04140028361011a2afc08b8000811b07ac57d407b927201ec05d866f011a02ca07fc93900c901fe22680ff08c6081c03f40ff876e1134049846301be00f40aa803681fb0014076800102410356026803b005626bc06a40f7877600dc00c80cd1245025e06f809701c503860f4897b007102d6000803d006e033403884a7088602d206dc1cf037d027e0e7809e804f076c01340d983ba) (q (ReplayFast.packedGroup 3 0xdc001800500020eec003800b01f6002416c804b0192007c03082a109221fb41b48c0508b211ec2518353007200b4060836f06360f2406c8029001a00fa005c05b00a5001e01b800500160024003400b80ee038a004c037000600141b280dd024e032c0578497089212dc05940078776000c253848f00c200dc00183bb07ae112400280b3096e01dc0934005802a069c000400385c2000600a81a90002002c0088009000600141db8088800300040058011000d00060008005018a004c02c400b801603cc0048005076e011a005c003010900260008005018a000c1b0804c8003000c0028015000201ec0088097000f) (ReplayFast.packedGroup 1 0x6000400a8937162a00d2001c03700060014003807101e2037c00c8077008e03dc0698924800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19644 : (runProg 6 (evenMask 217) (s19644,get4 s19644 0) p19644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h31 h32 h44 h46 h48 h63 h64 h66 h84 h90 h98 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s19644 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5395 u90 90) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1927,(R (R Z7530 u28 28) u82 82),Z1927,Z1927⟩,Z3386,(R Z4881 u124 124)⟩,⟨⟨(R (R Z593 u68 68) u74 74),(R (R Z5553 u29 29) u107 107),(R (R Z593 u68 68) u74 74),(R (R Z593 u68 68) u74 74)⟩,⟨Z2283,Z7846,Z2283,Z2283⟩,Z3735,(R Z5010 u124 124)⟩,⟨⟨Z973,(R Z5790 u107 107),Z973,Z973⟩,Z2647,Z4107,(R Z5144 u84 84)⟩,⟨⟨(R Z1390 u95 95),(R (R (R Z6955 u44 44) u70 70) u82 82),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u120 Z2910 120),(R Z4703 u124 124),(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z5446 u27 27),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u7 Z1995 7),(R (R Z7593 u28 28) u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3458,Z4926⟩,⟨⟨Z657,(R Z5661 u124 124),Z657,Z657⟩,(R (R Z2344 u110 110) u125 125),Z3784,Z5043⟩,⟨⟨Z1064,(R Z5864 u124 124),Z1064,Z1064⟩,Z2670,(R Z4247 u124 124),(R Z5178 u84 84)⟩,⟨⟨(R u98 Z1749 98),(R (R Z7084 u74 74) u82 82),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u57 Z2946 57),(R Z4760 u84 84),(R Z5301 u124 124)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5471 u27 27) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u48 Z2045 48),(R Z7684 u44 44),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3613,(R (R Z4950 u90 90) u124 124)⟩,⟨⟨(R u71 Z749 71),(R Z5700 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),Z3837,(R (R (R Z5079 u84 84) u90 90) u107 107)⟩,⟨⟨(R Z1102 u30 30),(R (R Z6801 u68 68) u82 82),(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2731,(R Z4377 u29 29),(R (R Z5208 u27 27) u29 29)⟩,⟨⟨Z1788,(R Z7287 u44 44),Z1788,Z1788⟩,(R u57 Z3020 57),(R Z4793 u90 90),(R (R Z5332 u29 29) u90 90)⟩⟩,⟨⟨⟨Z493,(R Z5528 u29 29),Z493,Z493⟩,⟨(R u57 Z2099 57),(R Z7761 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3672,(R Z4973 u29 29)⟩,⟨⟨(R u1 Z817 1),(R Z5741 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2573,Z3878,(R (R Z5109 u29 29) u84 84)⟩,⟨⟨(R u120 Z1224 120),(R (R Z6843 u28 28) u68 68),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u62 Z2789 62),Z4537,(R Z5231 u29 29)⟩,⟨⟨(R u98 Z1846 98),Z7487,(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z3319,Z4838,(R Z5369 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5408 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1948 u46 46),(R Z7559 u82 82),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3415,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R (R Z620 u15 15) u29 29),(R Z5560 u29 29),(R (R Z620 u15 15) u29 29),(R (R Z620 u15 15) u29 29)⟩,(R (R (R Z2293 u107 107) u112 112) u124 124),Z3741,Z5016⟩,⟨⟨Z980,(R Z5803 u107 107),Z980,Z980⟩,Z2656,(R Z4149 u84 84),(R Z5151 u84 84)⟩,⟨⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R Z6998 u28 28) u70 70),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,(R u120 Z2914 120),(R Z4735 u90 90),Z5273⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5452 u27 27) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z2010 71),(R Z7614 u44 44),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3519,Z4931⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5670 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z2401,Z3800,(R Z5052 u124 124)⟩,⟨⟨(R (R Z1075 u69 69) u81 81),(R (R (R Z6734 u68 68) u74 74) u82 82),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,Z2680,(R (R Z4279 u90 90) u107 107),(R (R Z5185 u84 84) u124 124)⟩,⟨⟨(R u98 (R u66 Z1753 66) 98),(R Z7115 u74 74),(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,(R u121 Z2956 121),(R Z4768 u90 90),(R (R Z5316 u27 27) u90 90)⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z5482 u27 27),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 Z2062 120),(R Z7695 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3619,(R Z4956 u27 27)⟩,⟨⟨(R u48 Z771 48),Z5711,(R u48 Z771 48),(R u48 Z771 48)⟩,(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),Z3860,(R (R (R Z5086 u84 84) u90 90) u124 124)⟩,⟨⟨(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),(R (R Z6805 u68 68) u82 82),(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118)⟩,(R Z2743 u61 61),(R Z4397 u29 29),(R (R Z5213 u27 27) u107 107)⟩,⟨⟨(R (R (R Z1815 u67 67) u97 97) u107 107),(R (R Z7358 u28 28) u44 44),(R (R (R Z1815 u67 67) u97 97) u107 107),(R (R (R Z1815 u67 67) u97 97) u107 107)⟩,(R u57 Z3032 57),(R Z4801 u27 27),(R Z5352 u90 90)⟩⟩,⟨⟨⟨Z525,(R Z5534 u29 29),Z525,Z525⟩,⟨(R (R (R Z2131 u73 73) u97 97) u107 107),(R Z7766 u28 28),(R (R (R Z2131 u73 73) u97 97) u107 107),(R (R (R Z2131 u73 73) u97 97) u107 107)⟩,Z3691,Z4991⟩,⟨⟨Z875,(R Z5755 u107 107),Z875,Z875⟩,(R Z2585 u34 34),Z3882,(R Z5127 u84 84)⟩,⟨⟨(R u57 Z1245 57),(R (R Z6865 u44 44) u68 68),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2825,Z4567,(R Z5249 u107 107)⟩,⟨⟨Z1871,(R (R Z7497 u44 44) u82 82),Z1871,Z1871⟩,Z3337,(R Z4847 u124 124),(R Z5376 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u2 2),(R (R Z5420 u27 27) u29 29),(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R (R (R Z1974 u70 70) u110 110) u118 118),(R Z7564 u82 82),(R (R (R Z1974 u70 70) u110 110) u118 118),(R (R (R Z1974 u70 70) u110 110) u118 118)⟩,Z3441,(R Z4911 u84 84)⟩,⟨⟨Z635,(R Z5573 u29 29),Z635,Z635⟩,(R (R Z2316 u46 46) u61 61),Z3760,(R Z5023 u107 107)⟩,⟨⟨Z989,(R (R Z5812 u107 107) u124 124),Z989,Z989⟩,Z2661,(R Z4199 u29 29),(R (R Z5157 u84 84) u107 107)⟩,⟨⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z7028 u70 70),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,(R u128 (R u120 Z2924 120) 128),(R Z4749 u124 124),(R Z5280 u107 107)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z5458 u27 27),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z2019 71),(R Z7628 u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3531,(R (R Z4937 u27 27) u90 90)⟩,⟨⟨(R (R (R Z702 u70 70) u94 94) u110 110),(R Z5676 u107 107),(R (R (R Z702 u70 70) u94 94) u110 110),(R (R (R Z702 u70 70) u94 94) u110 110)⟩,(R u63 (R u48 Z2409 48) 63),Z3806,(R Z5063 u84 84)⟩,⟨⟨Z1088,(R (R Z6779 u68 68) u82 82),Z1088,Z1088⟩,(R Z2691 u56 56),(R (R Z4307 u90 90) u124 124),(R Z5197 u90 90)⟩,⟨⟨(R u98 (R u66 Z1757 66) 98),(R Z7155 u74 74),(R u98 (R u66 Z1757 66) 98),(R u98 (R u66 Z1757 66) 98)⟩,(R u121 Z2963 121),Z4778,(R (R Z5321 u27 27) u90 90)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z5495 u27 27),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z2078 u112 112),(R Z7749 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3645,(R Z4961 u27 27)⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z5717 u107 107),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,(R u57 Z2516 57),Z3864,(R (R (R Z5093 u27 27) u84 84) u107 107)⟩,⟨⟨(R u71 Z1167 71),(R (R Z6814 u44 44) u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2764,(R (R Z4415 u29 29) u124 124),(R (R Z5220 u27 27) u124 124)⟩,⟨⟨Z1824,(R Z7409 u82 82),Z1824,Z1824⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z4811 u27 27) u124 124),(R Z5357 u90 90)⟩⟩,⟨⟨⟨Z547,(R (R Z5540 u29 29) u124 124),Z547,Z547⟩,⟨(R (R (R Z2162 u34 34) u44 44) u46 46),(R Z7827 u44 44),(R (R (R Z2162 u34 34) u44 44) u46 46),(R (R (R Z2162 u34 34) u44 44) u46 46)⟩,Z3712,Z4998⟩,⟨⟨Z917,Z5762,Z917,Z917⟩,Z2619,Z4003,(R Z5132 u84 84)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R (R Z6879 u44 44) u68 68),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R (R Z2848 u23 23) u56 56),(R (R Z4615 u107 107) u124 124),Z5254⟩,⟨⟨Z1900,(R (R Z7502 u28 28) u82 82),Z1900,Z1900⟩,Z3359,(R Z4857 u124 124),(R (R Z5382 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5425 u27 27) u29 29),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1987 7),Z7586,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3452,(R (R Z4919 u84 84) u124 124)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z5653,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z2334,Z3776,Z5030⟩,⟨⟨(R (R Z1049 u23 23) u29 29),(R Z5830 u124 124),(R (R Z1049 u23 23) u29 29),(R (R Z1049 u23 23) u29 29)⟩,Z2665,Z4215,(R (R (R Z5163 u84 84) u107 107) u124 124)⟩,⟨⟨(R u32 (R u31 Z1614 31) 32),(R (R Z7064 u44 44) u74 74),(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,(R u57 Z2939 57),(R (R Z4754 u29 29) u84 84),Z5288⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5465 u27 27),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z2024,(R (R Z7648 u28 28) u44 44),Z2024,Z2024⟩,Z3564,(R Z4944 u90 90)⟩,⟨⟨(R u71 Z736 71),(R Z5685 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R (R Z2450 u107 107) u112 112) u127 127),Z3824,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R Z1097 u30 30),(R Z6791 u68 68),(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u120 Z2704 120),(R Z4325 u27 27),(R Z5202 u90 90)⟩,⟨⟨Z1767,(R Z7217 u28 28),Z1767,Z1767⟩,(R u62 (R u57 Z2971 57) 62),(R Z4787 u90 90),(R (R Z5328 u29 29) u90 90)⟩⟩,⟨⟨⟨Z453,(R Z5521 u29 29),Z453,Z453⟩,⟨(R u57 Z2091 57),(R Z7753 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3654,(R Z4968 u29 29)⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z5726,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,(R u121 Z2538 121),Z3874,(R (R Z5103 u29 29) u84 84)⟩,⟨⟨(R u32 Z1193 32),(R (R Z6829 u28 28) u68 68),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R (R Z2770 u118 118) u125 125),(R Z4505 u124 124),(R (R Z5226 u29 29) u107 107)⟩,⟨⟨(R (R Z1839 u34 34) u44 44),(R Z7450 u28 28),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,(R u63 Z3228 63),(R Z4818 u29 29),(R (R Z5364 u90 90) u107 107)⟩⟩,⟨⟨⟨Z578,(R Z5546 u29 29),Z578,Z578⟩,⟨(R Z2210 u44 44),Z7840,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3718,Z5004⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R Z5777 u124 124),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,Z2635,(R Z4067 u29 29),(R Z5138 u84 84)⟩,⟨⟨Z1375,(R Z6883 u68 68),Z1375,Z1375⟩,(R u120 Z2857 120),(R Z4641 u124 124),Z5260⟩,⟨⟨(R (R Z1920 u69 69) u97 97),(R (R Z7525 u28 28) u82 82),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z3378,(R Z4868 u107 107),(R (R (R Z5388 u90 90) u107 107) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z5403 u90 90),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1928,(R (R Z7548 u44 44) u82 82),Z1928,Z1928⟩,Z3388,(R Z4892 u124 124)⟩,⟨⟨(R (R Z594 u68 68) u74 74),(R (R Z5554 u29 29) u107 107),(R (R Z594 u68 68) u74 74),(R (R Z594 u68 68) u74 74)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),Z7847,(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,Z3737,(R Z5012 u107 107)⟩,⟨⟨Z974,(R Z5792 u107 107),Z974,Z974⟩,Z2651,(R Z4115 u124 124),(R (R Z5146 u84 84) u124 124)⟩,⟨⟨(R Z1392 u95 95),(R (R Z6961 u28 28) u70 70),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u120 Z2911 120),(R Z4713 u124 124),Z5269⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z5448 u27 27),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u7 Z1996 7),(R Z7594 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3498,Z4927⟩,⟨⟨Z663,Z5664,Z663,Z663⟩,(R (R Z2345 u110 110) u125 125),Z3787,(R Z5045 u124 124)⟩,⟨⟨(R (R Z1070 u69 69) u81 81),(R Z6041 u70 70),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,Z2674,(R (R Z4259 u29 29) u90 90),(R Z5179 u84 84)⟩,⟨⟨(R u98 Z1750 98),(R (R (R Z7085 u28 28) u74 74) u82 82),(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u57 Z2947 57),(R Z4762 u84 84),(R Z5305 u124 124)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5475 u27 27) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u48 Z2048 48),Z7685,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3615,(R (R Z4952 u27 27) u29 29)⟩,⟨⟨(R Z754 u95 95),(R Z5703 u124 124),(R Z754 u95 95),(R Z754 u95 95)⟩,(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),Z3854,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z6802 u44 44) u68 68) u82 82),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,Z2735,(R Z4379 u29 29),(R Z5210 u27 27)⟩,⟨⟨Z1797,(R Z7303 u44 44),Z1797,Z1797⟩,(R u57 Z3021 57),(R Z4794 u90 90),(R (R Z5334 u29 29) u90 90)⟩⟩,⟨⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z5530 u29 29) u124 124),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u57 Z2100 57),(R (R Z7763 u28 28) u44 44),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3675,(R Z4974 u29 29)⟩,⟨⟨Z865,(R Z5745 u124 124),Z865,Z865⟩,(R Z2581 u34 34),Z3879,(R (R Z5110 u29 29) u84 84)⟩,⟨⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z6844 u28 28) u44 44) u68 68),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R u62 Z2790 62),Z4539,(R (R Z5233 u29 29) u124 124)⟩,⟨⟨Z1849,(R Z7490 u82 82),Z1849,Z1849⟩,Z3321,Z4841,(R (R Z5371 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5410 u90 90) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1949 u34 34) u46 46),(R (R Z7561 u44 44) u82 82),(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,Z3422,(R (R Z4907 u29 29) u84 84)⟩,⟨⟨(R Z621 u15 15),(R Z5562 u29 29),(R Z621 u15 15),(R Z621 u15 15)⟩,(R (R Z2294 u112 112) u124 124),Z3756,Z5017⟩,⟨⟨Z982,(R (R Z5805 u107 107) u124 124),Z982,Z982⟩,Z2658,(R Z4151 u84 84),(R Z5152 u84 84)⟩,⟨⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z7019 u70 70),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,(R u128 (R u120 Z2921 120) 128),Z4739,(R Z5275 u124 124)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5454 u27 27),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z2012 71),(R Z7623 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3522,Z4932⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5672 u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u48 Z2402 48),Z3801,(R (R Z5059 u29 29) u84 84)⟩,⟨⟨Z1076,(R (R Z6735 u68 68) u74 74),Z1076,Z1076⟩,Z2681,(R Z4283 u90 90),(R (R Z5188 u84 84) u124 124)⟩,⟨⟨(R u98 (R u66 Z1754 66) 98),(R (R Z7132 u28 28) u74 74),(R u98 (R u66 Z1754 66) 98),(R u98 (R u66 Z1754 66) 98)⟩,(R u121 Z2957 121),(R Z4770 u29 29),(R (R Z5317 u27 27) u90 90)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R Z5484 u27 27),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 Z2068 120),(R Z7727 u44 44),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3620,(R (R Z4957 u27 27) u107 107)⟩,⟨⟨(R u48 Z773 48),Z5712,(R u48 Z773 48),(R u48 Z773 48)⟩,Z2507,Z3861,(R (R Z5090 u27 27) u84 84)⟩,⟨⟨(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118),(R Z6807 u68 68),(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118),(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118)⟩,(R Z2744 u61 61),(R Z4399 u29 29),(R Z5214 u27 27)⟩,⟨⟨(R (R Z1816 u67 67) u107 107),Z7385,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u121 Z3059 121),(R Z4802 u27 27),(R Z5353 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z541 u67 67) u73 73) u107 107),(R Z5536 u29 29),(R (R (R Z541 u67 67) u73 73) u107 107),(R (R (R Z541 u67 67) u73 73) u107 107)⟩,⟨Z2136,(R Z7767 u28 28),Z2136,Z2136⟩,Z3707,Z4994⟩,⟨⟨Z877,(R Z5756 u107 107),Z877,Z877⟩,(R Z2586 u34 34),Z3885,(R Z5128 u84 84)⟩,⟨⟨(R u121 Z1274 121),(R (R Z6874 u44 44) u68 68),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u63 Z2836 63),Z4575,Z5250⟩,⟨⟨Z1879,(R Z7498 u82 82),Z1879,Z1879⟩,Z3341,Z4853,(R Z5377 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),(R (R Z5421 u27 27) u29 29),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R u7 Z1981 7),(R Z7566 u82 82),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3445,(R (R Z4912 u84 84) u107 107)⟩,⟨⟨Z641,(R (R Z5575 u29 29) u124 124),Z641,Z641⟩,(R (R Z2318 u46 46) u61 61),Z3762,(R Z5024 u107 107)⟩,⟨⟨(R Z995 u28 28),Z5823,(R Z995 u28 28),(R Z995 u28 28)⟩,Z2662,Z4205,(R (R Z5159 u84 84) u107 107)⟩,⟨⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z7031 u44 44) u70 70),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,(R u120 (R Z2927 u118 118) 120),(R Z4751 u84 84),(R Z5281 u107 107)⟩⟩,⟨⟨⟨Z334,(R Z5460 u27 27),Z334,Z334⟩,⟨(R u71 Z2021 71),(R Z7629 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3534,(R Z4940 u90 90)⟩,⟨⟨(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110),(R (R Z5678 u107 107) u124 124),(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110),(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110)⟩,(R u63 Z2413 63),Z3810,(R Z5065 u84 84)⟩,⟨⟨Z1089,(R Z6780 u68 68),Z1089,Z1089⟩,(R Z2692 u56 56),(R (R Z4315 u27 27) u29 29),(R Z5198 u90 90)⟩,⟨⟨(R u98 (R u66 Z1758 66) 98),(R Z7160 u74 74),(R u98 (R u66 Z1758 66) 98),(R u98 (R u66 Z1758 66) 98)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4782 u124 124),(R (R Z5322 u27 27) u90 90)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z5497 u27 27) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z2083,(R (R Z7750 u28 28) u44 44),Z2083,Z2083⟩,Z3647,(R Z4962 u27 27)⟩,⟨⟨Z785,(R Z5719 u107 107),Z785,Z785⟩,(R u57 Z2518 57),Z3866,(R (R Z5096 u27 27) u84 84)⟩,⟨⟨(R u71 Z1171 71),(R Z6815 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2766 u118 118) u125 125),Z4489,(R Z5223 u29 29)⟩,⟨⟨Z1825,(R Z7413 u28 28),Z1825,Z1825⟩,(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z4814 u29 29),(R Z5359 u90 90)⟩⟩,⟨⟨⟨Z548,(R (R Z5542 u29 29) u107 107),Z548,Z548⟩,⟨(R u98 Z2164 98),(R Z7828 u44 44),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3713,(R Z5000 u124 124)⟩,⟨⟨(R (R Z938 u23 23) u27 27),Z5764,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,Z2620,Z4053,(R Z5133 u84 84)⟩,⟨⟨(R Z1312 u28 28),(R (R Z6880 u44 44) u68 68),(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u120 Z2852 120),Z4627,(R Z5256 u124 124)⟩,⟨⟨Z1905,(R (R Z7512 u28 28) u82 82),Z1905,Z1905⟩,Z3372,Z4862,(R (R Z5384 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5426 u27 27) u29 29),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1990 7),(R Z7590 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3454,(R Z4921 u90 90)⟩,⟨⟨Z652,(R Z5654 u107 107),Z652,Z652⟩,Z2336,Z3778,Z5032⟩,⟨⟨Z1051,(R Z5833 u124 124),Z1051,Z1051⟩,Z2666,Z4223,(R Z5166 u84 84)⟩,⟨⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R Z7072 u28 28) u74 74),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,(R u57 Z2940 57),(R Z4757 u84 84),(R Z5290 u124 124)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5467 u27 27),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z2030,(R Z7649 u28 28),Z2030,Z2030⟩,Z3566,(R Z4946 u90 90)⟩,⟨⟨(R u71 Z740 71),Z5693,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z2451 u112 112) u127 127),Z3830,(R (R (R Z5073 u27 27) u84 84) u90 90)⟩,⟨⟨(R Z1098 u30 30),(R (R Z6793 u68 68) u82 82),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R (R Z2716 u84 84) u124 124),(R (R Z4335 u27 27) u107 107),(R Z5203 u90 90)⟩,⟨⟨Z1773,(R (R Z7253 u28 28) u44 44),Z1773,Z1773⟩,(R u62 (R u57 Z2972 57) 62),(R Z4788 u90 90),(R (R Z5329 u29 29) u90 90)⟩⟩,⟨⟨⟨Z456,(R Z5522 u29 29),Z456,Z456⟩,⟨(R u57 Z2093 57),(R (R Z7755 u28 28) u44 44),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3656,(R Z4969 u29 29)⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z5728,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,(R u121 Z2544 121),Z3875,(R (R Z5104 u29 29) u84 84)⟩,⟨⟨(R u32 Z1199 32),(R (R Z6835 u44 44) u68 68),(R u32 Z1199 32),(R u32 Z1199 32)⟩,(R u62 Z2777 62),Z4515,(R Z5227 u29 29)⟩,⟨⟨(R (R Z1842 u34 34) u44 44),Z7471,(R (R Z1842 u34 34) u44 44),(R (R Z1842 u34 34) u44 44)⟩,(R u63 (R u31 Z3231 31) 63),(R Z4820 u29 29),(R Z5365 u90 90)⟩⟩,⟨⟨⟨Z579,(R Z5547 u29 29),Z579,Z579⟩,⟨(R Z2212 u44 44),(R Z7843 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3719,Z5006⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),Z5779,(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,Z2637,Z4083,(R (R Z5139 u84 84) u107 107)⟩,⟨⟨Z1381,(R (R (R Z6897 u44 44) u70 70) u74 74),Z1381,Z1381⟩,(R u120 Z2858 120),(R Z4643 u124 124),Z5262⟩,⟨⟨(R (R Z1922 u69 69) u97 97),(R (R (R Z7527 u28 28) u44 44) u82 82),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z3382,(R Z4870 u107 107),(R Z5391 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5404 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1940,(R Z7550 u82 82),Z1940,Z1940⟩,Z3390,(R Z4899 u124 124)⟩,⟨⟨(R Z597 u68 68),(R (R Z5555 u29 29) u107 107),(R Z597 u68 68),(R Z597 u68 68)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),Z7848,(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,Z3738,Z5013⟩,⟨⟨Z976,(R (R Z5794 u107 107) u124 124),Z976,Z976⟩,Z2652,(R (R Z4127 u84 84) u90 90),(R (R Z5148 u84 84) u107 107)⟩,⟨⟨(R Z1393 u95 95),(R Z6979 u70 70),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u128 (R u120 Z2912 120) 128),(R Z4715 u124 124),Z5271⟩⟩,⟨⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),(R Z5449 u27 27),(R (R (R u7 Z317 7) u15 15) u23 23),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨(R u7 Z1997 7),(R Z7595 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3505,(R Z4928 u107 107)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5667,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R (R Z2346 u110 110) u125 125),Z3789,Z5047⟩,⟨⟨(R (R Z1072 u69 69) u81 81),(R Z6081 u70 70),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,Z2675,(R Z4265 u90 90),(R (R Z5181 u84 84) u124 124)⟩,⟨⟨(R u98 (R u66 Z1751 66) 98),(R Z7096 u74 74),(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,(R (R u57 Z2948 57) u61 61),(R Z4764 u84 84),(R Z5308 u124 124)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z5477 u27 27) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z2053 u56 56),(R (R Z7693 u28 28) u44 44),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3616,(R Z4954 u27 27)⟩,⟨⟨Z758,(R Z5708 u107 107),Z758,Z758⟩,(R (R u48 (R Z2478 u46 46) 48) u64 64),Z3858,(R (R Z5082 u84 84) u90 90)⟩,⟨⟨(R (R (R Z1125 u70 70) u82 82) u118 118),(R (R Z6803 u68 68) u82 82),(R (R (R Z1125 u70 70) u82 82) u118 118),(R (R (R Z1125 u70 70) u82 82) u118 118)⟩,(R Z2740 u61 61),(R Z4383 u29 29),(R Z5211 u27 27)⟩,⟨⟨(R (R (R Z1813 u67 67) u97 97) u107 107),(R Z7322 u28 28),(R (R (R Z1813 u67 67) u97 97) u107 107),(R (R (R Z1813 u67 67) u97 97) u107 107)⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4797 u90 90) u124 124),(R (R Z5336 u29 29) u90 90)⟩⟩,⟨⟨⟨(R Z515 u15 15),(R Z5532 u29 29),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u57 Z2102 57),(R (R Z7764 u28 28) u44 44),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3677,(R Z4975 u29 29)⟩,⟨⟨Z866,(R Z5748 u124 124),Z866,Z866⟩,Z2582,Z3880,(R (R Z5111 u29 29) u84 84)⟩,⟨⟨Z1235,(R (R Z6845 u28 28) u68 68),Z1235,Z1235⟩,(R u62 Z2792 62),(R Z4547 u124 124),Z5247⟩,⟨⟨(R u98 Z1855 98),(R (R Z7491 u28 28) u82 82),(R u98 Z1855 98),(R u98 Z1855 98)⟩,Z3326,Z4843,(R (R Z5373 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z5413 u90 90) u124 124),Z161,Z161⟩,⟨(R (R Z1950 u34 34) u46 46),(R (R Z7562 u44 44) u82 82),(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,Z3425,(R Z4909 u84 84)⟩,⟨⟨Z628,(R (R Z5564 u29 29) u124 124),Z628,Z628⟩,Z2295,Z3758,(R Z5019 u124 124)⟩,⟨⟨Z983,(R Z5807 u107 107),Z983,Z983⟩,Z2659,(R (R Z4183 u84 84) u124 124),(R Z5153 u84 84)⟩,⟨⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R Z7024 u70 70),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,(R u128 (R u120 Z2922 120) 128),Z4745,(R Z5277 u107 107)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5455 u27 27) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z2016 71),Z7625,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3524,Z4933⟩,⟨⟨(R (R (R Z700 u70 70) u74 74) u110 110),(R Z5674 u107 107),(R (R (R Z700 u70 70) u74 74) u110 110),(R (R (R Z700 u70 70) u74 74) u110 110)⟩,(R u63 (R u48 Z2404 48) 63),Z3803,(R Z5061 u84 84)⟩,⟨⟨Z1077,(R (R Z6737 u68 68) u74 74),Z1077,Z1077⟩,Z2682,(R Z4289 u90 90),(R (R Z5194 u29 29) u90 90)⟩,⟨⟨(R u98 Z1755 98),(R (R (R Z7133 u28 28) u44 44) u74 74),(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u121 Z2961 121),Z4772,(R (R (R Z5318 u27 27) u90 90) u107 107)⟩⟩,⟨⟨⟨(R (R Z386 u68 68) u70 70),(R (R Z5486 u27 27) u124 124),(R (R Z386 u68 68) u70 70),(R (R Z386 u68 68) u70 70)⟩,⟨(R u120 Z2072 120),(R Z7728 u44 44),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3627,(R Z4958 u27 27)⟩,⟨⟨(R u48 (R u32 Z774 32) 48),Z5713,(R u48 (R u32 Z774 32) 48),(R u48 (R u32 Z774 32) 48)⟩,(R u57 Z2509 57),Z3862,(R (R Z5091 u27 27) u84 84)⟩,⟨⟨(R u71 Z1158 71),(R (R Z6808 u28 28) u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2745 u61 61),(R Z4403 u29 29),(R Z5216 u27 27)⟩,⟨⟨(R (R (R Z1817 u67 67) u97 97) u107 107),Z7389,(R (R (R Z1817 u67 67) u97 97) u107 107),(R (R (R Z1817 u67 67) u97 97) u107 107)⟩,(R (R Z3092 u44 44) u64 64),(R Z4807 u27 27),(R (R Z5354 u90 90) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u73 73) u107 107),(R Z5537 u29 29),(R (R (R Z545 u67 67) u73 73) u107 107),(R (R (R Z545 u67 67) u73 73) u107 107)⟩,⟨(R (R (R Z2157 u34 34) u44 44) u46 46),(R Z7768 u28 28),(R (R (R Z2157 u34 34) u44 44) u46 46),(R (R (R Z2157 u34 34) u44 44) u46 46)⟩,Z3708,Z4996⟩,⟨⟨Z879,(R Z5757 u107 107),Z879,Z879⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),(R Z3979 u84 84),(R (R Z5129 u84 84) u107 107)⟩,⟨⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R Z6876 u68 68),(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R (R Z1282 u73 73) u81 81) u90 90)⟩,(R u63 Z2839 63),(R Z4581 u124 124),Z5252⟩,⟨⟨Z1894,(R Z7499 u82 82),Z1894,Z1894⟩,Z3351,Z4854,(R Z5378 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5422 u27 27) u29 29) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1984 7),(R Z7578 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3446,(R Z4913 u84 84)⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R (R Z5579 u29 29) u124 124),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R (R Z2319 u46 46) u61 61),Z3763,(R Z5025 u107 107)⟩,⟨⟨Z1023,Z5824,Z1023,Z1023⟩,Z2663,Z4211,(R (R Z5160 u84 84) u107 107)⟩,⟨⟨(R (R Z1498 u94 94) u125 125),(R (R Z7032 u44 44) u70 70),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u57 Z2935 57),(R (R Z4752 u84 84) u90 90),(R (R Z5283 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5462 u27 27) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z2022 71),Z7630,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3545,(R Z4941 u90 90)⟩,⟨⟨(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110),Z5681,(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110),(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110)⟩,(R (R (R Z2448 u107 107) u112 112) u127 127),Z3811,(R Z5067 u84 84)⟩,⟨⟨Z1092,(R (R Z6783 u28 28) u68 68),Z1092,Z1092⟩,(R u120 Z2693 120),(R Z4321 u27 27),(R (R Z5199 u90 90) u107 107)⟩,⟨⟨(R u98 (R Z1759 u97 97) 98),(R Z7164 u74 74),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4784 u27 27) u90 90),(R (R Z5323 u27 27) u90 90)⟩⟩,⟨⟨⟨Z446,(R (R Z5501 u27 27) u124 124),Z446,Z446⟩,⟨(R u57 Z2086 57),(R Z7751 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3649,(R (R Z4964 u27 27) u124 124)⟩,⟨⟨Z795,(R Z5721 u107 107),Z795,Z795⟩,(R u57 Z2521 57),Z3868,(R (R Z5097 u27 27) u84 84)⟩,⟨⟨(R u71 Z1174 71),(R Z6816 u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2767 u118 118) u125 125),Z4491,(R Z5224 u29 29)⟩,⟨⟨Z1828,Z7421,Z1828,Z1828⟩,(R u62 Z3188 62),(R Z4815 u29 29),(R (R Z5361 u90 90) u124 124)⟩⟩,⟨⟨⟨Z551,(R Z5543 u29 29),Z551,Z551⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),Z7834,(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,Z3715,Z5002⟩,⟨⟨Z961,(R Z5766 u124 124),Z961,Z961⟩,Z2623,Z4055,(R Z5134 u84 84)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),(R Z6881 u68 68),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u120 Z2854 120),Z4631,Z5258⟩,⟨⟨Z1911,(R (R Z7518 u44 44) u82 82),Z1911,Z1911⟩,Z3373,Z4863,(R (R Z5385 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨Z267,(R (R (R Z5429 u27 27) u29 29) u124 124),Z267,Z267⟩,⟨(R u7 Z1992 7),(R Z7591 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3455,(R Z4922 u27 27)⟩,⟨⟨Z653,Z5657,Z653,Z653⟩,Z2339,Z3780,(R Z5034 u124 124)⟩,⟨⟨Z1053,(R Z5855 u124 124),Z1053,Z1053⟩,Z2668,Z4229,(R Z5168 u84 84)⟩,⟨⟨(R u1 Z1672 1),(R (R Z7078 u44 44) u74 74),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2941 57),(R Z4758 u84 84),Z5298⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5468 u27 27),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u48 Z2035 48),Z7679,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3568,(R Z4947 u90 90)⟩,⟨⟨(R u71 Z742 71),Z5694,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R (R Z2452 u107 107) u112 112) u127 127),Z3833,(R (R (R Z5074 u29 29) u84 84) u90 90)⟩,⟨⟨(R Z1100 u30 30),(R (R Z6795 u68 68) u82 82),(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2719,(R Z4353 u27 27),(R Z5204 u90 90)⟩,⟨⟨Z1779,Z7275,Z1779,Z1779⟩,Z3018,(R Z4789 u90 90),(R (R Z5330 u29 29) u90 90)⟩⟩,⟨⟨⟨Z459,(R (R Z5523 u29 29) u107 107),Z459,Z459⟩,⟨(R u57 Z2095 57),(R Z7756 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3658,(R (R Z4970 u29 29) u107 107)⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R Z5730 u124 124),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,Z2560,Z3876,(R (R Z5105 u29 29) u84 84)⟩,⟨⟨(R (R Z1205 u23 23) u56 56),(R Z6837 u68 68),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,(R u62 Z2780 62),Z4523,(R Z5229 u29 29)⟩,⟨⟨(R Z1843 u44 44),Z7480,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4822 u29 29),(R Z5367 u90 90)⟩⟩,⟨⟨⟨Z582,(R (R Z5549 u29 29) u124 124),Z582,Z582⟩,⟨(R Z2213 u44 44),(R Z7844 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3722,Z5007⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5781 u124 124),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2642,Z4091,(R Z5142 u84 84)⟩,⟨⟨(R Z1388 u95 95),(R (R Z6928 u44 44) u70 70),(R Z1388 u95 95),(R Z1388 u95 95)⟩,Z2863,(R Z4687 u124 124),Z5264⟩,⟨⟨(R (R Z1923 u69 69) u97 97),(R (R Z7528 u28 28) u82 82),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z3384,(R (R Z4874 u107 107) u124 124),(R Z5392 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5406 u90 90) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1945 u34 34) u46 46),(R (R Z7557 u44 44) u82 82),(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,Z3412,(R Z4904 u84 84)⟩,⟨⟨Z599,(R (R (R Z5557 u29 29) u107 107) u124 124),Z599,Z599⟩,⟨(R (R Z2292 u107 107) u124 124),(R Z7849 u44 44),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,Z3739,Z5015⟩,⟨⟨Z977,(R Z5802 u107 107),Z977,Z977⟩,Z2655,(R (R Z4135 u29 29) u84 84),(R Z5149 u84 84)⟩,⟨⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R Z6997 u28 28) u44 44) u70 70),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,(R u128 (R u120 Z2913 120) 128),(R Z4733 u84 84),Z5272⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5450 u27 27),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z2007 71),(R Z7596 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3512,Z4929⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5668,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R Z2347 u125 125),Z3795,(R Z5049 u124 124)⟩,⟨⟨(R (R Z1074 u69 69) u81 81),(R (R Z6728 u68 68) u70 70),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,Z2676,(R Z4275 u90 90),(R Z5183 u84 84)⟩,⟨⟨(R u98 Z1752 98),(R (R Z7097 u28 28) u74 74),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u121 Z2955 121),(R (R Z4766 u84 84) u124 124),(R (R Z5315 u27 27) u90 90)⟩⟩,⟨⟨⟨(R u71 Z368 71),(R (R (R Z5479 u27 27) u107 107) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 Z2059 120),(R Z7694 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3618,(R Z4955 u27 27)⟩,⟨⟨(R u32 Z770 32),Z5709,(R u32 Z770 32),(R u32 Z770 32)⟩,(R (R u48 (R Z2479 u44 44) 48) u64 64),Z3859,(R (R Z5084 u84 84) u90 90)⟩,⟨⟨(R (R (R Z1126 u70 70) u94 94) u118 118),(R (R Z6804 u68 68) u82 82),(R (R (R Z1126 u70 70) u94 94) u118 118),(R (R (R Z1126 u70 70) u94 94) u118 118)⟩,(R Z2741 u61 61),(R Z4391 u29 29),(R Z5212 u27 27)⟩,⟨⟨(R (R Z1814 u67 67) u97 97),Z7340,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4799 u27 27) u29 29),(R (R (R Z5338 u29 29) u90 90) u124 124)⟩⟩,⟨⟨⟨(R Z517 u27 27),(R (R Z5533 u29 29) u107 107),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 Z2115 121),(R (R Z7765 u28 28) u44 44),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3689,(R (R Z4977 u29 29) u124 124)⟩,⟨⟨Z871,(R Z5753 u107 107),Z871,Z871⟩,(R Z2584 u34 34),Z3881,(R (R (R Z5113 u29 29) u84 84) u124 124)⟩,⟨⟨(R u57 Z1244 57),(R (R Z6846 u28 28) u68 68),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2795 u56 56),Z4557,Z5248⟩,⟨⟨(R Z1869 u68 68),(R Z7496 u82 82),(R Z1869 u68 68),(R Z1869 u68 68)⟩,Z3328,Z4845,(R Z5374 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),(R (R Z5419 u27 27) u29 29),(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u98 Z1951 98),(R (R Z7563 u44 44) u82 82),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3427,(R Z4910 u84 84)⟩,⟨⟨Z629,(R Z5572 u29 29),Z629,Z629⟩,Z2313,Z3759,(R Z5021 u107 107)⟩,⟨⟨Z986,(R (R Z5809 u107 107) u124 124),Z986,Z986⟩,Z2660,(R Z4191 u90 90),(R (R Z5155 u84 84) u124 124)⟩,⟨⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z7025 u70 70),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,(R u120 Z2923 120),Z4746,(R Z5279 u107 107)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5456 u27 27),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z2018 71),(R Z7627 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3528,(R Z4935 u124 124)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z5675 u107 107),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,(R u63 (R u48 Z2407 48) 63),Z3805,(R Z5062 u84 84)⟩,⟨⟨Z1082,(R Z6757 u68 68),Z1082,Z1082⟩,Z2686,(R Z4291 u90 90),(R Z5196 u90 90)⟩,⟨⟨(R u98 (R u66 Z1756 66) 98),(R (R Z7134 u28 28) u74 74),(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,(R u121 Z2962 121),Z4773,(R (R Z5319 u27 27) u90 90)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z5494 u27 27),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z2075 120),(R Z7729 u44 44),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3642,(R Z4960 u27 27)⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z5715 u124 124),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,(R u57 Z2512 57),Z3863,(R (R Z5092 u27 27) u84 84)⟩,⟨⟨(R u71 Z1161 71),(R Z6813 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2761,(R Z4407 u29 29),(R Z5218 u27 27)⟩,⟨⟨Z1818,(R Z7398 u82 82),Z1818,Z1818⟩,(R (R Z3093 u28 28) u64 64),(R Z4808 u27 27),(R Z5355 u90 90)⟩⟩,⟨⟨⟨Z546,(R Z5538 u29 29),Z546,Z546⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7823 u44 44),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3710,Z4997⟩,⟨⟨Z882,(R (R Z5759 u107 107) u124 124),Z882,Z882⟩,Z2613,Z4001,(R Z5130 u84 84)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R (R Z6878 u44 44) u68 68),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u63 Z2842 63),(R Z4607 u107 107),Z5253⟩,⟨⟨Z1899,(R Z7500 u82 82),Z1899,Z1899⟩,Z3353,Z4855,(R (R Z5380 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5423 u27 27) u29 29),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1986 7),(R Z7584 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3451,(R Z4915 u84 84)⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R (R Z5582 u29 29) u124 124),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R (R Z2320 u46 46) u61 61),Z3764,(R (R Z5027 u107 107) u124 124)⟩,⟨⟨(R (R Z1044 u23 23) u29 29),(R Z5826 u124 124),(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,Z2664,Z4213,(R (R Z5161 u84 84) u107 107)⟩,⟨⟨(R (R Z1499 u95 95) u125 125),(R (R Z7033 u44 44) u70 70),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R u57 Z2936 57),(R (R Z4753 u27 27) u84 84),Z5286⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5464 u27 27) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z2023 71),Z7632,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3547,(R Z4942 u90 90)⟩,⟨⟨(R u71 Z733 71),Z5683,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z2449 u107 107) u112 112),Z3823,(R Z5068 u84 84)⟩,⟨⟨Z1095,(R Z6790 u68 68),Z1095,Z1095⟩,(R u120 Z2698 120),(R Z4323 u27 27),(R Z5200 u90 90)⟩,⟨⟨Z1765,(R (R Z7167 u44 44) u74 74),Z1765,Z1765⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4785 u29 29) u90 90),(R (R (R Z5325 u27 27) u90 90) u124 124)⟩⟩,⟨⟨⟨Z452,(R (R Z5504 u27 27) u124 124),Z452,Z452⟩,⟨(R u57 Z2089 57),(R Z7752 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3651,(R Z4967 u29 29)⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R (R Z5723 u107 107) u124 124),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,(R u121 Z2535 121),Z3873,(R (R Z5098 u27 27) u84 84)⟩,⟨⟨Z1182,(R Z6817 u68 68),Z1182,Z1182⟩,(R (R Z2769 u118 118) u125 125),Z4497,(R Z5225 u29 29)⟩,⟨⟨Z1837,(R (R Z7449 u28 28) u44 44),Z1837,Z1837⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z4817 u29 29) u107 107),(R Z5363 u90 90)⟩⟩,⟨⟨⟨Z557,(R Z5545 u29 29),Z557,Z557⟩,⟨Z2207,(R Z7837 u44 44),Z2207,Z2207⟩,Z3716,(R Z5003 u107 107)⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),Z5775,(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,Z2632,(R Z4059 u90 90),(R (R Z5136 u84 84) u124 124)⟩,⟨⟨Z1369,(R Z6882 u68 68),Z1369,Z1369⟩,(R u120 Z2855 120),Z4635,(R Z5259 u107 107)⟩,⟨⟨(R (R Z1919 u69 69) u97 97),(R Z7520 u82 82),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z3375,(R Z4866 u124 124),(R (R Z5386 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R Z268 u2 2),(R Z5444 u27 27),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u7 Z1993 7),(R Z7592 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3456,Z4925⟩,⟨⟨Z654,Z5659,Z654,Z654⟩,(R (R Z2342 u110 110) u125 125),Z3782,Z5042⟩,⟨⟨Z1058,(R Z5858 u124 124),Z1058,Z1058⟩,Z2669,Z4231,(R (R Z5170 u84 84) u124 124)⟩,⟨⟨(R Z1680 u34 34),(R (R Z7082 u74 74) u82 82),(R Z1680 u34 34),(R Z1680 u34 34)⟩,(R u57 Z2945 57),(R (R Z4759 u84 84) u107 107),Z5299⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5469 u27 27),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u48 Z2041 48),(R Z7682 u44 44),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3570,(R Z4948 u90 90)⟩,⟨⟨(R u71 Z746 71),(R Z5696 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u48 Z2463 48),Z3835,(R (R Z5076 u84 84) u90 90)⟩,⟨⟨(R Z1101 u30 30),(R (R (R Z6796 u28 28) u68 68) u82 82),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2722,(R (R Z4363 u27 27) u124 124),(R (R Z5206 u90 90) u124 124)⟩,⟨⟨Z1787,Z7284,Z1787,Z1787⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4790 u90 90) u107 107),(R (R (R Z5331 u29 29) u90 90) u107 107)⟩⟩,⟨⟨⟨(R Z462 u2 2),(R Z5526 u29 29),(R Z462 u2 2),(R Z462 u2 2)⟩,⟨(R u57 Z2097 57),(R (R Z7759 u28 28) u44 44),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3668,(R Z4971 u29 29)⟩,⟨⟨(R u1 Z814 1),Z5739,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2567,Z3877,(R (R (R Z5106 u29 29) u84 84) u107 107)⟩,⟨⟨(R u120 Z1212 120),(R (R Z6841 u28 28) u68 68),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u62 Z2781 62),Z4531,(R Z5230 u29 29)⟩,⟨⟨(R u98 Z1845 98),Z7486,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z3318,(R (R Z4824 u29 29) u124 124),(R Z5368 u90 90)⟩⟩,⟨⟨⟨Z591,(R (R Z5551 u29 29) u107 107),Z591,Z591⟩,⟨(R Z2214 u44 44),(R Z7845 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3733,Z5008⟩,⟨⟨Z971,(R Z5784 u124 124),Z971,Z971⟩,Z2643,Z4103,(R Z5143 u84 84)⟩,⟨⟨(R Z1389 u95 95),(R (R Z6942 u44 44) u70 70),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u128 (R u120 Z2909 120) 128),(R Z4701 u124 124),(R Z5266 u124 124)⟩,⟨⟨Z1924,(R (R Z7529 u28 28) u82 82),Z1924,Z1924⟩,Z3385,Z4877,(R Z5393 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19644 ok19644)
