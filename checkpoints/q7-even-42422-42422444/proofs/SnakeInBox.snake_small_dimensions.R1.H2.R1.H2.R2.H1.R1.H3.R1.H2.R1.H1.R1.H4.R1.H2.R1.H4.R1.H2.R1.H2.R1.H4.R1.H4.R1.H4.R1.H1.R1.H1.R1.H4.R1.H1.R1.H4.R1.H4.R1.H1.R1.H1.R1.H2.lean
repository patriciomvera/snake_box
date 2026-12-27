import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s20169 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128649974677556) (lf 155653) (lf 155653)) (node (lf 10847144907794593103878) (lf 15570911306) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14967070879) (lf 981868290710913048)) (node (node (lf 1155085) (lf 123152013983828) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 1071957875511640072) (lf 16040583343) (lf 16040583343)) (lf 132507192090855) (lf 105561169854475)) (node (node (lf 702645114753925252) (lf 91268860657676) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106115624272032) (lf 7305793441184017317910) (lf 106115624272032) (lf 106115624272032)) (lf 3318163) (lf 774704901304713244)) (node (node (lf 4228128799) (lf 114360215797796) (lf 4228128799) (lf 4228128799)) (node (lf 16040714439) (lf 7674728331454972461094) (lf 16040714439) (lf 16040714439)) (lf 3293515) (lf 1053936877918650412))) (node (node (node (lf 1204363) (lf 126450683117620) (lf 1204363) (lf 1204363)) (node (lf 15637880997) (lf 8190984947447971807240) (lf 15637880997) (lf 15637880997)) (lf 123709958062240) (lf 85768618082315)) (node (node (lf 1187979) (lf 8634085152666482901082) (lf 1187979) (lf 1187979)) (node (lf 105015777091735) (lf 7305604284502109274124) (lf 105015777091735) (lf 105015777091735)) (lf 9372026984762366017710) (lf 123154362990688)) (node (node (lf 13745439023113) (lf 91269397528596) (lf 13745439023113) (lf 13745439023113)) (node (lf 6912794691) (lf 7231862355198526914592) (lf 6912794691) (lf 6912794691)) (lf 3244303) (lf 85768618278940)) (node (node (lf 14966841503) (lf 11408900138) (lf 14966841503) (lf 14966841503)) (node (lf 5704933395) (lf 107764488110128) (lf 5704933395) (lf 5704933395)) (lf 3318163) (lf 8633941012189639344172))) (node (node (node (lf 9463472261) (lf 1008906378532257846) (lf 9463472261) (lf 9463472261)) (node (lf 15772016811) (lf 7305631303900850290696) (lf 15772016811) (lf 15772016811)) (lf 131407277777095) (lf 981879282806915083)) (node (node (lf 2214731789) (lf 9371999954911015813216) (lf 2214731789) (lf 2214731789)) (node (lf 12752076954) (lf 1044928581433901068) (lf 12752076954) (lf 12752076954)) (lf 974947) (lf 6346382606463792283672)) (node (node (lf 101715631349897) (lf 107762206408726) (lf 101715631349897) (lf 101715631349897)) (node (lf 15772278987) (lf 127554086633504) (lf 15772278987) (lf 15772278987)) (lf 3277089) (lf 8855301932278463594524)) (node (node (lf 106113677893785) (lf 15972810800) (lf 106113677893785) (lf 106113677893785)) (node (lf 14899789974) (lf 999907981276201030) (lf 14899789974) (lf 14899789974)) (lf 3506539) (lf 981879284820557868))) (node (node (node (lf 1368199) (lf 1008911876358930496) (lf 1368199) (lf 1368199)) (node (lf 11611177100) (lf 8781397851398063046664) (lf 11611177100) (lf 11611177100)) (lf 13355938164155175485482) (lf 126450682724363)) (node (node (lf 1812111379) (lf 93467615510536) (lf 1812111379) (lf 1812111379)) (node (lf 140200686117047) (lf 972865490374623252) (lf 140200686117047) (lf 140200686117047)) (lf 2089087) (lf 1035911484024455192)) (node (node (lf 18143888236565) (lf 12349341728) (lf 18143888236565) (lf 18143888236565)) (node (lf 6376005711) (lf 7305658340891777351716) (lf 6376005711) (lf 6376005711)) (lf 3260721) (lf 1080949679992897564)) (node (node (lf 11476983971) (lf 108864805060676) (lf 11476983971) (lf 11476983971)) (node (lf 1826911) (lf 127557845958726) (lf 1826911) (lf 1826911)) (lf 3449251) (lf 1080963973643681844)))) (node (node (node (node (lf 548875) (lf 119853479051316) (lf 548875) (lf 548875)) (node (lf 12282355879) (lf 15570960464) (lf 12282355879) (lf 12282355879)) (lf 17114587295) (lf 1080947482513244184)) (node (node (lf 9731940485) (lf 131948912345172) (lf 9731940485) (lf 9731940485)) (node (lf 11216124835161333678096) (lf 1044939576281907208) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 140203907735783) (lf 126450682986507)) (node (node (lf 85772108734596) (lf 104463000387596) (lf 85772108734596) (lf 85772108734596)) (node (lf 4765294659) (lf 6051252716781923729434) (lf 4765294659) (lf 4765294659)) (lf 3547567) (lf 8043555121041219354652)) (node (node (lf 4228112407) (lf 130852890460196) (lf 4228112407) (lf 4228112407)) (node (lf 6510223377) (lf 7453376409769309945894) (lf 6510223377) (lf 6510223377)) (lf 3342673) (lf 7084369473998944649260))) (node (node (node (lf 1597603) (lf 139646433263668) (lf 1597603) (lf 1597603)) (node (lf 127555698213028) (lf 7305577260705321746440) (lf 127555698213028) (lf 127555698213028)) (lf 6913040483) (lf 1144000075715018759)) (node (node (lf 1695889) (lf 119854821310554) (lf 1695889) (lf 1695889)) (node (lf 101167352037526) (lf 720652909414711308) (lf 101167352037526) (lf 101167352037526)) (lf 9372022478413690945710) (lf 131948912345099)) (node (node (lf 119307280507029) (lf 107762072190996) (lf 119307280507029) (lf 119307280507029)) (node (lf 1035941177349128326) (lf 747685502295261216) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3195157) (lf 85769960456220)) (node (node (lf 35736342749209) (lf 14496907306) (lf 35736342749209) (lf 35736342749209)) (node (lf 186922681647124) (lf 118760409694256) (lf 186922681647124) (lf 186922681647124)) (lf 3490145) (lf 981879282807242796))) (node (node (node (lf 11074117765) (lf 1008911876090396736) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 1044923083607244808) (lf 26941055131685) (lf 26941055131685)) (lf 130857454854342) (lf 94566053412875)) (node (node (lf 3288473609) (lf 139646433427556) (lf 3288473609) (lf 3288473609)) (node (lf 434221) (lf 891813890684928012) (lf 434221) (lf 434221)) (lf 679987) (lf 8855139800492854706200)) (node (node (lf 6789122479188201341064) (lf 122055857782806) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8634058124478159274122) (lf 1044939577892519968) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3211559) (lf 1035913683047972892)) (node (node (lf 123708011454621) (lf 13557497930) (lf 123708011454621) (lf 123708011454621)) (node (lf 52232909905995) (lf 127557308973136) (lf 52232909905995) (lf 52232909905995)) (lf 3375473) (lf 1008900882584829996))) (node (node (node (lf 10268778629) (lf 105561170149440) (lf 10268778629) (lf 10268778629)) (node (lf 4228259887) (lf 972870987127537672) (lf 4228259887) (lf 4228259887)) (lf 130857655943338) (lf 864791188308672523)) (node (node (lf 10403111059) (lf 107761266884616) (lf 10403111059) (lf 10403111059)) (node (lf 12819292319) (lf 127557845549076) (lf 12819292319) (lf 12819292319)) (lf 1720444884563509310) (lf 7084369463003828371480)) (node (node (lf 18143888187405) (lf 14496825376) (lf 18143888187405) (lf 18143888187405)) (node (lf 7449731147) (lf 127554355068964) (lf 7449731147) (lf 7449731147)) (lf 3359031) (lf 1053928082765594652)) (node (node (lf 55528894275619) (lf 122058944790596) (lf 55528894275619) (lf 55528894275619)) (node (lf 69825498701903) (lf 1071975472529522768) (lf 69825498701903) (lf 69825498701903)) (lf 3187075) (lf 981890277923356724)))) (node (node (node (node (lf 1106053) (lf 119854821228596) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 15571075166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 193520556818512) (lf 774704900767711243)) (node (node (lf 95118293049477) (lf 126451891093588) (lf 95118293049477) (lf 95118293049477)) (node (lf 1387137825643986964) (lf 972886380290555912) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 140203773485287) (lf 1035947767908483083)) (node (node (lf 10256632915856606773254) (lf 114358605185036) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 13624713411) (lf 891797393312710682) (lf 13624713411) (lf 13624713411)) (lf 3227913) (lf 8855211860285916020764)) (node (node (lf 10805829783) (lf 107763280150566) (lf 10805829783) (lf 10805829783)) (node (lf 16174948559) (lf 101166478655530) (lf 16174948559) (lf 16174948559)) (lf 3473749) (lf 819749696892747820))) (node (node (node (lf 1409359877) (lf 1144042956669141044) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 1044917586049024008) (lf 1400875) (lf 1400875)) (lf 7181459491) (lf 94561490010123)) (node (node (lf 1433735) (lf 9371999951612480929882) (lf 1433735) (lf 1433735)) (node (lf 12416639129) (lf 7674566187574735667212) (lf 12416639129) (lf 12416639129)) (lf 202317723713584) (lf 126451891093515)) (node (node (lf 101715094462601) (lf 122055723565076) (lf 101715094462601) (lf 101715094462601)) (node (lf 5436383241) (lf 1044926383752790048) (lf 5436383241) (lf 5436383241)) (lf 3227927) (lf 8855256896282189807644)) (node (node (lf 87046200935750735069642768) (lf 12751192112) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14967054535) (lf 118761215098928) (lf 14967054535) (lf 14967054535)) (lf 3424613) (lf 1053936877918912556))) (node (node (node (lf 13221798021) (lf 1080969471202066496) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 747672308155727880) (lf 24741897609229) (lf 24741897609229)) (lf 16175145191) (lf 9060384820)) (node (node (lf 9731940489) (lf 1080992561483350122) (lf 9731940489) (lf 9731940489)) (node (lf 69823350956087) (lf 972886380558991372) (lf 69823350956087) (lf 69823350956087)) (lf 8121147447) (lf 7084324427007554584600)) (node (node (lf 10671595675) (lf 10335158298) (lf 10671595675) (lf 10671595675)) (node (lf 14027366541) (lf 1044942876427452448) (lf 14027366541) (lf 14027366541)) (lf 3326247) (lf 1144000075715477532)) (node (node (lf 7084274890716363292816) (lf 1900728) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1558297154224209946) (lf 972891881472655422) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3359091) (lf 1035922480349102124))) (node (node (node (lf 106507) (lf 9371999937318829768768) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 909801896485978120) (lf 4228243495) (lf 4228243495)) (lf 62129856929895) (lf 1144014369366392843)) (node (node (lf 29139004497941) (lf 14496628744) (lf 29139004497941) (lf 29139004497941)) (node (lf 140200551833775) (lf 1044923084546768918) (lf 140200551833775) (lf 140200551833775)) (lf 17114579134) (lf 1035911484024717336)) (node (node (lf 88521223348365) (lf 91270471270436) (lf 88521223348365) (lf 88521223348365)) (node (lf 14027448523) (lf 972891879727824932) (lf 14027448523) (lf 14027448523)) (lf 3211591) (lf 1144000075715772444)) (node (node (lf 10773348927599370608674) (lf 114362497499206) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 123710025195727) (lf 3383707) (lf 1053947873035026484)))) (node (node (node (node (lf 1597573) (lf 1053965465221333044) (lf 1597573) (lf 1597573)) (node (lf 12416508041) (lf 630578717843881992) (lf 12416508041) (lf 12416508041)) (lf 123710025179297) (lf 864776899422322716)) (node (node (lf 6346382602072256233604) (lf 1144042956669141076) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638307581975) (lf 127557845450760) (lf 34638307581975) (lf 34638307581975)) (lf 140203773485231) (lf 1144034161180262490)) (node (node (lf 12282159251) (lf 130851279847436) (lf 12282159251) (lf 12282159251)) (node (lf 5704818755) (lf 6125057710773940551712) (lf 5704818755) (lf 5704818755)) (lf 3195149) (lf 864776894657495068)) (node (node (lf 12819095707) (lf 14496874534) (lf 12819095707) (lf 12819095707)) (node (lf 16174948497) (lf 891813892698193962) (lf 16174948497) (lf 16174948497)) (lf 3391835) (lf 8043645201829859950636))) (node (node (node (lf 2483134469) (lf 864791189650931766) (lf 2483134469) (lf 2483134469)) (node (lf 129204361732267) (lf 6051252706886319079432) (lf 129204361732267) (lf 129204361732267)) (lf 195719848296484) (lf 94563637493767)) (node (node (lf 1695919) (lf 1080987063388242016) (lf 1695919) (lf 1695919)) (node (lf 1556650) (lf 1044925282898968588) (lf 1556650) (lf 1556650)) (lf 16175186152) (lf 128650914381835)) (node (node (lf 119307817394325) (lf 90170020102166) (lf 119307817394325) (lf 119307817394325)) (node (lf 12175328513094792527882) (lf 882793492458635296) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3195163) (lf 8265006121918684200988)) (node (node (lf 123705863954589) (lf 13959299120) (lf 123705863954589) (lf 123705863954589)) (node (lf 14899937478) (lf 118760410644548) (lf 14899937478) (lf 14899937478)) (lf 3359083) (lf 8265123224305089069100))) (node (node (node (lf 319495) (lf 8634058116775067467840) (lf 319495) (lf 319495)) (node (lf 95119165653132) (lf 7453232278088559411208) (lf 95119165653132) (lf 95119165653132)) (lf 1630363545429098570) (lf 123154362794036)) (node (node (lf 14026940553) (lf 82472499068936) (lf 14026940553) (lf 14026940553)) (node (lf 12953575607) (lf 972859992816402452) (lf 12953575607) (lf 12953575607)) (lf 25233924214) (lf 9371720692151699734552)) (node (node (lf 14698143899) (lf 14496776218) (lf 14698143899) (lf 14698143899)) (node (lf 13960249484) (lf 7674755349754201849888) (lf 13960249484) (lf 13960249484)) (lf 3309867) (lf 1008892085149630492)) (node (node (lf 2617548835) (lf 111063425695806) (lf 2617548835) (lf 2617548835)) (node (lf 14899962058) (lf 127557845942340) (lf 14899962058) (lf 14899962058)) (lf 3252619) (lf 1144008871808794668))) (node (node (node (lf 1155211) (lf 1053962166686400596) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 882806691161735176) (lf 12819226795) (lf 12819226795)) (lf 69826572574799) (lf 105559827677195)) (node (node (lf 46732801187861) (lf 81373255860236) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356162593) (lf 891795194289455126) (lf 35738356162593) (lf 35738356162593)) (lf 3195139) (lf 981868289704280088)) (node (node (lf 87971467526284) (lf 104464611000356) (lf 87971467526284) (lf 87971467526284)) (node (lf 13893198023) (lf 891813892429758502) (lf 13893198023) (lf 13893198023)) (lf 3457353) (lf 981879282806980652)) (node (node (lf 11611185285) (lf 130855172161606) (lf 11611185285) (lf 11611185285)) (lf 140202833862863) (lf 3506559) (lf 119852807913524))))) (node (node (node (node (node (lf 286725) (lf 131948912214068) (lf 286725) (lf 286725)) (node (lf 10847144912193109417990) (lf 130855440597066) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 140202699612367) (lf 1008889888475185176)) (node (node (lf 80999653353768227677749252) (lf 1053965465221333076) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071961176664260774) (lf 7231979435594699227144) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 140203907735787) (lf 1144019866924613643)) (node (node (lf 85772108734610) (lf 93467883945996) (lf 85772108734610) (lf 85772108734610)) (node (lf 12953567392) (lf 7453376400973216923670) (lf 12953567392) (lf 12953567392)) (lf 3350935) (lf 6715389547731715719196)) (node (node (lf 6375612447) (lf 14496858148) (lf 6375612447) (lf 6375612447)) (node (lf 16040845519) (lf 8191237165519779430438) (lf 16040845519) (lf 16040845519)) (lf 3178833) (lf 1080958476085526572))) (node (node (node (lf 1335435) (lf 128649974808628) (lf 1335435) (lf 1335435)) (node (lf 15637717129) (lf 1044912088490803208) (lf 15637717129) (lf 15637717129)) (lf 123709957996704) (lf 1035913683047514123)) (node (node (lf 1187975) (lf 9371954915616207143002) (lf 1187975) (lf 1187975)) (node (lf 101717107859607) (lf 8781343810401557757964) (lf 101717107859607) (lf 101717107859607)) (lf 8855513644349823500462) (lf 123153356161035)) (node (node (lf 18143619768329) (lf 9932505108) (lf 18143619768329) (lf 18143619768329)) (node (lf 12027736546106338197510) (lf 7305649331493499338784) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3260687) (lf 1035913683047710748)) (node (node (lf 1318945) (lf 12349423658) (lf 1318945) (lf 1318945)) (node (lf 6107586627) (lf 108863999754288) (lf 6107586627) (lf 6107586627)) (lf 3342687) (lf 8855301941074556616748))) (node (node (node (lf 10000343173) (lf 981884782378696758) (lf 10000343173) (lf 10000343173)) (node (lf 15771984035) (lf 7453205256490795139080) (lf 15771984035) (lf 15771984035)) (lf 131407277777063) (lf 94564711235595)) (node (node (lf 3288473613) (lf 126451891093604) (lf 3288473613) (lf 3288473613)) (node (lf 532533) (lf 882782497342357516) (lf 532533) (lf 532533)) (lf 974931) (lf 702645108243398680)) (node (node (lf 119307817394313) (lf 108861718052886) (lf 119307817394313) (lf 119307817394313)) (node (lf 14698504387) (lf 882806692772347936) (lf 14698504387) (lf 14698504387)) (lf 3195173) (lf 864776898415689756)) (node (node (lf 123705863938201) (lf 12752191550) (lf 123705863938201) (lf 123705863938201)) (node (lf 15101272217) (lf 127556637884486) (lf 15101272217) (lf 15101272217)) (lf 3162479) (lf 9371927868729675431980))) (node (node (node (lf 1630343) (lf 8634085138372831739968) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 7231889363602151653384) (lf 1433647) (lf 1433647)) (lf 131407411765419) (lf 8053489675)) (node (node (lf 1812127763) (lf 9127198728) (lf 1812127763) (lf 1812127763)) (node (lf 140200686117039) (lf 8191075026037589147668) (lf 140200686117039) (lf 140200686117039)) (lf 69826438225983) (lf 1080947480969248792)) (node (node (lf 2214830107) (lf 107762877497376) (lf 2214830107) (lf 2214830107)) (node (lf 7449747535) (lf 828755800930730020) (lf 7449747535) (lf 7449747535)) (lf 3309873) (lf 85769960849436)) (node (node (lf 93469629776035) (lf 111063828348996) (lf 93469629776035) (lf 93469629776035)) (node (lf 53332690034767) (lf 999917878088810570) (lf 53332690034767) (lf 53332690034767)) (lf 3473785) (lf 100063611633716)))) (node (node (node (node (lf 286739) (lf 1035947767908483124) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 14899937374) (lf 15503581351) (lf 15503581351)) (lf 9371954918371161129118) (lf 83571944390680)) (node (node (lf 95118293082253) (lf 139646433263700) (lf 95118293082253) (lf 95118293082253)) (node (lf 3691421747) (lf 7453367386077380771848) (lf 3691421747) (lf 3691421747)) (lf 132507192058031) (lf 128651921014868)) (node (node (lf 1237015) (lf 107761535320076) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 7305631313796454940698) (lf 5033730115) (lf 5033730115)) (lf 3383707) (lf 774704904525938716)) (node (node (lf 6375596055) (lf 11140464678) (lf 6375596055) (lf 6375596055)) (node (lf 62128917192721) (lf 7674737338654227218470) (lf 62128917192721) (lf 62128917192721)) (lf 3375445) (lf 819749695819005996))) (node (node (node (lf 7158066364012550996100) (lf 126451891093556) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127554490237064) (lf 972858892499451912) (lf 127554490237064) (lf 127554490237064)) (lf 7181475939) (lf 1144000075715018763)) (node (node (lf 1302667) (lf 1144034160576069722) (lf 1302667) (lf 1302667)) (node (lf 104465886920854) (lf 7231844329804901122060) (lf 104465886920854) (lf 104465886920854)) (lf 1974385) (lf 139646433263627)) (node (node (lf 88520954929289) (lf 108861583835156) (lf 88520954929289) (lf 88520954929289)) (node (lf 5436399685) (lf 7231871362397781671968) (lf 5436399685) (lf 5436399685)) (lf 3227925) (lf 1144000075715215388)) (node (node (lf 53330676293661) (lf 122057199960106) (lf 53330676293661) (lf 53330676293661)) (node (lf 1531270608053633044) (lf 999906875724562480) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3514795) (lf 1008900880974118956))) (node (node (node (lf 13221601413) (lf 105559827841088) (lf 13221601413) (lf 13221601413)) (node (lf 3288703019) (lf 738665108900970504) (lf 3288703019) (lf 3288703019)) (lf 130857454854310) (lf 94567329103916)) (node (node (lf 5435957257) (lf 1053968764695822438) (lf 5435957257) (lf 5435957257)) (node (lf 434205) (lf 127555697999884) (lf 434205) (lf 434205)) (lf 1666396739890462770) (lf 702645112806801432)) (node (node (lf 1269787) (lf 15570485270) (lf 1269787) (lf 1269787)) (node (lf 14027415749) (lf 7305793446681575456800) (lf 14027415749) (lf 14027415749)) (lf 3227943) (lf 1053928081825890332)) (node (node (lf 106113677861009) (lf 13960151120) (lf 106113677861009) (lf 106113677861009)) (node (lf 52232909840411) (lf 15571026104) (lf 52232909840411) (lf 52232909840411)) (lf 3408241) (lf 9371954890327439704108))) (node (node (node (lf 10268844169) (lf 1144019866924908608) (lf 10268844169) (lf 10268844169)) (node (lf 7449485359) (lf 855758700152225800) (lf 7449485359) (lf 7449485359)) (lf 15772237994) (lf 981884780365135883)) (node (node (lf 84672462880915) (lf 108860778528776) (lf 84672462880915) (lf 84672462880915)) (node (lf 17114325175) (lf 7305604289999667413014) (lf 17114325175) (lf 17114325175)) (lf 140203773386943) (lf 864774698050256920)) (node (node (lf 2214830101) (lf 122056528871456) (lf 2214830101) (lf 2214830101)) (node (lf 6375989319) (lf 891813892295540772) (lf 6375989319) (lf 6375989319)) (lf 3522871) (lf 9371999917527620468764)) (node (node (lf 55528894341157) (lf 15570862148) (lf 55528894341157) (lf 55528894341157)) (lf 69825364451407) (lf 3219847) (lf 1008911876090232884)))) (node (node (node (node (lf 1138821) (lf 1144034160575987764) (lf 1138821) (lf 1138821)) (node (lf 12416508069) (lf 130856782774366) (lf 12416508069) (lf 12416508069)) (lf 193520556818464) (lf 85765396856839)) (node (node (lf 10537246853) (lf 1144040757645852756) (lf 10537246853) (lf 10537246853)) (node (lf 1499191) (lf 1044946173351772168) (lf 1499191) (lf 1499191)) (lf 131407411994831) (lf 1053962168632688730)) (node (node (lf 10268893331) (lf 14496661516) (lf 10268893331) (lf 10268893331)) (node (lf 13624729795) (lf 7305793443383040573466) (lf 13624729795) (lf 13624729795)) (lf 3260681) (lf 774704905868115996)) (node (node (lf 12819112095) (lf 108862791794726) (lf 12819112095) (lf 12819112095)) (node (lf 132506252353743) (lf 891806189405732906) (lf 132506252353743) (lf 132506252353743)) (lf 3490133) (lf 819749698234925100))) (node (node (node (lf 2483101701) (lf 131949449314356) (lf 2483101701) (lf 2483101701)) (node (lf 10994466657705893576714) (lf 7231817306008113594376) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 195719848542276) (lf 94567328546860)) (node (node (lf 1695879) (lf 1080983765390327898) (lf 1695879) (lf 1695879)) (node (lf 12953526425) (lf 972865489837752332) (lf 12953526425) (lf 12953526425)) (lf 202317723467824) (lf 126453166309478)) (node (node (lf 119307280507017) (lf 15570468884) (lf 119307280507017) (lf 119307280507017)) (node (lf 180325276221448) (lf 7305676353091263610912) (lf 180325276221448) (lf 180325276221448)) (lf 3277079) (lf 9371765730346996776988)) (node (node (lf 87046201075363972919787536) (lf 13153894448) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14967054487) (lf 130856380121136) (lf 14967054487) (lf 14967054487)) (lf 3457381) (lf 1080958476085788716))) (node (node (node (lf 1105927) (lf 105561170018368) (lf 1105927) (lf 1105927)) (node (lf 3288703013) (lf 828753600028393480) (lf 3288703013) (lf 3288703013)) (lf 16108036326) (lf 5637570571)) (node (node (lf 10805715085) (lf 1144042956669255786) (lf 10805715085) (lf 10805715085)) (node (lf 69823350956079) (lf 972891878117212172) (lf 69823350956079) (lf 69823350956079)) (lf 8523800679) (lf 774702704428941336)) (node (node (lf 10537361555) (lf 107762474844186) (lf 10537361555) (lf 10537361555)) (node (lf 13960298692) (lf 7453376406470775062560) (lf 13960298692) (lf 13960298692)) (lf 3162411) (lf 8634058096983858167836)) (node (node (lf 8264866511433774596240) (lf 15973417070) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1558295504352788506) (lf 972886384317087812) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391859) (lf 9371981911925203976236))) (node (node (node (lf 221195) (lf 9372026958916594040896) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 936823494652854280) (lf 7449468967) (lf 7449468967)) (lf 69826572574827) (lf 105558753935371)) (node (node (lf 46731190542357) (lf 122054918258696) (lf 46731190542357) (lf 46731190542357)) (node (lf 140200551833759) (lf 972867689532129302) (lf 140200551833759) (lf 140200551833759)) (lf 140203706269886) (lf 1080947480969510936)) (node (node (lf 87971467575444) (lf 93469494558756) (lf 87971467575444) (lf 87971467575444)) (node (lf 14027448519) (lf 882796790993518630) (lf 14027448519) (lf 14027448519)) (lf 3227975) (lf 819749693805723692)) (node (node (lf 10773348927598900822020) (lf 14497136710) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 140202833862875) (lf 3408255) (lf 1080969471201902644)))) (node (node (node (node (lf 1204359) (lf 1080987063388209204) (lf 1204359) (lf 1204359)) (node (lf 15637880999) (lf 7231754255613330292744) (lf 15637880999) (lf 15637880999)) (lf 123710025113761) (lf 864776894657298443)) (node (node (lf 647185) (lf 131949449314388) (lf 647185) (lf 647185)) (node (lf 11437512784544503578662) (lf 1071975467697684488) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 140203773452495) (lf 123154362826848)) (node (node (lf 6715326495144419672198) (lf 82473304375316) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 55531042021443) (lf 6272631663363885400096) (lf 55531042021443) (lf 55531042021443)) (lf 3244301) (lf 85767544537116)) (node (node (lf 14966579355) (lf 122056931524646) (lf 14966579355) (lf 14966579355)) (node (lf 132506252353681) (lf 127555698245674) (lf 132506252353681) (lf 132506252353681)) (lf 3440987) (lf 8265006130714777223212))) (node (node (node (lf 2483200005) (lf 864791190724673590) (lf 2483200005) (lf 2483200005)) (node (lf 11611234467) (lf 6125039683181291503624) (lf 11611234467) (lf 11611234467)) (lf 1892455) (lf 94567060373548)) (node (node (lf 7600842271574581133446) (lf 123153356193888) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1556634) (lf 7231871351402665394188) (lf 1556634) (lf 1556634)) (lf 16175186128) (lf 1144042957273284714)) (node (node (lf 101715094446217) (lf 91269531746326) (lf 101715094446217) (lf 101715094446217)) (node (lf 12175328519691862294538) (lf 891800691847594016) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 3244315) (lf 864776897073512476)) (node (node (lf 106113677910169) (lf 1769520) (lf 106113677910169) (lf 106113677910169)) (node (lf 14899937430) (lf 127556503666756) (lf 14899937430) (lf 14899937430)) (lf 3391851) (lf 981879283478380588))) (node (node (node (lf 581639) (lf 8855419045659984740416) (lf 581639) (lf 581639)) (node (lf 11611226276) (lf 7674593206973476683784) (lf 11611226276) (lf 11611226276)) (lf 1630363545429098538) (lf 123154631229492)) (node (node (lf 14027071633) (lf 87970057289736) (lf 14027071633) (lf 14027071633)) (node (lf 12953575599) (lf 8191029990041315360788) (lf 12953575599) (lf 12953575599)) (lf 25233924214) (lf 864774695634239512)) (node (node (lf 14698111123) (lf 90170691190816) (lf 14698111123) (lf 14698111123)) (node (lf 1695823) (lf 972891879459389472) (lf 1695823) (lf 1695823)) (lf 3178801) (lf 8634085118581622439964)) (node (node (lf 2885984291) (lf 114361960628286) (lf 2885984291) (lf 2885984291)) (node (lf 14899962010) (lf 1071975471724216388) (lf 14899962010) (lf 14899962010)) (lf 3375481) (lf 864791188308672564))) (node (node (node (lf 1269899) (lf 1080983764853276756) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 891813890416492552) (lf 16040452267) (lf 16040452267)) (lf 69826438324327) (lf 1035933474257109003)) (node (node (lf 46732801122309) (lf 82472767504396) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691389089) (lf 118757322522646) (lf 106115691389089) (lf 106115691389089)) (lf 3227907) (lf 8634085116382599184408)) (node (node (lf 1302559) (lf 107763145932836) (lf 1302559) (lf 1302559)) (node (lf 14966972619) (lf 127555698212902) (lf 14966972619) (lf 14966972619)) (lf 3162443) (lf 1008900880973856812)) (node (node (lf 94569074278532) (lf 114362765934666) (lf 94569074278532) (lf 94569074278532)) (lf 140202833862815) (lf 83571943604235) (lf 123151745450036))))) (node (node (node (node (node (lf 155659) (lf 8053751860) (lf 155659) (lf 155659)) (node (lf 88859811120685952352403462) (lf 14497218640) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140202699612319) (lf 83571944226840)) (node (node (lf 9887580933094851559428) (lf 1080987063388209236) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11215908654132681342992) (lf 7453340364479616499720) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 132507192090831) (lf 123154362794068)) (node (node (lf 83572884127876) (lf 9395634188) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953518240) (lf 7674737329858134196246) (lf 12953518240) (lf 12953518240)) (lf 3482023) (lf 7084324429206577840156)) (node (node (lf 2080595991) (lf 122056797306916) (lf 2080595991) (lf 2080595991)) (node (lf 1712209) (lf 1044942876830105638) (lf 1712209) (lf 1712209)) (lf 3211601) (lf 94566053478444))) (node (node (node (lf 1335443) (lf 131948912345140) (lf 1335443) (lf 1335443)) (node (lf 15637880969) (lf 8781280757807751200776) (lf 15637880969) (lf 15637880969)) (lf 1013431976446263456) (lf 1080949679992307719)) (node (node (lf 1302673) (lf 1053962166686482522) (lf 1302673) (lf 1302673)) (node (lf 104465954168998) (lf 6051252709085342334988) (lf 104465954168998) (lf 104465954168998)) (lf 9372026984762365821102) (lf 126450683117579)) (node (node (lf 18143619751945) (lf 12349243412) (lf 18143619751945) (lf 18143619751945)) (node (lf 15503777987) (lf 7674584212968361459744) (lf 15503777987) (lf 15503777987)) (lf 3293455) (lf 1053928081825628188)) (node (node (lf 18144022470681) (lf 108863060230186) (lf 18144022470681) (lf 18144022470681)) (node (lf 6107586579) (lf 891817184522125360) (lf 6107586579) (lf 6107586579)) (lf 3408225) (lf 864785694508711980))) (node (node (node (lf 13221568645) (lf 1035927977907241014) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 7674566185375712411656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 128108608413863) (lf 1035922479140667403)) (node (node (lf 5435957261) (lf 131949449314404) (lf 5435957261) (lf 5435957261)) (node (lf 532525) (lf 891789696731316236) (lf 532525) (lf 532525)) (lf 811091) (lf 702645111464624152)) (node (node (lf 119309428072601) (lf 114359276273686) (lf 119309428072601) (lf 119309428072601)) (node (lf 15772246211) (lf 891813892027105312) (lf 15772246211) (lf 15772246211)) (lf 3227941) (lf 9371810766343270563868)) (node (node (lf 106113677893777) (lf 13154844740) (lf 106113677893777) (lf 106113677893777)) (node (lf 15034163352) (lf 1071965575314260038) (lf 15034163352) (lf 15034163352)) (lf 3285391) (lf 1008900881242652716))) (node (node (node (lf 1122313) (lf 1053947873035321408) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 7453250292487068925960) (lf 3288719403) (lf 3288719403)) (lf 15973834954) (lf 139646432870407)) (node (node (lf 10134659219) (lf 12349145096) (lf 10134659219) (lf 10134659219)) (node (lf 140200686117023) (lf 1044923084412551188) (lf 140200686117023) (lf 140200686117023)) (lf 1720444884563640414) (lf 83570937200664)) (node (node (lf 15944730714125) (lf 108862389141536) (lf 15944730714125) (lf 15944730714125)) (node (lf 5302214727) (lf 1044928583044513828) (lf 5302214727) (lf 5302214727)) (lf 3391797) (lf 1144000075715608604)) (node (node (lf 1351717) (lf 114362363281476) (lf 1351717) (lf 1351717)) (node (lf 69825498701915) (lf 1071975472126869578) (lf 69825498701915) (lf 69825498701915)) (lf 3506553) (lf 1144014369366392884)))) (node (node (node (node (lf 548899) (lf 1053962166686400564) (lf 548899) (lf 548899)) (node (lf 15503646887) (lf 1900760) (lf 15503646887) (lf 15503646887)) (lf 1843297) (lf 83570936971275)) (node (node (lf 10537279629) (lf 1053968763756265556) (lf 10537279629) (lf 10537279629)) (node (lf 3691405331) (lf 972885280778911752) (lf 3691405331) (lf 3691405331)) (lf 140203907735759) (lf 8053751819)) (node (node (lf 84022336846697872777953286) (lf 108861046964236) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033746499) (lf 1044923084815204378) (lf 5033746499) (lf 5033746499)) (lf 3178761) (lf 8486276978811053899804)) (node (node (lf 6375858207) (lf 12349390886) (lf 6375858207) (lf 6375858207)) (node (lf 12396716473473078771728) (lf 1044943976341749798) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3391829) (lf 8043600165833586163756))) (node (node (node (lf 1089541) (lf 1144040757645852724) (lf 1089541) (lf 1089541)) (node (lf 127555698213000) (lf 1044916486537379848) (lf 127555698213000) (lf 127555698213000)) (lf 6778806307) (lf 94561490010119)) (node (node (lf 1695883) (lf 1035947769116541018) (lf 1695883) (lf 1695883)) (node (lf 12953526455) (lf 7305631306099873546252) (lf 12953526455) (lf 12953526455)) (lf 62129856716849) (lf 1053968763756265483)) (node (node (lf 101715631349911) (lf 114359142055956) (lf 101715631349911) (lf 101715631349911)) (node (lf 4765294601) (lf 7305658338692754096160) (lf 4765294601) (lf 4765294601)) (lf 3162391) (lf 7084369465202851627036)) (node (node (lf 53330676293657) (lf 15570649130) (lf 53330676293657) (lf 53330676293657)) (node (lf 1531270608053633044) (lf 936857579513495600) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3375461) (lf 94564711563308))) (node (node (node (lf 11074183301) (lf 1035933474257272896) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 7010501413119470108680) (lf 26941055131661) (lf 26941055131661)) (lf 127558852591782) (lf 105562176487476)) (node (node (lf 3288604689) (lf 1080990362460094566) (lf 3288604689) (lf 3288604689)) (node (lf 368669) (lf 972885281047347212) (lf 368669) (lf 368669)) (lf 8523817079) (lf 9371648634557661675544)) (node (node (lf 10404098780955983101962) (lf 130851950936086) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 14027415693) (lf 7674728328156437577760) (lf 14027415693) (lf 14027415693)) (lf 3260711) (lf 1080949679992766492)) (node (node (lf 123708011454617) (lf 1769656) (lf 123708011454617) (lf 123708011454617)) (node (lf 1558297154224275530) (lf 130857454469230) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3457393) (lf 94566053871660))) (node (node (node (lf 684626317392527492) (lf 1035933475465379904) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3154468903) (lf 882780298319101960) (lf 3154468903) (lf 3154468903)) (lf 130857655943338) (lf 1053942375476805643)) (node (node (lf 1220629) (lf 111059801817096) (lf 1220629) (lf 1220629)) (node (lf 17114325167) (lf 7305631311597431685142) (lf 17114325167) (lf 17114325167)) (lf 17114710238) (lf 8633941001194523066392)) (node (node (lf 88521223397517) (lf 15570567200) (lf 88521223397517) (lf 88521223397517)) (node (lf 7449731143) (lf 972885282657959972) (lf 7449731143) (lf 7449731143)) (lf 3350935) (lf 1080949680529866780)) (node (node (lf 55528894275589) (lf 130855037943876) (lf 55528894275589) (lf 55528894275589)) (lf 12913153249393756454942) (lf 3416479) (lf 105559827677236)))) (node (node (node (node (lf 1204357) (lf 123152013983796) (lf 1204357) (lf 1204357)) (node (lf 11208532105) (lf 15973810286) (lf 11208532105) (lf 11208532105)) (lf 193520556703776) (lf 85770967089180)) (node (node (lf 11610988677) (lf 1080992560946430036) (lf 11610988677) (lf 11610988677)) (node (lf 34638307680295) (lf 8781559980984648679432) (lf 34638307680295) (lf 34638307680295)) (lf 131407411994799) (lf 119855828107354)) (node (node (lf 10671562903) (lf 122055186694156) (lf 10671562903) (lf 10671562903)) (node (lf 111063963566275) (lf 7453376403172240179226) (lf 111063963566275) (lf 111063963566275)) (lf 3293449) (lf 9371720694350722990108)) (node (node (lf 14966595743) (lf 111061815083046) (lf 14966595743) (lf 14966595743)) (node (lf 16175079633) (lf 127554757722154) (lf 16175079633) (lf 16175079633)) (lf 3539285) (lf 9371765739143089799212))) (node (node (node (lf 4630585349) (lf 1144046255204073524) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 7453178234893030866952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 195719848542244) (lf 819749699241558060)) (node (node (lf 1433759) (lf 9372026973210245202010) (lf 1433759) (lf 1433759)) (node (lf 105565532897432) (lf 8191075021639542636556) (lf 105565532897432) (lf 105565532897432)) (lf 132507192074449) (lf 1144040757645852683)) (node (node (lf 119309428007063) (lf 130851816718356) (lf 119309428007063) (lf 119309428007063)) (node (lf 1663051) (lf 972870988738150432) (lf 1663051) (lf 1663051)) (lf 3293463) (lf 864776895999770652)) (node (node (lf 88521357631641) (lf 13288128560) (lf 88521357631641) (lf 88521357631641)) (node (lf 14564253847) (lf 891820490707484740) (lf 14564253847) (lf 14564253847)) (lf 3506533) (lf 94566053740588))) (node (node (node (lf 73735) (lf 1144019866924777536) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 7010510420318724866056) (lf 26941055082509) (lf 26941055082509)) (lf 1925227) (lf 119855827861556)) (node (node (lf 14026940557) (lf 76974940848136) (lf 14026940557) (lf 14026940557)) (node (lf 69823216672815) (lf 127557845483532) (lf 69823216672815) (lf 69823216672815)) (lf 8523800631) (lf 8043555118842196099096)) (node (node (lf 14698127515) (lf 108861986488346) (lf 14698127515) (lf 14698127515)) (node (lf 13960298636) (lf 7674737335355692335136) (lf 13960298636) (lf 13960298636)) (lf 3195179) (lf 8855419025868775440412)) (node (node (lf 8265006124671624773776) (lf 107764890763326) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12765570287405265141786) (lf 972891881875308612) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3424627) (lf 1053936878858616876))) (node (node (node (lf 352267) (lf 1144019866925072448) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 118756382998536) (lf 7449600047) (lf 7449600047)) (lf 69826572574823) (lf 981890277923356683)) (node (node (lf 46730922074117) (lf 15570370568) (lf 46730922074117) (lf 46730922074117)) (node (lf 9371810785588483047582) (lf 7305658333195195957270) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 140203706269886) (lf 83570937462808)) (node (node (lf 87971467575436) (lf 11006246948) (lf 87971467575436) (lf 87971467575436)) (node (lf 14966989007) (lf 891803990382477350) (lf 14966989007) (lf 14966989007)) (lf 3293511) (lf 864785690750517292)) (node (node (lf 10773348927599370608644) (lf 122059079008326) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 123710025195679) (lf 3441023) (lf 105561169854516)))) (node (node (node (node (lf 1335431) (lf 123153356161076) (lf 1335431) (lf 1335431)) (node (lf 15637733513) (lf 7674476113383164837896) (lf 15637733513) (lf 15637733513)) (lf 123709622460577) (lf 981870486713761803)) (node (node (lf 385055) (lf 1144046255204073556) (lf 385055) (lf 385055)) (node (lf 11437512784544503578646) (lf 7305586270103599759372) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 140203773452463) (lf 1035951068658057312)) (node (node (lf 1253401) (lf 87970862596116) (lf 1253401) (lf 1253401)) (node (lf 6778691653) (lf 738678303040503840) (lf 6778691653) (lf 6778691653)) (lf 3162383) (lf 981870486713958428)) (node (node (lf 12819095703) (lf 15570616358) (lf 12819095703) (lf 12819095703)) (node (lf 1080987069898670224) (lf 7674737340853250474026) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3473755) (lf 864785693166534700))) (node (node (node (lf 4630683653) (lf 8633941017687197483062) (lf 4630683653) (lf 4630683653)) (node (lf 15772000427) (lf 7010483398720960593928) (lf 15772000427) (lf 15772000427)) (lf 61029808136231) (lf 94563637493771)) (node (node (lf 1187857) (lf 1035951067651424352) (lf 1187857) (lf 1187857)) (node (lf 12752076954) (lf 7305658327697637818380) (lf 12752076954) (lf 12752076954)) (lf 132507124957392) (lf 131949449314315)) (node (node (lf 119307280490633) (lf 10066722838) (lf 119307280490633) (lf 119307280490633)) (node (lf 13893198019) (lf 936836688792387616) (lf 13893198019) (lf 13893198019)) (lf 3211553) (lf 8486367050803601473564)) (node (node (lf 123708011454623) (lf 14898937904) (lf 123708011454623) (lf 123708011454623)) (node (lf 14497136790) (lf 1071964475802632260) (lf 14497136790) (lf 14497136790)) (lf 3441003) (lf 8634058105779951190060))) (node (node (node (lf 1122439) (lf 981890279936835648) (lf 1122439) (lf 1122439)) (node (lf 11611226252) (lf 972868788104249352) (lf 11611226252) (lf 11611226252)) (lf 1630363545428901930) (lf 6711312395)) (node (node (lf 936836693155217544) (lf 90169080578056) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12953575583) (lf 1044917586854330388) (lf 12953575583) (lf 12953575583)) (lf 25233924214) (lf 83568521281560)) (node (node (lf 8043492070650799079562) (lf 91270202834976) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5436465227) (lf 1044949473497317408) (lf 5436465227) (lf 5436465227)) (lf 3211569) (lf 8855446047466539712540)) (node (node (lf 2886000675) (lf 14497071166) (lf 2886000675) (lf 2886000675)) (node (lf 122060489179290) (lf 972888583474593862) (lf 122060489179290) (lf 122060489179290)) (lf 3408249) (lf 100062269456436))) (node (node (node (lf 1400971) (lf 119854821228628) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 936849886690279432) (lf 12819226791) (lf 12819226791)) (lf 69826438324303) (lf 1053947873035026443)) (node (node (lf 83418980732527781374738436) (lf 87970325725196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115624272032) (lf 882806692101259286) (lf 106115624272032) (lf 106115624272032)) (lf 3252619) (lf 1143997876692353048)) (node (node (lf 2214846491) (lf 108862657576996) (lf 2214846491) (lf 2214846491)) (node (lf 16040714443) (lf 7305766428382346068006) (lf 16040714443) (lf 16040714443)) (lf 3195211) (lf 94564711301164)) (node (node (lf 30239724199971) (lf 14497169482) (lf 30239724199971) (lf 30239724199971)) (lf 14967070927) (lf 83572212269080) (lf 6711574580))))) (node (node (node (node (node (lf 286731) (lf 139646433132596) (lf 286731) (lf 286731)) (node (lf 15503515811) (lf 122059750096976) (lf 15503515811) (lf 15503515811)) (lf 17114587343) (lf 1035911486239457304)) (node (node (lf 9887652990688889487364) (lf 123153356161108) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11216124826914795126800) (lf 7674701293364533772296) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 132507192090799) (lf 6711574539)) (node (node (lf 85771907383428) (lf 12349177868) (lf 85771907383428) (lf 85771907383428)) (node (lf 1597507) (lf 972891878788300822) (lf 1597507) (lf 1597507)) (lf 3514795) (lf 774704903452196892)) (node (node (lf 6375596059) (lf 15570599972) (lf 6375596059) (lf 6375596059)) (node (lf 7584096337) (lf 8781532975879558823974) (lf 7584096337) (lf 7584096337)) (lf 3244369) (lf 1144008871808237612))) (node (node (node (lf 1597587) (lf 8053882932) (lf 1597587) (lf 1597587)) (node (lf 101166211170440) (lf 7231790284410349322248) (lf 101166211170440) (lf 101166211170440)) (lf 123709555343520) (lf 85769960259595)) (node (node (lf 1433745) (lf 1080983764853358682) (lf 1433745) (lf 1433745)) (node (lf 104465954168982) (lf 6125039685380314759180) (lf 104465954168982) (lf 104465954168982)) (lf 9372026984762097385646) (lf 128649974808587)) (node (node (lf 101715094462613) (lf 104463537258516) (lf 101715094462613) (lf 101715094462613)) (node (lf 15503843527) (lf 972867690203217952) (lf 15503843527) (lf 15503843527)) (lf 3326223) (lf 1080949679992504348)) (node (node (lf 35736342749213) (lf 114360618450986) (lf 35736342749213) (lf 35736342749213)) (node (lf 186922681647172) (lf 936856480001851440) (lf 186922681647172) (lf 186922681647172)) (lf 3440993) (lf 9371810775139363586092))) (node (node (node (lf 10000375941) (lf 9371999931821271629878) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 972865489569316872) (lf 1417261) (lf 1417261)) (lf 131407143297191) (lf 1053936880133685292)) (node (node (lf 2214731785) (lf 1144046255204073572) (lf 2214731785) (lf 2214731785)) (node (lf 532509) (lf 127552744456204) (lf 532509) (lf 532509)) (lf 811059) (lf 8486204919017992585240)) (node (node (lf 119309428007049) (lf 14496743446) (lf 119309428007049) (lf 119309428007049)) (node (lf 15772377291) (lf 7305766425083811184672) (lf 15772377291) (lf 15772377291)) (lf 3162407) (lf 85768618541084)) (node (node (lf 123705863938193) (lf 13289062470) (lf 123705863938193) (lf 123705863938193)) (node (lf 1794139) (lf 127556906319946) (lf 1794139) (lf 1794139)) (lf 3309935) (lf 8634085127377715462188))) (node (node (node (lf 9739988966106397196292) (lf 1080969471202197568) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 7674611221371986198536) (lf 3288719399) (lf 3288719399)) (lf 15973834922) (lf 139646432870411)) (node (node (lf 10403094675) (lf 104462731952136) (lf 10403094675) (lf 10403094675)) (node (lf 12819292335) (lf 7305793440084505690132) (lf 12819292335) (lf 12819292335)) (lf 1720444884563640382) (lf 1143997876691959832)) (node (node (lf 1946378261) (lf 114359947362336) (lf 1946378261) (lf 1946378261)) (node (lf 6375989323) (lf 101166076002340) (lf 6375989323) (lf 6375989323)) (lf 3522869) (lf 1035913684256079900)) (node (node (lf 55528357404707) (lf 14497120324) (lf 55528357404707) (lf 55528357404707)) (node (lf 53332690034719) (lf 127557846040656) (lf 53332690034719) (lf 53332690034719)) (lf 3539321) (lf 105558753935412)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080983764853276724) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 15973679214) (lf 127005875298467) (lf 127005875298467)) (lf 53332689952801) (lf 1143997877296545816)) (node (node (lf 11611021453) (lf 1080990361923141716) (lf 11611021453) (lf 11611021453)) (node (lf 3557072917) (lf 8191237149027105013768) (lf 3557072917) (lf 3557072917)) (lf 140203907735727) (lf 119853479051275)) (node (node (lf 10256524826167014998022) (lf 111060070252556) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13356277955) (lf 7305658335394219212826) (lf 13356277955) (lf 13356277955)) (lf 3211529) (lf 8633850931400998748188)) (node (node (lf 10805829787) (lf 104464745218086) (lf 10805829787) (lf 10805829787)) (node (lf 15101206735) (lf 972891879862042662) (lf 15101206735) (lf 15101206735)) (lf 3424597) (lf 8264961094718503436332))) (node (node (node (lf 872488965) (lf 128650914381876) (lf 872488965) (lf 872488965)) (node (lf 127555698196616) (lf 972859992011096072) (lf 127555698196616) (lf 127555698196616)) (lf 7181492323) (lf 94567060111404)) (node (node (lf 1302663) (lf 1053962167626055770) (lf 1302663) (lf 1302663)) (node (lf 106115288719513) (lf 7453205258689818394636) (lf 106115288719513) (lf 106115288719513)) (lf 202317723713616) (lf 126452897874022)) (node (node (lf 119307817394327) (lf 14496727060) (lf 119307817394327) (lf 119307817394327)) (node (lf 5436399625) (lf 7674593220167616217120) (lf 5436399625) (lf 5436399625)) (lf 3211543) (lf 8633895967397272535068)) (node (node (lf 87045020344130017658339344) (lf 1507376) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 186922681532436) (lf 118760543928368) (lf 186922681532436) (lf 186922681532436)) (lf 3391845) (lf 1035922479140995116))) (node (node (node (lf 13221666949) (lf 1053947873035190336) (lf 13221666949) (lf 13221666949)) (node (lf 3020251173) (lf 972867688592605192) (lf 3020251173) (lf 3020251173)) (lf 130857387475110) (lf 105557411659787)) (node (node (lf 5436219409) (lf 1144040757646000230) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 7674737324360576057356) (lf 1564735) (lf 1564735)) (lf 8121147495) (lf 774702702281457688)) (node (node (lf 10404368998033136959498) (lf 91269800181786) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13624713357) (lf 8191237162221244547104) (lf 13624713357) (lf 13624713357)) (lf 3309863) (lf 85769960718364)) (node (node (lf 123708011454609) (lf 14899675230) (lf 123708011454609) (lf 123708011454609)) (node (lf 1558297154224275482) (lf 7674737351848366751806) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3482023) (lf 1144008871808630828))) (node (node (node (lf 1138699) (lf 1053947873974894656) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 891787497708060680) (lf 7449468971) (lf 7449468971)) (lf 1957999) (lf 100063611633675)) (node (node (lf 46730922074131) (lf 114358336749576) (lf 46730922074131) (lf 46730922074131)) (node (lf 17114325151) (lf 972865490508840982) (lf 17114325151) (lf 17114325151)) (lf 17114710206) (lf 83569595285528)) (node (node (lf 86322065875085) (lf 130852622024736) (lf 86322065875085) (lf 86322065875085)) (node (lf 7449862223) (lf 972886382169604132) (lf 7449862223) (lf 7449862223)) (lf 3547567) (lf 9372026939125384740892)) (node (node (lf 10773132750418740527108) (lf 111063962566726) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 15101321435) (lf 3359103) (lf 1035933474257109044)))) (node (node (node (node (lf 1335429) (lf 1035951066443415604) (lf 1335429) (lf 1335429)) (node (lf 15637733541) (lf 6124949611188743929864) (lf 15637733541) (lf 15637733541)) (lf 123710025179345) (lf 85765396856843)) (node (node (lf 11611119757) (lf 128650914381908) (lf 11611119757) (lf 11611119757)) (node (lf 34638307680279) (lf 972891877848776712) (lf 34638307680279) (lf 34638307680279)) (lf 140203773485263) (lf 119854821228555)) (node (node (lf 12282175639) (lf 15570403340) (lf 12282175639) (lf 12282175639)) (node (lf 1613893) (lf 7674737332057157451802) (lf 1613893) (lf 1613893)) (lf 3178765) (lf 819740897712701468)) (node (node (lf 10671579287) (lf 114360350015526) (lf 10671579287) (lf 10671579287)) (node (lf 15101206673) (lf 882806693443436586) (lf 15101206673) (lf 15101206673)) (lf 3359067) (lf 864785692092792876))) (node (node (node (lf 1409392645) (lf 139646433427508) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 7674539163777948139528) (lf 11745468587) (lf 11745468587)) (lf 1603336999258325028) (lf 864785690750451723)) (node (node (lf 1695903) (lf 1144034160576233562) (lf 1695903) (lf 1695903)) (node (lf 12819194011) (lf 1044923083875680268) (lf 12819194011) (lf 12819194011)) (lf 132507124957392) (lf 128651921129578)) (node (node (lf 88520954912905) (lf 87970996813846) (lf 88520954912905) (lf 88520954912905)) (node (lf 12175256455500754599946) (lf 1044928582776078368) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3326231) (lf 8043645193033766928412)) (node (node (lf 106113677910173) (lf 13556596784) (lf 106113677910173) (lf 106113677910173)) (node (lf 14966907031) (lf 936856486981271620) (lf 14966907031) (lf 14966907031)) (lf 3457383) (lf 1144008871808499756))) (node (node (node (lf 188423) (lf 981890278594658368) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 7231871349203642138632) (lf 95119232770189) (lf 95119232770189)) (lf 61030076604459) (lf 119852807651339)) (node (node (lf 10805715081) (lf 81372987424776) (lf 10805715081) (lf 10805715081)) (node (lf 69823216672799) (lf 7305586274501646270484) (lf 69823216672799) (lf 69823216672799)) (lf 7986798647) (lf 774702706844860440)) (node (node (lf 10671579283) (lf 111061009776666) (lf 10671579283) (lf 10671579283)) (node (lf 13557596300) (lf 1044943975939096608) (lf 13557596300) (lf 13557596300)) (lf 3244331) (lf 981870488727535644)) (node (node (lf 8265006124671624741008) (lf 108864402407486) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 122610245001371) (lf 8191291225207982391364) (lf 122610245001371) (lf 122610245001371)) (lf 3506547) (lf 9371999926323713490988))) (node (node (node (lf 614411) (lf 119853479051348) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 127552476020744) (lf 11745452199) (lf 11745452199)) (lf 62129856897071) (lf 1008911876090232843)) (node (node (lf 46732801155093) (lf 130851011411976) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581121) (lf 972870988067061782) (lf 1581121) (lf 1581121)) (lf 3162371) (lf 1143997876692221976)) (node (node (lf 86321998758028) (lf 12349374500) (lf 86321998758028) (lf 86321998758028)) (node (lf 16040730831) (lf 882806693175001126) (lf 16040730831) (lf 16040730831)) (lf 3342663) (lf 94563637559340)) (node (node (lf 11611185315) (lf 15570878534) (lf 11611185315) (lf 11611185315)) (lf 17114603743) (lf 3473791) (lf 1144019866924613684)))) (node (node (node (node (lf 1597575) (lf 1144037459110920244) (lf 1597575) (lf 1597575)) (node (lf 12416491657) (lf 972854494452875272) (lf 12416491657) (lf 12416491657)) (lf 123709958062288) (lf 85770967482396)) (node (node (lf 81605370723245044590002182) (lf 139646433427540) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091751) (lf 972859992279531532) (lf 105015777091751) (lf 105015777091751)) (lf 9372026984762366017742) (lf 1035951066443415563)) (node (node (lf 18143619768341) (lf 90169885884436) (lf 18143619768341) (lf 18143619768341)) (node (lf 13222035588) (lf 7010501426313609642016) (lf 13222035588) (lf 13222035588)) (lf 3211535) (lf 1008892084880834588)) (node (node (lf 14966579351) (lf 130853024677926) (lf 14966579351) (lf 14966579351)) (node (lf 6107603027) (lf 972886382572257322) (lf 6107603027) (lf 6107603027)) (lf 3490139) (lf 8486367059599694495788))) (node (node (node (lf 4630814725) (lf 9371810780636921724982) (lf 4630814725) (lf 4630814725)) (node (lf 11745452195) (lf 7231844327605877866504) (lf 11745452195) (lf 11745452195)) (lf 13208400242012121219110) (lf 981879285827190828)) (node (node (lf 1140957193) (lf 1053965466160939104) (lf 1140957193) (lf 1140957193)) (node (lf 1392794) (lf 828755799320117260) (lf 1392794) (lf 1392794)) (lf 16175136976) (lf 139646433427467)) (node (node (lf 119309428007061) (lf 12349259798) (lf 119309428007061) (lf 119309428007061)) (node (lf 14698537163) (lf 118757993611296) (lf 14698537163) (lf 14698537163)) (lf 3244321) (lf 8633941003393546321948)) (node (node (lf 88521223381137) (lf 1900592) (lf 88521223381137) (lf 88521223381137)) (node (lf 122060287819926) (lf 936857586492899398) (lf 122060287819926) (lf 122060287819926)) (lf 3457387) (lf 8855419034664868462636))) (node (node (node (lf 1237127) (lf 9371927879724791709760) (lf 1237127) (lf 1237127)) (node (lf 95119165653132) (lf 1044926382142177288) (lf 95119165653132) (lf 95119165653132)) (lf 1630361895557480490) (lf 9328951348)) (node (node (lf 1543675923) (lf 91268592222216) (lf 1543675923) (lf 1543675923)) (node (lf 17114341567) (lf 7305631310497920057364) (lf 17114341567) (lf 17114341567)) (lf 3080313) (lf 83569595023384)) (node (node (lf 1286173) (lf 10737811488) (lf 1286173) (lf 1286173)) (node (lf 5436465223) (lf 127557845647392) (lf 5436465223) (lf 5436465223)) (lf 3244337) (lf 1053928081826021404)) (node (node (lf 11476967587) (lf 15570812990) (lf 11476967587) (lf 11476967587)) (node (lf 14698496154) (lf 972891882009526342) (lf 14698496154) (lf 14698496154)) (lf 3424633) (lf 1053942375476805684))) (node (node (node (lf 1663115) (lf 1144034160575987796) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 127555697967112) (lf 16040452263) (lf 16040452263)) (lf 110620845065368920025317422) (lf 1080969471201902603)) (node (node (lf 83418980840616371454885892) (lf 90169349013516) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953567416) (lf 127555698081814) (lf 12953567416) (lf 12953567416)) (lf 3260675) (lf 1035911485232824344)) (node (node (lf 2214846487) (lf 111061680865316) (lf 2214846487) (lf 2214846487)) (node (lf 14966972615) (lf 7305793449980110340134) (lf 14966972615) (lf 14966972615)) (lf 3244363) (lf 1035922479140732972)) (node (node (lf 10846928735012479320070) (lf 122059347443786) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 17114587355) (lf 83571944095768) (lf 126450682986548))))))
set_option maxRecDepth 524288 in
private def p20169 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xca2661c48d09d9151e0ec8c970a8e07fa660c05f033a02ea65fc3f709e132f605f802f00cd106e20d81d49977051465cc41d078932de16e80ba996b06846044cb388d61292658c485017514f60d880850a3214f2653c383194d30261408c0883e70c6c0f94c7d8a56146a5f2cc7d03612f8e5f2836f17c5329e2758ca2801f043c609800e98d731ac2864c8d991a043a651c281094d325618c80fc97f30e045fc4c93833a039408d4c7b830a038c087423584ca31ec11a4c7989d60a0417a4c73800631b6288806698d714b428e4c67861e0c7a2a9c24d04ca01d42f680030aa5317e2b1810e98ab314c0334c4b87ee13b2608c2671817030c01c82550bd917c606182670072076412a81ff0a92317428c855b01060a140af82f7181504462a68c130221154e13285528bdb01c463345eb80e231ca2f4c0590bd91786021806c8bb305fc62f45d784d231522eac36718d5174603d8c108b9f05fc653451d82fe14722e3c17f192917160388c4a8b8709b4636406780aa019a0a6c073029907fe02c81fe810f01c4043423580ea08d20a7c073029d020e0388082867301dc19c432380b60c8a102c0590409080e02c82028223015c088410f80ae043a086c05702190cde03b8336867701dc19d408580e202122dfc12d194516c62f085d48b5717842d844fb8bb213ea2a2c5d90a8914ae2ec852a813f17a404f44f78bd213da2bdc5e90b8515be2f4857a8acf15bc2b345a98b5616a22cfc5ab0b3d164e2d585928b73173c2df45b78b9e16da2bcc5cf0af116ce2e785b289ff17c427f45a38be216e22b6c56d0b4516862d085c68a8317142a044f98bd613e22a1c5eb0a85132e2eb84ca89ff1744265400f89fe003a27dc4fb001d13e627c800e89ef13dc0074c63818e015463c417d82fa318a612c07d18492ffe06d8bfe84230184108424580fa0912194c0630651046e02f811a813301e404c415d80f60572093c127192532be0228c0497d701845f545538aa608d2648c05f032204b408d4c799922019a631c07301c205840a64c45819231e2095c05f032204ac08d455598c61552020c04100ba3112656c41d073932ae1ef840a995301c406182550072020a653c0df023e0432652c027002a0c7a651c06103220a8c08d4ca184f612a2100c059040101b602e806c993f0dd405d4c7398e6021a2b8c5390ae1327615882a4993715c42bec5eb0af90d2603f834883df07bc16182848a9f0a642a74c4b805e021a28ec0550246043a04fc51d013d17b662582008ba717b42e984ca992f015464b4c998a22157a64bc03300cd325609180c704ce153a634c05518a1315617c82888a9f015463485a10a9e07fc005800318a931a602a85150a6a31a262dc00f013e316c27c45598b421562649c0e5190115de2b6857698e731cc04f451f8a3e027a648cc7d035d323e288851a846701d41194c8d8ac614fa2c4c4cd07ca15aa281c5030b11310e1cf8c428a0f141c2c945a78b4e104a645c5f30b3317b42cc45df8bc2177a292c525013d16362f6858c982f114425f45538aa6305c1424c8983920c0a643c395097517be2f885ef187132161bb80ba99070e0c205452781a2149a640c05f033a0a8408d4c7f8bd2154a2a5c5d90a9531f629f85118bb2144263cc05918f113f602b84fc8a63036c20e81d68a430c441ac44fd813e148427e8531022131ee2aa8c63050d31e601880668a3317ac28c4c47988e0a1a636c07500b2077463682350a9217ac2aa4c7783920c1263ac05918d931ce28e85e90a2d31c60618255050d149e03c80410131140e04f85030a4d31be290809e8ae717642b94c6d83ba0802635c30d064504de021813698d3019c000810c98cf020c1428c658a32318e2f5855c98c30dc405d45238a46027a2b1c5d90a61148e2918c130219140628085628a5b17a42964c5980ae316262fc0570066031c0918c5180ce173604f85cd0a19151e628854698bb17a42a345398bd614e262dc5eb0a3d31660718c57813e148427e8531021d14ce29985c50a993156086806718a714b4628c5e90a1914a62f58528981f01fc6074c4f8a02153a626c5f30b7717b42dd4c4b8a9e027c280852498930a14623c09f0ab617362f4851c8a0b14142e64c4581a201b25f8c4cd17e1307e24484ee8ad70e1c60f45098a1215aa621c3a91883164c26e85078a0e1792285c50b0bdd30fe08b82a8987b02341ac4c3b899e136261cc4cd09d115962f685648a17142c2ed84dc986f133426e4c358b1e0ea2619c4d509d115a62f885688bab1754265458f8bc2163a618c58b0b2f17c42cb4c2f8b2e17c42ed4c2d879e30ae265859b0bc21752614c08d038e05d2613c1c5011a05d2612c2770489308e1a383529843139425785ef0be2172260fc4d9175310442d3c5df0bc2169a566cacd04aa2ea260ec2bb057e01f40ef82790489306e16f82ba983301fc1bc83130691305e2f4855a982b02a405b81d2826f017406b813700d9304e2e28532982301f415f4c0f86f60d22606c1450789300e02e80db1805302e06b819102560742604c3830175301e1ae838c980b035c02e8c03828601b2600c13907892ffe20d8bfd86ea0e725fdc37317f3018c187832897ef0dd42054bf589b610d45f9c5dd0b5f17b42d74bf189b6139c2ed8bef8be217ba5f6c4d109b92fae0f082770421) (ReplayFast.packedGroup 6 0x2a6c52e8b07887a11446c44a978712017454b805d071234f453e45479616361c69e83891752151a569c57d0a911abe138854e8a8f36346c38b0b071202cc05180610d5e346c1ce8b8f04422dc401981d9176203241338ad30c16019c2a382b3056214345938c5d04012b4e0308b8f04ce017c58380af014604740918b5b03a6075c0af817105ee302c56946af9b220cb46c68389003e004422886af1b260c7c5ea8d7717b5364e030843d1331364603189f29b1f11441ce4d8d9616361c69e8a0c9b132ea43574d879aea3616031892a9aeb0cb463e4ba99752137a63ec01f00220c7c4944bc3805e31425ddcbbb065a2f0a585cadf065a2c2a5cccd7500120c8a585cbdf13892b7e03189c68713018c63e8389138d2a865cc824d174528a60b48a288c0f181c58581651559181e0b4816115410e266c2833118fa0e2408e860695af04940918ad6944f018c02f8aed02422b7a303c063003e00441e28d86871336141988c7d0712018c02f801f00223624303831f17a6289c58081450062037c3048b4a8c1f00c406f860998aa1472303c331070e182c26f85dd0bb616bc5f786050c1210cc3038d8d08de122430784cd09c936360318061089d362e1a384649b1336141988c7d1b12182c26f85dd0b1a03b41d785fe9b13018c00f8011027e361e18f8bd29b0b31f46c1c05d00c623aa6c0c09706b135fe0ec8d729a7b04fc1e24c9b861a34f464d833698fb0cac1978bdf18f935f616f84ee98fb01744744c59861a0cda5f4c18518b12f7e00f8011063d2f4627584ba95cf0a642914a29810a31f407e4433885210ca513c063144e0cbc1988ae6944f018c02e8a290656289a5dac32f06622ed2593c0af00c6017c5838bdf053210f45e88c7917d12bce5798a4f02462c9a088c111040935ee0aa817295bb048c0928adc9af30b7c1814bbf977e0cb45db4d778166028c6ad4d7584ce15ca6b9c2670bd1299e0ec85a184e608022c0c38106510f2e19c847f0b4216020a7c3cb029d28de03a807314ce0adc51b4d7180ae062c2924d6f85f60ae26b6c0d302da02623a3c1cf072e108a377c3970d8b071c21145958a420d52180c2ad060116462c885950d8a03dc3a3459581e203e437745918dbe1c8407987fc8acf12242764437863a0ebc2c885950b66159c21b84c7898e0a426b5c31d1ad310ac2194d6787b20de41e04cff83263442626c3e519fe13142618459189a139267fc3e519fe35826b2c31d19f9358e1a383568d3f11cc215869f08b135861f283cc9abf11c421784589abb025c12e4bc580fe01f42354bbd977a2a041968bc4957f095455f4d5b896a0e720e6c1cd0609164e2c983a69ab311bc2774d5789a22fd26a8c07900f635426aac42b0869354e03f807b07e60f726a8c1c902e9353e1cf83a89a9b01e42f3c07b02e9142603e807904b90a76268829d09ba14242f34d4b87ee10826a4c3e5079d351e0e083009a8b01e403d81c302e9350e2d885f49a83120c25d4d3f80ea099429244f780b2076427b4d3d86d20c3421e83229a7701dc1b3809e9a7309c40c68c6e9a6f11541224d3589a6139a699c193017517be2f785da9a6310ac5fa4d2f8faa34b6162886e9a570e7c1e74d298872349e5f984da9a4b1ed416288529a37017c68d4d23885610da690cbeb0455347e68880bb00f60afa68ec4b1107b14142f147df8fbe0b0c41e4d1b80c60efa68cc4ad08ae07ca68bc04d0209345622382108d4b115c19c414d830a038c0a640c5818a12b401c86a49a27323c0414d1180fa09e405d4d0f8192019a686c4f90a1d342e033850f0a32171262bc05718ad34261268d0783ba08ca56dc08f04b9155613282850aaa08ca352c255010e3194143437986f21a9256bcad915b60ec456b4d0588b6340e1678d0184620ae267fc59f0bf216742dc847308b21304272447d85b20ae21f5c3eb08fa1392675c09702f11ac62148434821313346214103821200540814235846a1ac235ac47309cd1ab613c82f48d4b0c4c194469f88661a462d585bc8d130f9420946238bba30da11ac2350bba33aa11ac6a50b7608d466d86ac846b08d434f86890d4a166431186b5099a01cc03b8ccd09b21a442f283470b5233f418b8c23070a10441f083d899fb16342d78433098a0e9a11ac6890b3201cc03b8ccd0d220d1c03b859900e6333411a869099f716341d34cdd812e337267cc09702aa05da67bc5b908bd33d608b82a699e708f415f4cf188e61172677c155057533b61a383d899d7188c61b86b487a30f941e84ce980e601dc6668c35873e30d42cd4ce782aa0f6a672c3170865338e1d483a701da0c5c66ec17906b2068c1c284148cf701dc03a845c8cc3123c24680bb038e0e6c21141c7838e06e405d4645847a119a311c07300ee191435686610d121a9416582c319b6188c33d85c11836167c0aa8ccd0d21191666e866105921914670c23d0571337633082c319b9337e0ef824499bb0b7c33d4cdb80ee01d46674cd989b2335e2ef85bc99ab166c2ef84dc99a70dd4668c39b0175333e215845e999b0e7c1e9457380b215d42b98c4f18de001c1004ccb80f2034c05d4cc9984e02ec03c81748a4314841a4441b81b6106a64fc19501b6327a663c2f90302318a2a2c1890532043211ac3ef07b107ce12481db046903fe295854509f607cc07f4cc586e6)) (q (ReplayFast.packedGroup 6 0x141a303c01b151a2a6a2e6c2670a37033462b40b180be24fc02e80b10756048447240b180ba02c447241fd806e01c406f817f14e6030428d85170ac613ec04f81fd021911fe62f851a816302c4064801b065a2f7c5d040b1875600c4033801b065e0eac01880b100c6018402f8053003a1434287856f0a3211fc5dd8b7b15fe2f2406f834b06a22f1c5658365061a0ce40438b0708aa091c1228b9a88ff2f7c23f457b81be043a294c18b021d147606f8c6a88ff1434296801b065e0cb41d5805f17722edc57e80df08fe107428e8b4288ff006c196806116ee0cbc5db85150a0214342bd8c5d016602c4051806300ba00741ce8d7709562ef45d0836d087a09ac1438c7508fe091c69b8b968037018c4e38bdf00350c660ec826718160c6417b851b0a9607fc14982b48633095404140fd84ce032453d401b9b06018c00d8a8100c632ec4f9401b80c6006c07e8b3a834f062435740fd8756018c02f801b15da037c0308b2d168a03b46c18a27188a099c2868c7f0a5a15145a380fd034e2ab430382b71a122cca0d3c3ab1b06006c0318b4501fa057c0768a2700c22cb462285150a02099c06480a30022026412382c7050903f6031805f15da037c0768a2700c22cb4622850d0a1e14a428c80c9006203f40d38b550b9a2d2c18c8b57010a2ab41108b2309ee01dc1a68b528b9b018c1a880851559069e031801f00220e141988a528037360c031805f0036069c2e6817f160a0cc45ef8b008b9b360c1d5812500c6018402f85cd17162c145d6860981be2baa2e6cd83075604940638031169a0e2620683888a9f031c0188608834f006c6c183ab024a031c051806300be00440af816902c2069c5828acf162e05fc04c824700be018c582806117162eb430f8c450a9e14345e78c7f056e341c5ce41a7875605a40af8d83024a031c03180a300c2017c0298011066217345148af5153a2c0404c834f048e2c0c57c861f00ee0d74622850d0a2a027c28081a7050928a60af83ab1b060cc42e6816900c6028c030801114522de455e8b7f171a02641a78b75171201dc1ae8ac5171e0adc5b08b7d04d21762562c22104b528a61d580df1b0605a4092806314522b14575cc6b188928a600d8d831452018c1a78a8094532f7c1a9461f80c6099c138826d174a0adc5c945cd82c20494063806300c2017c0298607161e2bac589817f069e2c5403b835d1622311413385cc815f05fc0638b708037006c0bf805f00c6250a00dcd83075604940638031003602bc5cc80ed00c6017c5ef894313c224340bc80df02d228a418e861e973302cc051839d024a018c02f8053069a250c4f7807713ee12d44da89f906d20002057c06300c2264a00dcd83075604940638031003631b429f401b881a360c1d58125018e06c41d5801b02d2018c486401b82c2057c057801b173205741a6806313e6105c1ec4b9980c625521c4c40f071129ce0b48a72971f028c008825701312c1e03a81dd09f12b7e01b8a738182021229ec1690a792916031805d147e29141958a4094b70cac52d4a1d943a0cac50d469b94da0cac53943ab8756017447283ab15be017400d80110d36235a1d5c3ab15be018c4e38063160e24aa5b8c123169b2f940334a9784aa021a2a3c5e309bd0eae1d5811d152d0eae197832d0a8e0dac5ef8adf00c6018402e8053169a062c5b88bbf17762ddc1d58d77177a2e8421e80c9173200021d5c36b07860eaa5b8cadf065a2a5c09f8c7c952f0cb454b8c7c8757062c206860b0bfe137c2ee858d07560e841cf8b5b821e0fb42b68536969b017c4a045038a060e32593c1d903fd2c1e09f8a968a0f141c1d34adf8a8e0f8468d40018192099c04f8c570a1a00040334a8193e20cc44f04a5d865e2f9a2a3ca5d1502151c5464a9183ba17a2546c32d17be279a540c5471b2129fe1368c7494fb09546854a7b8312153a2f7c5ef186d29e612a8c4694bb2a6c2a3ca5d0a8e017454b813f11c91a1602e88ee8a8f151c52e8685065a0cc418b806314f2105c4fa4a7980c6006c008869b177d1a162a38a5d00c6007c0088685082e29e409f831f176a2eda53cca9714b9294e18f86a196960cbc5a6469d97ae10745a7469b827e0412342cbdf13d1151e2a386a1152229e434e84cf09b217742c6869b065a1a1234dc69b14ba017453f869b14ba34f42a386a114f21a7426784d90bba1634548806100ba294c21e8a811aee29f41958685875e1a1253cc01f00220c7c52e8a910d362a3453d80b30146017456f8a790656363c53e4adf8d3634f452e4a8d94f6017453fcd3d14fd29ee031801f002229ec69e831f177529ee00f8011063e0cbc05980a300c611441ce8d3d177d1a6e2a3805d0d0a2b7c53d869b151929ee2a386a10d0a0c5c53d4adf8a8e1a84548832d0d0a29ee53d84de9523151c52e806317be1a145488bd30d370c7434d4a91878a04fc56f4a5d94ba361253dc5dd0b1a0eba52ecd7514b9293e26c84ff0bb5151e2068547149e297602e88d6949f10342a3806300ba293c53d8d3d1521293e54b83890a8e02cc051806100ba293c53e8a53073a29fc6bb8b071501293e09f8a5d0a8e0174527822115312c2e26f860a953701744784a5d8a8e297402e88f494bb297469e81e500c201741134a97803600440824a5d8166028c2a38a97073a35dc1c4806100ba) (ReplayFast.packedGroup 6 0x103e4b4840f1415173660b84a88b8b30dc2158cd708bd168630a82c70c990f2e1b483ca8af3030c2f6456d80b234e22a9c0c30aa5156606c85e083c301e40f0454f80722a5a0c3c4731899053e0c3814e8a8b03342eb453f80b617520c2c19b030914f601b8a728a7309fc68a4537834231e220dc195083514be02b85ce8a5302fc2e2452388a20ca228dc15507b9142e1c1850784f602ea27bc2c3059218da250c2df09e1127e0e4842288ff0b8427743ef86fa09ec23184a287db0e0c0d084eb08150eae5e38bcd08ae2e6a199c2cb059a1e120feca9914ba2f820cec02f0339078602e80d1181102162668084836311042c041af83c230920cec0bf1a26019a0c2c37b07ae102a0b2c0e9190105361a2846481ff00c468740c1833a0bd2058c49f01721282051c23d04b502762a18548810f012c04c408380e6038c0c28c5a807b00f407f4063808a01b2029c43d0b41006e029801b00c60cb402f8bdf1281018e02f805d11b2014e00d80630c0e2f7c04e832d065e014c04180870d42106434e818b0145021e00d809d065a0cbc5ef805300c22e041d581210c122e9a041c01b013a0cbc1d5812101062c2c2f285a90c3e021a029c0830c0e32e40418607078a020c1d5809d024217ec00d832d00622f7c30380df00c2103420b805302fe031c0518b830c121abc29f40a3881a0eac04e812100360cb404180df06d614a429b85ff0ada182c28383ec80a701840298b4f1656062c1b580011671027604186070756017404e811f078a028c20e88da81470eac303808317be027408f83c500c6017c5228419078102760418607078a020c305808317be0eac06f801b0bfe137c2ee858d013a0cac1af809b081a017430083ef151e062c5ad409d89be178c2bc8333010617fc18e860481370e7c1d34087882a180a042c50b09c9020e5ef80830c0e02c40a2811d0756037c00d805d010a028c0a681af02fe026c1a68087143605a423f8ade810f0d340bf80df00ba0c2401e809d06da021c28c8a73144635dc512409d869a017446a817f00c2017402980c103fa027452f8a5104d635dc530416180c6017c1e0409b823a051405181af01be103420b8161061200f40bf805d069a059404d836b0a7a28820b2c06100ba014c0b28a5103fa28620b2c17f01be018402e80cd0a7a285c0d88a2082c305fc030805d14ae29b45478267019a0dac62b414d8036181c0418085014602c40a2811d0756037c030805d00a605340b08365061a059452b8a3f14da2a0c133817f019a2b9a0b2c0df00c20174029803d02ca28ec5248a3d0a8a14bc27c81d9044228e20b2c03d01be018402e805302ca29ac5288a770a8a14bc27c81d90442292a0b2c03d01be018402e816514aa09a41c44165819a05fc06f805d00a6099c637852309f60a640ec8a89044229320b0c06100ba014c5218a5914e22a140bf80cd04ce0be414c8a93191a06cc291840d06da35dc54a414d8036181c04180b1028a04741d580df00c20174029816514862964545817f061200f40438539160e299415b8a3502c205321c4c17f0a35059600d80b10c0e020c04280a3028a04741d580df02c906c60c585cc82cb01740d7817f0362059406688e28363018402e88df04ce238a0d7c05d11b505961b28c568147028c03b805d021f0d3447640a380e2017446a40878a5e043a042c01b0106017434d86070162051452280cd02fe04741d580df010a1a141c48c8d03650216041801b010a0d7c342408580ba020c00d869b0c0e02c40a28a4505f2021c50e808504ce03340bf811d0756028c029801102ca0cac1c48a83035e06c40af8161013228cc12382b714c60774190c2330ab234fa0d7c17f01be32320b2c145148a0be40428267019a05fc08e805d150e027402e8a36813b037c62b40878036020c02e869b0c0e02c40a28a45019a05fc08e83ab01be05a464681b107121a12042c06100ba296c52b40838c0e02c40a2801b065a06bc041808506a2258a042c083075600c430380b1028a0474030808516622a9c11080bf163229f45944085810606bc30380b1028a006c1d58321010a02fc0648aa8810b0d2c0a2811d01be02cc051809d188a14342968529010a059455a84ab082e0e72042cc450a1e14640188085010d027601880df15522d0404e82211639059601880df188a099c28685150a020a1c0428ab7155e088403b830d09ee2a92042c0df188a143429685450a1e1464018809d010a09340b2854f04422c345a482b7166d153e58f8b1b056e2c22190c08300360cb41d580310c0e02c40a2811d01be2d44555809d04422c82041c1af00360cb41d5811d0642182404183511365020e304832d17be020c561453f82fe037c2a785630a7e06c40b48ac28d5f031c1a88c550a9f14a45d54321835e006c19683ab0c0e0f0c0bf80c700620c845ef806100a62e1455d8d7700e229cc5c38b730a2e0db4135809e864301841a88990835f006c1d586070162051408e854f0641020e063803100ce05a40bf80c70062143c28985190a82020c16281ae86430cb4197803101be018c03086a1165e2d741908ab104420274592432186420884592432180c22cbc018805303b20d3c5ac8b3d00ee0c346868c44813b076403880bf192e14342968c5d09ee043c190809d0401187e1d5854f81be153a283c4df073e))) (q (q (ReplayFast.packedGroup 6 0x25c03f83350b7a17042c7859f199a052c0bb80ed075a0c5c6c083710692007c01380190e7128fe239869f095e0c5c1c28d80947b135416884e6943b025c19a880d100220c44178109899a04240a58a44821305dc0768108943701fc0e4874702ea108c0a88c608edb13b411b809700fe0df41a4801f004e00641888d810e720adc278473982ee05d408280db036b06d405d461f846e025c11883350fde1ce430f87fd0ff2201c402842b08be16f42e085b90b56167c2fb87610ff60e546c083171ad11d861f283d10e8729ac61c461f866a1d0c1ca8d81062e187c52d85dd186e1a444134743812e0cd43a1839f0ec21d7c40a842b08be16f42e0858f0b3e1db23b0c829103e10ac22f85bd0b82163c3b04a19904e20dc51f881c8e870cd440488110b8a204a0c9c09700fe0df41a4801f062236041cc80bb02a205d40c982ba8e73208c40688010e861ce23f7c4f11986296415b8349143605dc0ba802700321dc60df81048edf13742ee858d0b321db61d48ccd01da052c0bb40b381660d223b2c2eb09e91d8e2ee85e50b1a1d862d48ce2896f0e5422884b68ebf0e7c529859b0b32163c2d28ce28e730cd4643883110321ce45298a83062e166407685a519b91d5e04b807f097628e41a58399147a1d560a880ba8e87025c19a837d094a292c18e87388beb1c8c16387ee8baf297c50c85f488c3134c23d84610bae16e41678a1c8baf11842e0859f14ca3332264c47517e1117626483a882c7058c0b0833508ba175a3a0c2cb05861d0a34ec729058e1fd22ebc2310bae1d7c3a0869d05961d3c53e87508d3b1a741658a7d0d221d9234ec2cb0eae1d8c3b8839f19e216f42c783a9051e1a723a0c76d0e820b2c3a6474184620b2c3b787410ec21d54266842b073e117c2de85c10b62167c1458ccd0e62052c52ac2d905751db6165876c8ebf295453982cb0ed61d7c53bc737186d29ce16587688baf2a142eb8807100629f440245d7950e29cc394872b14f6175a539ca7314ee296c6788473099a17042dc859f0bee333453584e694ef29dc4044a73902220dc1cf8a7319e12a1e4078727104a0e7c215845f14e716f42e0858f0b3e29ca542c831105e20343928801099a0e7c26c85dd0b1a16645394a83986a294a53eccf114f7133466c4a778856117c2de85c10bbe163c2cf8c3709b2204c2618a73999a059c1d44a3f947e294a536c5df09bd28962ee84de88bb13c416f861509da117453684f105de0b7c118833506fa286c047826103ca0b2c161869d0e75117653684ed09e20bbc16f8231066a11bc1be845d0692286c51285bb0622023c2e5835914e30e142574a6d89e20b7c2ff4a1b8692007c68847458e8a286a535c2cf14cb052c15d46018586213a2ffc5ff0c01298e2dd8a618b9612ba52fc4d308ea139252ec2cb0ea1296e4148691100d295e165876a911b223444a474185861d02446c47511191d1616582c30e892956165874a911f11cc23d888e8d9b03e407b86cc82c728e40b14a53873e3582526c39f1ac2290e2668cd48d2310ac3488d6a8e73203440c8831073e358461883a68e6f0c7434dccfd0bb906ae028831e82c705841a48a4d0622007c60c807f1486095c0b181ab07320d620d5c23714a602ea0b1c25714960d240f2801f147608dc03f8a55017629640b182c30e720aec16782cb0e6e1d0c3a283e50bdd058e03f82370692007c05d8a4b147606ac19a8231147601fc11b8349003e02ec52580270032041c52c816304620cd4163872108561a6a0d5c801101a1c943f8881910460e7c0d58a57097612fc2288ca114b30bbc2784a57870a10542d2831d19f529561cc80dd044612fa521c1610692007c11b8c1900fe098404780bb1486294e0c883c094870cd40b08a3b0692007c0138019020e2934130834d00fe08dc04780bb14a60aec17782e914aa17fc1618a4305161cb6165872c94ab08c4300816314a20b1c38e87290e561c5c38d839f17da30bc6b04a438e72185416587370e861d1439d839f099a10ac6158d6082c71fa438c87eb0fee290c1f2816302ce2b8a529c42319fe0aea528c2c70e3d29360b08349004e05740cb8c190781290e52187e694970e542904a4599aa3332521c7e90fda333451fc42b19ee167251dc23700fe28e41a4801f004e0c4451d8a3f147b0d641cc8a3c947f28e403f808f147b02ec16e82ba94770adc0ae818f060528e61c88a3786fa12ea377c2790dde344251acc41075d1a46348845e912711c44494461885e11ec2304a3388e602120b0c16107b528a62398bf0944f01441ac4a258e4e0b1c3f94a2399e211cc510c5b9143b17dc2734a1b8e560b1c3fb4a198bbe30da50bc18f01751ce616582c30e711cd638f82c70fd51abe16188628d431a4421a469d8856117c2de85ab063a348a34dc69b08be16f42ef85ab09be10d4413469b9062208c4178685899a2fd230fc58d0b760e9c262845e8c331fb416387208c2b185416582c30e69185638d82c70fcd180639282c70fe1168630085a08c1709ec25c45ed81ce041a0b0c5ed068601fc0ad823b02c200ac304c1f904c118161b785ea8bdb0d0c04a85ec8c0709ec22884a88bdb056c2f6460185960b0c30c45ff85860b2c39f45ed80fe17b22fdc27b094917b611d81610055175e3938cf10e55175626684d10fc9173e61b8bed0fc9) (ReplayFast.packedGroup 6 0x333c6818c38914b1de4451c42b186e17742d785bb086a093c667476d866a20245268814853b1db4451829d05921f6214ecc19066a0a7445247ef85921f2a14ec2c90fde33340a58a5505760f043ca82cf02160a72452c2c90f9d228e16487c28edb1cac41488370eda1fbe3f7859a8edb204c00f8c19066a33340a58c27057e0aec11881af05ba3444667837d0b7a113c2ef876c913702cc20a83351112228c44d47a585921e9244dc88b11361fd452687ea9147228416182c90f3629343d248a18586227e1648798913722545268897858a1e1244ac2c50ef5222e3f482c50ef1222644487a785860b243d348898f0e0b143fb46959aba08dc34a40b3812a02cc6ae433385960cca434c02504891d5e3e08a530f911c7e07986e686671c7c0af809506651c7e0af80950e3e0b3453b87868e3f057c04a871e8e371ddc166871a8eab0b34391473d859a1c8230fc15907b5105630f84150eaa339c250873d0ebd1d563ab861e8d2310a42678bf489af0a2c26b84fe8c3f187c348841519ce1d5230fc2cb082a1a4430f4713816a0742348c8690d2210546738712910b0b243fa47138e261ca243fc7d510fb0b24417487b85861c82434c691082a21a443d8ce70c0121ee4348691082a21dc67385f690f30b243ce487789be21d62ee88738b5e35aa434c69110d2339c3924871858a1fc2434c69110e221a46b5487199ce1c82437c2c50ef921a62d985e319ce30dc3954771811a05d43b8817690b706bc42d4691882a0b2c348485f872a108a42dc2ad05491a462e4871f08560cfc19a82cd0b2e0f6c0ac869108b216f43f7c5ab1ad51a4603f862f066a11bc25d839901761a4416d8d008f6320dc23d882a8edb30ec4164761841a3272382c2c90e091d7e38082c50e311d5e20a82cb0942165a3aac6fb0e351d063d882c910011c4e16487128e7b0b2416187048e7310bc23d84588e3f0b343be4597858e165a37ec2c90f611bee16487068d5f0b0c349c2c90f2d187e16687768c030b2438745f785921c2a2e4c2cd0f01171616487a08b430b143c04597859a1dd22c5c2c30e3d1626161873c88c30bac278441599ce0256059809507a328e41a48027057e0ae40cc815c812b01fc059834307b60f4420a815b0b42096c12e809503ee00aa20ac33f04ba0ae41a682db0b9a12ea1e8c33f016601fc52c84f105da0b7c2d08adb01750a76145829c875b1d0434e41938b7a16ac6b44163870e10520b0c02700320412084c39f012e297a059c16302c208c419a861f032602cc23083d102121db41d682c314fa21521d6c2c310a104261e884610166187c11b82310eda025c19a8693075a333c0848cf10df5042619a81090d5d0f4623080b30c3e08dc04b801f04620cd42508a1b0b12025c118858b07a2165c0c38cf10b9222022cbc88b0856333c2de85ab0b2d0f461188889113a221466784cd07ca17042dc859f0bee0f4453584e88b1721ec43f873910ed162604b801f1436025c19a8589075a333c2c58cf108be1304345860103821bf22c5c8b90ebe231a2c4c0970b1229f445588a30856117c2de85c10bbe163c2d484d90986338a2c4c8b50b8a229a230c0b30c3e08dc04b801f0b12118419a84a11436227c44d887d030e221a2c4c5890166162c30f46fb858621aa357c2c310e51a4e161885b10ae1ce442f458b846e08c419a858b075a117c21582c310d116260598237046212842c44601873e025c675817501da052c1d48c311999162619a8589075a117c21588c519e223222c4c335115222cc39c88b6896f0a2c14840b38c3e12dc05986010c3e12dc0598237012e007c03f83350b121db434986af0d6e133434586bb038605d43aa84228d770b0c37646938ebe1ada2c4c61f096e2874059c237012e007c2508a1b0166225443c88990b12220a059c097003e286c34987570d761bec266868a803f007c05946fb812e0cd437d81c102ea052c5218ccc8d771aec50d88c08eaf0e7c52f4693812e1a4c45288b11436133445084d90bba1d8c2d784c50b2f10d40f28260896f187c25b88af112e08dc2cb83a68d6f0b0c4384597873e025c19a86b711a6286c52288be896f12841d3c2c310dd064e0b081630c3e08dc04b8231066a1fbc1d386950b2e064c25b87570ec21dbe161884a8ec308c4215845f058616f42e085b90b56167c2fb876110920e546728d808eaf133404b83350d330e7c3b7468b81ee310a25bc4b70586215225bc335075a0b0c22f842b10d5064e34a868b0326118616188528327064c19a83ad08c2333c19a88c30d3212dc45d4699873e2912345c2c310e9165e11b86950326165c34584cd04620cd416188570856336422f469583261d5c51c801f06911a2e34c87570586217a2cbc6950eae162e161885c874f05840b182370326025c3f7861f147e0e9c34587570c010e9e04b8335073e296c5258395067a360418b83a7063e162c027859702ee052c6664a5b873e025c19a8a5b14e613343b74a73812e230452fc76309bd296e1cf8335117e234c522c3e51ac2166c2cc858f0b4a104c1d481a301da33aa51fc2370326187c3498757143b0b0c42c475586e20e5c3aa461f846e08c419a861f0eda28745228a5b0b760eb42e587fd100628fc4034a5b88be10ac4148cf110492916404880f10261ce667885c9947e168c2e443ad873e)) (q (ReplayFast.packedGroup 6 0xf8420382c9183605440a5807b0caa34ac2cc85a50826068e0d183028cab11bc32a880d14e61a8440745ab8592225c521839f0fe216ac532c6fd0d76052c1188a87144916ae3f8889714860e7c3ed84d109b234c42ee824f14ca2a1a2cbc2c5059215ac44b82df0b560e7c16f85970fe116ae1628a42853b15ac44285ab0f0a0a7444b87c1183612840a583e11a56166c2c788b90dae2a2e15982fe8b5715ac545856b110a2a741cf8c1b094213bc0a583e1079e166c2ce85ab0b7211bc1648a8d105d2a7644b82c91021221616f8885053a1e12442c2c505be221254dc48909712a5e2b785168a8f16cc2a34a9599aa34aa39bc73709b12a4e2c987c0951f101c2764a8b9a5a0b1444b885d8b2621722b5ca830d5e306c16f84a100f6054427783e1080e1c14545878b0c761344539856b0f652a2e23782c915162004350c6a10b9616bc2dd8a8d9aaa093c51f4a8b8ca229cc4014a89858a28620c9c193147d29ee53d84de950f16642dd83cf147e13d61f0846f09e92a1606784ad04d6311a541c7b50592201253ec2c9103922c626888b0874f0b0c1d34a7b97e63552539c48f14d710c405d4a5b8592205252cc2c91031293e164881a882b105415247cb8f960b2440f475f804a1d7a265c70f099529360a5817294970da4522c57f066d1eee3dd88088f9f1f3c164882887d70fac40748798592204a3f9c8790ef91a8621584b10496094c3508a3e8f5f0b0c3d747a38f461fca521c2c90fd11e9e3d387f69443288451fc42b08b528f618e809a8f470b243d148c1863a23022c9c31d073e164a51bc403067e0f72460c8c11a5521e6161887890df28dc161886e946f21e43f645c58b8a16d244fca37113d28ee07b81eb086d28de1628a1d85861de244fc89f0fd1286e2e287f094331a4c3f348d382e605d40d6c0470209058e0d681628983166c2ce85df0b72136c260845a91930cd4463c31706a523163d582c5109123062cd858f013522fe2398a3c8d5b0afc35682ba907b11cc26a84e486430c8441e8c3a91771e6c69548b981ee353a45ac2b1187d076e0ed84fb0aae08ca1e6c79b0799229e1598d4691470e7c6a4489787fe339a34ac29d0d291abe35783a7874e1f9a438c2c90f55216e14584d10535211e267882c906300740f1823f0175193603d802307a118be31782c50c992086217847108b51fd616287728f5f1e0c16287f28f4b08840a4479b87c212823b4c07b00fa0af20ebc0a10156075c6a6475f82a60f423aac07b00f205da3a9c17302ee034c0eb473984f613ba392c42f08f6341469a4431838a0c0a1f5c2c90f7d0c8623a84ae85af11cc26a8c3717e217742f185db05aa0b5c2dd850517de33c422c84b1095e0fac21880cf06411c3e16482c30f350f4e0a583d28e0b0b6442d847c8dfb0bac15d46bb85d60ae234ec4cd09a2211a2e2c2c30b8917260dc85c90e491a5644b87f48b9b1d543bf45a7859a1caa20ac1af05710f4615f82bb04f20912059c5a709b902560668d7e803f025400f880101661bf21b8c2c90f6d007e34e8095082a1c3c1e88705082a0f44250801f00fe0dc41be834900521aec2e683990d291aee16d827b05710dc620a83d10942025400f8c1900fe0cd425d837107320d24014869505b60ae40d7844f0d751a5605d824505ba0ae21e8c69514760f42387c69d0942025419a8805100e1ff405988a30eed1c1616487b48d770b243db86bb0f5d1bbe17a82b88d77133466c87388d3b1a741618095059202cc3cb46b79a4e35a234ec0950fce02cc1d3c2c50eed025604a80b3074e12842da85c5012a12841d380b30d330b0c2dac8710f01165e18e85939ad6164c2da45678d32165a1d3c3a7082a02540598cc30942007c1a4831109da123c2b3869985860b2c38245f7859617da2b3c4f114b2347c1cc8c3c874f02542508415012a0e9c2158567003e01fc19a869906920c4435b846f091e11642de84f10bbe0bbc05d8399187a1a7461d85f48d6f13b404a4699998602522cbc5970ebd0e9e2308567066a209c41087dd085e13b42378bed0bba16ec22c433385861b420dcc2c905961c3a04ac33303721bbc20a83950d6e025444a83a710fd180607b83a8874f0e5426683a70d161a6424f86008d330e541d385ff0846070c35d43a78e4a1e0424f8870812b105419981b90dde0e5435b8753072a02544178769093e0e9a04ac335099a025404b86988ea720343a9849f14391ade418876b093e1ada377c1b9082a02cc19a87d7112a1bbc45387a5117d229e526889a8ddf1bbc44a489b85921f1a44ac7bd059220323ebc83105921f5a3d2ca4d05921f52377c82f149a206214ec2c30f4906e644a829d082a0e542118a37003e01fc1a485210032034c6b68099057e0aec0dc86ee912b0a7420a839509760df4290809701291db618881aa8eaf0b2438444cb912a1faa14ec333082a0cd4059889b053a1db445388b511720e7c26582c90ead132e215859d0b3e16e466782c9046211f43c9828b09aa132a45cc2c90f8122d616487cc914f0cd445588a691630a2c52748af85921ee2455c4cd115321d426e48a78f76293416487c48f770b243dd48a5841a0a923b6c29d066a1db4408881d1432294c1f282310b3e11f42fc87e318660b3c15c476d866a1db445288a711461dea453ca5307ca16742cf85b90bf2) (q (ReplayFast.packedGroup 6 0xf24274458f84661d7c3c884150b2e164c43c81c90592163c1814301860208ca2cbc2d7099a35440e482c90ca20a5c46981510606137416782db0bb62fbc27483e10cb2127a16bc2c9100d0a5600e8791046607241f885950e0a0b5c2cb85930529165e3c8870505ae16942cd859705921f822cdc2c90fc90b5e215859b0f521ecc31c87770f160b5c200430183920b64180459b859216844014595846610dc00e441584660e9e0e48d78852b1efc3e18415145100762e28295074e0fc435785950b3608cc00e8a1d072a222426684dd073e17742da858d07c2026c00f88c68b370b142cac6af003a19841f882951112133426e82c90b36177214ac3a707e216742e287250c460a543268233085618bc31d839f058a165445886350d3116562ca82328c7708cc162863f0d3118be39282950c5e19543ba462f8c460a5432682330592165631785948b3b0e9c311864d04662a2431d86988b2b16742ca469987ee155a2d0c597100d0e9e2d08743074e1a6416182c50b261de23a1c3f10b421d0c50d86610592164c3f447438fce213c3cb81eb14f516861f88155052a0aec16785a10e731ebc3d145a18e861ce416185a08e87286c39cca2911111c96119870f85d632fa368c3c30386352a2f9c013020a1d5221bc2df197d0fc61f8887e87fb03dc21b43f187fa1e441f8823315061b441ca8593116e17cc459847d063a11cc37cc23103251b46119879103921d7c24f842707c20f0c469814b11821f044088a3b0df117ce45b88b3108611cc2f983851ad61a862d78a608be7127c1f0883d10e617ca1fecd2f07e234941fe8a93058a2172330c5930f310fd65668b6c87e308cc4428cbe803b08cc0aa83f1003a0f421f8c15519ce0aec15f8c2907e20fd4688465987263342311c2ef0b63054415d4595872a155c1fc80bb011a16522cec2ed0ad7123c27745578cc213b2209c2ed0e720ae214ec397071e02ea14ac2330c9a05541f982bb07a2187c176801d185228dc05d423384660a5452d87c4852b104c3c8829d052a08cc3e787bb07ca13342d88658882708cc43742d7885622c451983c905ad10062b587b686e3070414b423386e208cc44d8413080210ac14a829d06e208cc3f784cd10e222bc1cf82c90e0a1e3c14585d30c45104e3c8840186e208cc38743718466206411987fb06e222ac20043fd87fa12c2200c233053a207a1b8c81d04671674200829506e2104c16183e5078e08cc1648797073e19542da82b1187630fc106879e84670b0c26682c90da21a2c3cb41dd88561164667823104de0ae4167885b03ba08cc2ab854b09f629fc0f686b08c970e7c2dac5dd0bb616645f78743079d104e1f284cd082613722cec59d08020a5414e83710e0a16d22e7c8750b9d16d61f285cf0827176c2f28bef0b5230e420982cf034516762da8401052a0dc426683e50b3a0b143bb85b18bde0b3c15d814b15291676311859b90e61f9a2a3c547086910062008791112a0a541b884cd0802166c3c882c911521ea22cdc7910ff21e44455880c8b1f0b3c5148bf107d611bc23d84b908a2202a2aac2ad05fd10062aa889f07fb1d7c0aa8ce705760f4420083fd05ce005c00e87711a3d15561b884e10aaa12c4450455586e2138444584b182aa339c20086ac86e30a5414e84b106e2155438287d7085615ac1648593102515ae3e1839f0f0e22c43ca45558f2212c21b8c29d06e2201a258c29d111110561678302852b15542588a83053a1a5414a87850faa10ac3ec856b0f820e7c1f2859d0296228c2cd858f11721b5c2d8879305b20abc20a45b1851613542d8459d94aa0aec3c982cf051613546a18c328ad7192c0aa82bf183a0f440d78780852f0acc18242958d2a2a0c14e879110fa1a84215829508fa06bc1648a55029611f411882d910220f94451859d0b72116c23787b10556113c1db83b514150a5635082c908561f8c40884d5073e0f943cd814b114615ac2cd859d0b3e0b3c2d885b90bf20ae414a82970e4a13940d7882b08de24ec4cd83b7089d1e6e1f282bb059e30cc2f9858d14791e460aa82bf035e0f4460e864d0f03055415d82dd184e20c419f83de8d430b2441b459788e61a822b5c3e51146322c619429d8ad60a742cb8c1b029605543c087ad0f561e44268879b0f411eb638285968f5712841f087a109a20b243ee47a1952a1eea3c0c29d0cb31eb416487fc8b2f0a743f9829d058a165a2d5c2c30fb9165e16487ec8ad70a742aac7cd0592209a14ec897053a15542b5859718360b7c25084ef00f6052c0a883e1080e1c142d587c70ef61ee43c7842b073e134432c45ab8b56296232cc28b185916ae23786a1149e29cc16486588b2f0a74265456b8aaa0a7444187ab085615ac3fd870503d6355c420456b853a23122aac29d096329f43e4429d912e15ac14e85970b561e0460d84a10e0a13bc03d814b02a20f8420387a1096234ac536859a896311bc17b87bd0c7e1e3453984d10f7e13742ee85e31a6216ec28281e9147e12bc25880cf0aa91e863bc87731a56134466a47818f020b0c3d087990caa0e7c53247818ef21e041cf87f114ca1dca3f8cbed0bba0aec15c814b04622a1a2d5c2df05d616ac16186558f421e643c4842b073e22c22d5c7810ee6169643a8bec8b2f15ac14e85970b4a0b142d545a58b2e15ac44b84a109de) (ReplayFast.packedGroup 6 0x208c460cd65144922de0768cf89167347426d48af873e353c1e780ed1499227e08e87128a5f0ddc29747ff80a2209c0fd47f1863e012c1aa478f8f1e233423d88d08f1f11cc23a88ca83df01c402a80bf178500e60ec8255018600e40f7443f885e11ec21f46a188e61a846b445e788d61194253c27b094d084613e82108937079434843ed85b233d20f1c1cb0609017e1ff84a080230a040d0817500f600440bc80e70036126c0f1830500be334c21380dd027e003202fc4eb0342017c0ba41e380360a040d084eb02ea05e403d838303c60a743f8871306b1078e0c282b71965017e0aa8c82802305d40a9817903c6004408281e30a6e017c03082b10551078e14081a102ea05541f6817902a601ec0f18ca719a61fc42cd8358841f048c50f41e3850206840ba815507da14dc0bc82b702a601ec2f3846b053a0d640278593041e078c3c782b11a2d1e3e61f81048bcf0a040d084eb02ea05541f6849b070605e40a9807b0f1e334c3f8800d01b9126e2f38cb487f30fe424d84ec8d4b0da43524713809e058418f46f1814e1c4a363c6c70de203cc07c86e08de31bc407887fe809b01340248176913701541338c50912b328425482b88ab304f42ac4885847a097a263c5af0aca131c21a4883890613ba43fc4810c8921f62438cb090f30c941de4875872a12fa439c4c30751216e42d80f301ee1c9a42dc74d01e2200a41bc85b158e2ae41248ac084db09b441b447188e212ba438c317066a194242ec23d08d5210e1a3846a8a67035404c409f86c2063404f452f850234ca14cc0cd1085080e14c852f0a66080a42dc85b172a09445b4485b84aa09345b246a586161a92423c0b1094e0df4235410d821a314c64b484184ca2102421c26b18dd1e6e22084528ae7036c25a8377195914c600d879a89fb0c3c0d84323861a0c8a13fc2f9036500262b98009064507fe14c81fe840b04bc2984111803201b2005c35d06160ce2003c27f0702128a002c18900ae0a640028c6f09fa152c0058204800b001400381108e0f0604134809e8aeb1c1c21e8575189e299a420c249050d20de03a8a908b8709242e14707887a0c241b683228def1b3437b46c18d8220dc38380f70e0120de07880f30eed1b0636986c101f21b3a3a4ca1513ee10f44ce4107808e041a395c04f020d1c8e0258c668e3f0afc0cc82b88d8f1b1c3a480f70e451b36366871f0e5520c620580ab0175209e014831e90330b7c3b4411b80f201f412f40ab815a02ac03f807b023511b603f807d08d9204603c807b038205d2406caa115910286050801300d9202e03e807b05d60b022b8c30d029f0d9419140e381c6053a29fc41717f9053e29f8571029d1fe61bc8cc506a908a6114822b05620104130469f86b20d5418b83350d3d1fce015815b05751fc61e184268faf23d43eb8a088fdf0df465147e9991e14a23e6c32f06621f323f1c32f12f91f861a084648fb30834229444f889e114a3e6c7cd13ed1f5e19789f68197032c06489b88fab055452a45f1937e261c48b85f113391f3e14786908f9b27ac3e4c05118cd09ce139826713811f1e0ec87c584ce08023e0c08f04c11efe47a87bd844223923a7c1890af51c162038cc28c0f1d3c303870501751eee0228c668f670dd425f474f832a06441dd47298e9e03dc39447b1858620aa247c48f09711ebe0ca84a08f5b022c13042e185c20bfa3d5c2df05fd1ea60648c968f47035c0e9451b868e146a0cdc40909e1065e0cd81968f430be41348c0a8a8711cc22d41ef8a92152c2a1855f03dd1e7e24084648f3701f413d8634840709c410147998162128c1c184f08f270ab410682288f230b94278478f850212922b0c5410ac11e0653a812315f51dd6138809e833f10ec0ec82008087067c5fb400d80860412004c009001a17a23b8c36f06c610423afc34707bd13961f983da88f311e41f484e48e8701440fd474194721214232473788e616e232cc2bd0606063c31a45b9885616cc2dc86590869116653184588e4b01442c94705993e0dcc1dc4241848208dc1194699831e01ec06d8c6084ef01f413b80ba8bf7118c2fd464b87ca192a330c121023e292232cca3f03ca1956118825a8ca3025c1ab41e1834207822a7c0c30a9d0c6605f83188c9b01cc5f4463f825203a231dc49d09dd18e623784ae8c6b036c64242e585ca0b8c05d462f839e0c0a2f9c3f3084516d61f28c32823304641de85810775168609f813d045916760bc817501ce345a2cdc04f0209148629084ba8b2f121c233459597222afc5b1459380fe164a0cbc1a10575046e65583dc81d3065c074811a8b270c44015458f8b1e2b84515812315b1163e2c78a2f024a2bba2c7c11f0242291a254c281095116061bf8328897b33142c084bc8a43029c05484a8800301640004425812e0d520dfc1c3084906d60df81b489d3022c0ba441589b630dc423440185b632da1f8c08b04b90f262398c20867b0d54290833d181d0e960b6835485a30b445f843a3804217ca180c23106010e4e0aa83de86030cd422f40a5814e029417a429587260e6c68f41dd8856116200ec01d0e0a07741f885950e821a7439b41dd885608cc00e81c907e21e4414a84150602163c20084cd1152133421587a90c7218f43bb878b11620e8c1d284dd0bba176c18185af0b762fbc2b482cf03ba))))) (q (q (q (ReplayFast.packedGroup 6 0x136c2ee868910c2215c084884a884f0f0c213426f8756079426884db0bba16bc2b2858d0b7635543f6876f116e09ba0dfc5db17de178c2828473107a06fc25743a9873e135a08dc11b0f5a02ea137c4b70752353c0f284c510ae0e4c19a865508bd076e66d81dd199e09bc0ed44278386109a345c8510e6e21520fbc02903ee29aa30cc2c505861b3a2c5c2c705861b0a22ec2c70b15058e16187fa82af058c3ef816302ae0ebe3c4872d0fb50c063c58d4f0f19055e0b1815705a31fd418087da82af058c16885ab09be177421582c302ad0b460b187db0dd2137c2ee85bb0b1a20e407b83af104211741d4831703ca2a12147c31719f9058e14781630a5d0a3e0b1828f0e7e0b2c400428f82c61bb42688801109e1a2c258885881f303e442d86f282c7058c1478a830e150a3e51a816395060a3c30c8a83051e1db416888d317da17942d485e30a0a2a1c1d182c30dbe058c41b8814950f0ad422989d08edb0ad43b686eb878a2732147c8d11506134426c85dd0b7616342b286eb0fda298c14580f705220a3c0f28601062e2a16262825e95071694468c8d1146a159a468c8d10c290b4616182d094fb13642ee86898b761a22526c40914991bc63788a2e91a32fb42ee85bb0b5e23443b747f585861fd2344cd3108561a2435b47dd95d22a640928b5e8f130b0c163871682af16ec2d787890fb90086010815694b70e541ac403984ce00e232cc7690cb10c6601783189137032444d4a338066331a383c017104d09c60668706800b09c400247f38ed21fca303c0db0c0d234621587899ad21bbe6aa8689862e079412f430185921e2212fc25f06021942168c8290fba209416887ec8c131c7c3774407986e1cdc2f142ef80e22342176c2ef05da28ca172c4ef080e0b922fac2df0f310f4e18b83d282fb353c344817d11450b4623982d08b1317d41658588894b0ddc25240918122182243dca5b10f529d60ac83de82af0ae415d823702ae02ea1eec01f07b928d600e886e907f06dc18146fb85961bea3f2c2cd0ee51c0e16487028f2b010411544e78fca0b243ca44dd899a139a0dfc3e1070a06fa147c28f1469081e1038a7509b920ee41f82c30fc916ae2d5883a8ad7304c2bd41b5836a05e214fc22f053e08aa178c2f10ad529e61ff83d894eb0b2410344dd859a1c9a22ec4dd0bba16342b2845d052129ce13085668e770e641c880ba8e171cec16382c50e15155616c8554877f0f141df4a6b8476096a532c2e705d202ea3cec2eb183d1cee39d82cd0f3907461fb81d094c7296c39d4619858618623b7c76f0ff929861c18a46914b0b6415688a490f721ec39d4a5b858e0b2c3f647598eb20b2c40a476d872a0eac212876d1b01296615983c494ab08f46ae41cd85660732249c4810971109e1ca84268507124c24a80ba8413082414147998f3213ba527c5ad0b4628fa20fc3171a51074620f84ec816f02a405b81d08c8f12843238a4d880e02ea3c0c781167d29261f984a08a1708cc2b3401b8036142a03dc01b00f5107e00d841e83ef006c0fb438180360e02269c01b09a5231e00d88c68d8b006c362487d803621f2392c01b0e49291e00d8a6a8fe7006c3f94831803620c23c8c01b0f210b9600d82e48c6b006c31a4659803619620dac01b0369164e00d85928803006c200429d80360a7214ac01b0529290e00d8a729477006c67f4a3780363442519c01b1a3d28be00d8cca838f006c0e34a2b80363322514c01b193d287e00d8cb48177006c05d402b803600aa50ecd55142f07941d5469982aa1bf2153c2eb054d155e00d84f105e6155a0bbc01b012e33ac6c086510d3205da1e9c0970ca205dc19a83d284bf025c12f48738906312a41bc3f7003613b41fc84f108de0a0453886c48ebf210c15b875e8efb0e0c655473d80360fcc6a9841f049d1c4624886448c8f0bb424c84ee8bef022c3a844e987b603a46b3446d892213b2086c0c902190eae04b826084b3071427442158bee1cf43be42078e220b2c3c141e38566078a0cdc217089d044e179819a81d70bac441405d82260174034820700f201ac105832701d5044e103820b00d601a410c8447043a085402e832704b203ae05d805d0056044c0ab80eb032e04f41dd425980fa01fc12c407b80f6285a12cc46d04b220dc1d58646883f13c421084d3083d20862c6887286fb21741be8644900b114c1174751847a0972394c12103dd142e03e850a8def032402a826b06da314237ac2df05711b2661d8cd7104116562298bca849f0fcc27640f990b61b2407c86e284971654125824f16cd1b3601880c7024a019a043c355010e0d4a365c3f309e10a9e08b82b1054d15862a78c6518e10a162288a9a83f3124423240f18d9a1bdc3a880f1100d07de0fb81f9005506ce06682850ac206ca079c6cb0e5203cc07888048d971bd436580f90dc9286e572866115e107fe13381d9007207fa469c86705862092297c2c31001134e06d852e887f134c21f41ff84e207fa30fc36518b1001e22380068bf704f42f0420583220812170c2ad05c109de1be85fa80c3018413b450786c62a12041c057010512c644b84b0880b101430f438188ca11ac1c08506837706ec17e452580ae062429248d1818629e2463c1991a2123161eb8c0e905f09ec2318cde8d371a6c26f4823891211fa400c801105e) (ReplayFast.packedGroup 6 0x7600e83a700150076005801d012e07240e6859d04c10076005801d001607240ed84df0bba16342cc82c903d20f8464482cf0ebe17bc3db88af0f8507a66a8849f0e8e0e3c2008c8883b7002c0e485d509b217742f1858d0b3214140ed83e119120b3c2f7875f100e22bc40941db8016076c0e4849f0e8e33b41c2838f0e2a12bc2378c8908ce1194463834d02e9076e00581c910be0e546a884bb1912287c046801083730fc420041a38aae19120becc370bb62fbc26684790bae11d419084c9031a22cc1c582d5189105ce0f284c682cb03a415d40e1824e05940b9400b8016042407085670e22059c24d858882cf08f4442808f00f20ae438f82ed0aae0d0423440e1801604243a2856701c22fc407dc2cf19c103863968566816708f42cb8608807b1ddc51e87788017002c01e80b301c20b7c215854703ca2a2c130830304de1a22070c0b30016038432f842b0d860b2c16484a111620ffc1cf870881c3197c00580e10b4a1f92070c00b0b4a1c5a059c00b01c2169c0598a5d048e10ac070816709a20b2c314862b17ea136c35b88b103da07a42ee85e306360e7c1d085bb09f6076c52585b88167038400585cf100d00f621b80b3007a038452e40b3886e00f400580e105961694399403d80160384385803d100e0b7c26d85e30cbe35642dc403d80161c2c454400b801603ec01e80e102fa295c165875b0e5e134416f84a107c2068c059417d81c20b2c21b876a82cf0b2c39940fb8016200401ec5d10e35002e070800b0b4e172416482cb0cbe137c34d85dd062e16342cc817d0d8a0e7c6a783cd0f9e0cd40fc870c80170384400800b0e021e1c3bb84df0d36177418b858d0b3205f43bc8d4f02ce22ea005c0e101f620042d384df0bba178c2c685990a0a0b34103865f0c2e1c5c3098cfd09a20c5c0be871d073e353c1e6833503f2173421486910ba6079c129828d096600f42bf800a82fb0b7c3b484050942308c6b1840301aa104c05d40fb81c203ec0dc80e10d1618ea07dc8010d16230440340e181f61bbc61b85e30e6e03842ee85af1aaa0794216817d0596200a0bec8ab01f503862668c370bb603ec21586ef0bc61cdc2ee85af1aaa079421687310e4e0a2c27f81e90c4a1adc01f85bb19b6091c2f285a90b3216340be875d0e9a0c6c07083e9074213ec52281da885b142412d82610b7208dc047846f09760e44200807b860601ec15d417d899a03ec3778c370bc61cdc0be88a90e9905f61ca86d481f71b2c40082cb0e7d0386266839f1146353c529817d013613fc07080fb061614ec21684fa8e7f1b2c61b85dd1aca1d2a396c46f0c891c861a3885c8d8b1d5c36246cb8ba21b2c38dc23d19c20df456d84008e2b203c51e8802892b08f432284950c111c2e21b85d48e0711bc23246e984b61ba4130449388a2124a31dc2c90c751bee22887928c770b2c38a44e987e613a20fbc02303ed04660138118836b1d540da448d891a290a2d3c63b0592169a31dc63b0e291bce20e89cc8ddf1b2c10a41bb856606ea376c32d13cd1ba616f823706061ebc517848d09e612ea36ac4bb08de16e2369c23d0c8a1c7c14182c68d9730dc2ee8d650cbd0ea621483a88d8b1de4166871c8d870b2c381468b85be220a344c2df060630543d78a2e8cc3200c6a7880e8cbf1bec38d463b85961e1a1fdc3fb017517163f48cbc836709a417c81b28b5709545644595826a0f02279c37706ea13ca2c7c341017515965278d548aaf126424b80ba85c70b8c31d44d78e7612ea262c3c50b1d0f0e43e846683a30f0c0e844b794e21b12213c6d51a9e1b4a1f4c77107d2021205ac0b5048a1c7a1d7c20f15e609543c041f5884e0ebc51641f1896e223c446400383e2000c0fa41fd878a07f225bc89d11262262168c2d1045d12c624b8a8e85230a441e9445f878a165221ac22f088a089a148c291063d109e56e8a1a841f2a7c1078ab287a72f645f3833115310ebe3308a308403299c100826717650b462218226858f211c233404f809e0c7a144c0c9051232640334291861e07f2137c0a7016a074a018c031005e23e201cc1d900721f1212fc3f70aad077617586ca838716bc2dd8d69119207720abc20d08a21e54130410982121f7c0ab8109038616ac1d782d114fa13341e1826f1075070e08484df0bba16ec2d785ab0a1610ac6b48d55062e079412f83ae8213070c08485c4838704242ff81c3021214ba0e1c10909a2055c16381c319d6200407684db051617742b28a1705210b1e084884f10c6134426c85dd012e1d8c26288650b5e0eac0f28434821304242b38109146906fe6a7809b01da0f4a084c8d102120b1c0df426f8ba20742084c26f037e055c25884d109b60b0c53e85db17de2094084865f117e0f0c0e8882884df055c1378567084e08ca137c157037e09bc30a826f058f134416382c311521c82137c4d1058629f421384b102131ff440a8109101106fe22f8567096e055c1e181c31a9609bc22f84d109b6135c0df87a689af007443344b78a16117e22f826f02ae12dc1e181c31a96134426d85e309ae22a443381bf10d5135e345884a896f134426d85dd0b7616bc25b84b109ae10ac37786b689af21840848856896f136c2ee85af143a212a137c26f0ace09bc0ab84270a1509be0ab826f08bf134453188a90c2909be268842704de)) (q (ReplayFast.packedGroup 6 0x142411d826104b6023c11b801b09ad08ee01283930a121c8453a828b047608dc12b82fc8477142412e82b9011e287c25d839114ca100408483ac804b0a2c1eb833f004a065c15d82bf146e023c1cc823a804b0a2c1a1833f07ae01fc01280150fe6065c15f8a37046e023c13081ab051d0a2e14583d884770974130835904761c92145c721003d073e239828a837b073c0de82e307f202ea0e1c2d704b90036020800c837708dc16d82bc82af155407741019006209418e88030d362092073c1570dc5011e02380e702de04020abc1570bfa06ec24486e108de1b9426781c283770bc425d81bb09dd070e372815709b617742fe82f1036a2004089873b03861b7a0abc6e501de1b7a04ec6190db5000e36d8619186e17742d78801013a000c6aa86de813b10ac36f400383ca091c0848c370bc616dc2ee85bb0526200436d8381059e0b4c15c82310a861b8c0ab86e108f610fc51f8b27013a000a1c0cc370bb62fbc26688010d6a2fc4371847b02ae1b821b8cd0509b906fe1cf81be868b00a400c81fa82c7221c1a28881003a058a1a2c55502c7058c4244341838e0fcc127828109e10b9617284ec867b0e0c27584a886432a5c19b431b8a8a09c42ad431984aa1712180c0e50b350a2e21580970d3e0e1414542fd8e760d52163cad30c3d07e60b6875283270554679418782421712051c1f910560bf40c3846f0602224441583710dfe230c18e83fd03ca028c12d86f91195061e0c3819305ba0b6c35984d683270c040c382ff0606064c25c822104c20c643b3816d0575064e0c98301030e0b1c465823d090e1962163c193030e0c0c41586b308aa0bf41bb81b7091a22520c9c18706020bfc25f84bb044211bc46180a304b6232c1188193063a22420c3c82b05fa0c040c382371ab9061e16385b1058e0c040c38ce11195061e190831b067a233c16388cd117a061c67788ac867b0b1c6444321858e0c043598a470152068c3cc431b858e23341808555108a1acc19a885d0726232c4568425070a0a7445e831b119e13cc523431b89aa0f941e442c7858e230a18cc2cb10550b1e16f82db06020c6411e82c686330b7c4678555108a1354167882b0602232c3c78a210462357417e43018fa20b2441542fd85961d9a179c3e106ce2f8a174c59101de03ca173c13d0b35004650f80790021043606f810c85af0adc0ba42d5834228da018c03100cd077e1338b26801b05e40ba80e7001905de00e8108809b01340ef80510092296a026c24100fa05dc39d8151009a077a0bbc17703bf077c0fd40b5816a05741e842a586de0db45e040f981f203c423a86c685370ddc2f3428f8e760d62146c59306a90a2e350887108b10a0e04780dc84df1d44670823d01160ba41e1425399c207cc17385f70da5081e024853283f31ec443641f78e76148439d80bb1472021a0f9c2eb19c107b60fb802a83d3083415441c58736023419e41c18c96222a0ddc2f30e7506d62418d41110613b40d0873a82fb0bac15240a5814a28ea0bbc093144d03be00580ef012e00743a8810882e707ec0ef846a81df00740774165868a00aa077c4df0bba3594357403d862e1a6a00ec00b003a00f403dc50905be188c20984a114c213ba01ec00b007a07041d181c5036e0074323807a807b35e400ec00b003a00f40778165012e09846ae81e509be17742d78d551002131c076869d0482107c0bb416583820e8c0e281b7012e09846ae823901760d0432884250c6a05340d540ef801600f404b817501de0adc6ae40ef801600f404b826105fa0acc2ce403d807a01ee00e8233001500f600e807b001600f40e083a3038a06dc0f3828302ca0bec3f780ee82cb07041d181b7038a079c141816508bd03be23582430a622fac1a9874301dd05960db8d6f057614c413b83a481df089c031804106ad01ae1a38392807b03bc01e82dd037500f607782b3001600740f4807b09be17742c6816502fa029c054808d184e01ac0da82fd01da0adc23382c705a205cc01e417d80f603bc0b2801d09be176c0058811056607a417b81e708de0a0c0be82fd059e2fc427387c30fa60ea43db4165803a137c2f185050bba16340058811056607a41648165014e02a40468c2700d606d417e80dd01da0adc1c286610c72119a0b2c4df0bba079c237828305fa0b3c20087ef17e20ddc16b828f06a503be00580ef05ba16c2077c00b003a07a417b815f09be17742ed858d0ad203bc0468c2702f216740a980e901da166c00683c502ca109c180803d15e6083c3c084d10516302c60882690535059616483f5075e0c7436e40ef803a137c2ee858d00160e8c0f481e7050603bc0b287c30f0e1edc45c86d882cb002c1d1801d03ce0a0c237807b03d203d45f882cf02ca07b41c083be83db0fbc15c41e788ce1194120858e81df007403d82c90baa002c0f481ed01dd03d62058c830fc103be16484df0bc614142ee85990b1a16bc3e58813105a1b9c16b88350cce199421986b11a9e22bc07a831b04a6079c07783e707c612cc459838b08ee316a0f6c3a306060b3c2008bf106821c0a0f4c3471b16146c0aa8a750ef905f63c3877f0ef61e0c318862d02fa1dca03dc01d00162f14255845502be0dc43a083c5139a28344dd8221043608944c1899911e20c64064891303e602344d48401048201ea0edc6ed13e5) (q (ReplayFast.packedGroup 6 0x184313805f0d7e01cc03b823302aa1f540dd82590cde135403886bd07ba255c0cb837b106101c60aa86bf00e601dc0388075095611cc51182cf012e0e4c15e8277154503a633180610c4e05541648cf30c9101fe33182c90c9101861658662809b19d4341802b0ced00f601e8555009900f6162803d0592039c16682470e321fdc3f38c370a1601ac0e0404d807a0074123888914ee1aba01ec2c900c2063c02682470a16091c26f85e50b52178c28280ef01d60bac35d86fd0202090c0a98093070a01fc01e86ae812712bc27a841080ff0d4c1ac809300fd018602682470acd0136170801c804b17441198025009a018441f843103cd01360128233092611542e8815f03320ab408e84b5090e12140da82fb0802036406a83c501d2013469040e985ee0474074820f0f02154c59a8af7024629a2012c2330ba20664156811d004a12fc25d80e9044a121c24281b505f610040ad80dd008e0afa0dac83f148d00960cc807d036a08cc12084bb090a009417d81b7148d0096119848504820c0c01282b7145506d60cc82ad023a0ba408183c5125d03a607482be833304740cc86ea80c30b7416d8060833304742aa8c77032b040c174892482cb0eb4005887a80ff01fc0b240a981521e4417284991499063e16480e682ef06543d140b7863e012c130405980b21dd204cc25b013102b66aa8800815302a4056849705c90226044816d016d02ee382811305e202ea044c18f01110406080883282cf16541e2415b823a13120acc1d9040104e60198c68820f0abc1f640e7903a039c0ab881481f716342cc81be81cf2074083881501f6205c3f580e708ba1c444008a1714f5041e09c881f0fd6041c40d80fb102e039c22e8815039e12544004139903e1fac083881b01ce04e4400845d039e205209cc1070fd6039c32d825308b9041e07380fb102e21fc400881d02c621dc40a40fb8876041c40e84150bba16ec40f8139100203ec5f8846f0c8a039a09cc42f08f6116c6818bf081f703ec0734107903a133c26d85dd0b5e041c40d80e70cb61cd404b881504c203bc0f282f11aaa06d440041078fd620540838801027235ac0b14139820e200407385ad0b5e168c2e58d5f08e20cd41c2842514a1041e073816703ca1ac42d985e318762072073c81d102a055c265402b87e6039c2368a490056041c52483ac820f041c0738d5307f20d046bd4107820e225c08141078e7a04e42f980e7049e12741f984f11aa613940cc829c81cf354c0e881dd09d102ae47a809d93ee0cb44f5408f8dae1e1407b87b4811305b4378400385961b7c372808902ee023c083800301ce1b9a047c08902ee027437088010856023c37188230dce1a140f286fa811f02240bb808f0d9e02ac17086e6815702242038800811f091c055408981121b9c07781f3011d022604480aa81cf027437088a50dca039c23786db1002142c2c586bb0462285c2b241078dca05dc001870f0dcd039e0bb82eb09dd000e00186e4813b200421586e5020e30ec2ee85db0b762fbc04e86e708f60dc204ec8010856133c5fa81e5013a039c32a86c8820f1b94400842b02ee30ec2ee85bb02b21b9c23f846f020d05663728c3b0bba16ec400842b02ee11ec083c45b046211f2055c6e5011f18640ab86da81131b94043c0fb0e5a2fc2016c02d14820334537402d8192031c59d402b88c20422012c2dd0605007e012802b003e05540358c1c803f00ac012801f068e00b200fc02b004a0d1400f8087118a3072043c025005600b61a2802d03560d4a00fc01f07b100b60d5820706ad00ae01588430059014e0948300805b014c016848f080a12fc030c5d10e7500b6012802b00c200b402988750156159c53a84bf05720b6c39d4053804a00ac030802d08a2014c53a85d10dea0ae416d81f680a700ac01680870212014a043ca7908a200940308087072a0e441cc84b501562994160815904121cea043c521010d01860aa82be80a7009434a402d8056007c1eb82be805700ac1a3805307b601f401283d10576065c11f873b17a200ac1a3802500a60f6c19f802d07a208fc03e81970e76180c25d405387ae007a016c4bf004a00ac1a383db005a08fc03e81970e7500b63058244805701f41e38a7507b200ac1aa835707220e6439d80610036098c25c84ab08a22fec0168975138226dc4c589b503b20b1c029402d805a2654480899312e2187c54b854e805b00b40448561121902260ec80890a9215740298c71123102262be85190c3e153c487402d931225fc4be836d193500ae1ef82b702b60f641c98a75004a149c083802b072a0e441cc853306a2018400d8019005a02240ea8a8b03a5022625c8523011225bc4b1895b12ca15d44ae40898956148c044808f1366238c19689b4811f023c4eb88eb13f227bc4c98181024a01dc1b4889a811f08dc047832d11b908de47489ed13c627544c8812506da01dc0c0889a811f023c19688f6811f016c2ba836d132a263c03b831a811324d4494891f125615d4490402b87260f7c0ad8107004a149c15b807d09560f1c0438353014e034c04484bb097e13f40478455048600ac183823704760974366892d065e24aa12ec8ef11c6239c47688eb00ee0d7402d831a8477143428a856f0a020cec4db854513b108de46d8967065e2592047c82704890096145802514ea) (ReplayFast.packedGroup 6 0x48c4998053129501ae49f88e50246258202fc36903dd00ae3eb88f514122fe419889ea8047272c009c32f138d003e0bf800e801701042f08178800f002c00980230056137c2ee85af000e35ac2ff402b8016001c30a4023801602a2009c007001605940f985668017002c0778013000e21ba009c07b0ea201e40458cf302a2068a005c00b01d6004a005c01303e6001c357801305d607cc34c800b09be17942d485e30a0a00ac035802307d500ae00981f30dfa052c311880b0016001c26f85dd00560e7c1f084cb0eca023452f402b8b320f3c1cf86ae80270a9c00580070a16002c00381d7048e057c00982f1050a024401580bb0e0a044c045811b078a087c110811905222a6456a810501b61f740ce402b8026002c17887050226046c1e28bcb042e05f2009c4df0bba001c2d7801303860b0c3fe8a170159004e003800b09be177434c82eb0bca16a42f185050026039c0808023870e024a009c2c301f6359442b400b8e1e002c009802b0046001c03d871108a6074415a89d0805735141d140138056001c00988a10056222a009c70f000e002c36882b500be02dc03e80790026092c31940b780161c3c05b84df00f6178c2828c4b08de32fc14084b107ee12da02fc4df0bba163402f839f0c020b2400586d1000e0cca05bc023000e1ce2046c08d0aad008e011887300f5008e405825f0015004e011801303f5002e387800b0153001c43d407b800e042202fc0070d5d007606f8156800f0074003805f0466001c16f8769086202a202fc07b000d00761d38007800e007402f82df19c2104c2fa406f835602da02fc05f097e12e424782df0cb235e40378530803b0b8400e8214800f001c1fc82e305be12843b4862f07f5001e16f82e300be13c40038a8b0ed20c0c0bb8a2903f9001e545805f0ed213bc2488c1f000e13c41db82e3060605dc51483b110f20f4c0d5822a80bf07540de81cf03ba0b7c037830309de074c24887c100bd077611087aa837b20640e781bd1af1075615987aa839f114c3d582ad0442007437482148393076403f41c39096214c26f85dd0b5e286430a809703860c5c21c8d6903ca221442741c38386214442984df0bc614142ee85af143236041d5838503ca12bc6aa846f0c8a213a0e1c84b03861f9c0f5879703ca0eac30a41c390a6070c348884c8387070c3ce884b01de214a0e1c7e70386213c43f869283871abc22a8855109610ac42981c302120794228820d0451070e342885280bf128460d82df00be08cc209840902ba21a415c405982da106a008c01100b10706008831a801f00440074139802204e20dfc0110ded025600880948377004429241b98022226a0dbc01104e106d60088298813f004404f4199802231a20c9c0110a0d063e0088d7e82af00441c44001802200020aac0110a05054e0088d70822300446b94107802215b2074c01109f102ce008851e810f0044637407f802217a203bc011188d01d600885d880e30044624406f8f5e35e2035c18f0f710186030825104aa2682030c973049a25d2026c36706d60d6c123804d00c20ed4035806f069a01c2039c303056901c648689a5049a26d2037c13504f6118c12280290692007c13b802b078901ae1238ba300d620bc1a685ab16d501ae1a6880c80c30ed44f7404d86ce27f41b58367009a0c4c0d88a0c806f049401b404d848e2f745d7834d15a209541268b6f105e2e7a01bc169006e060c0ce82c518c500f666280d9022100460088a2500c200f42cc804d00e601dc666806b00de0b2c11e8d5d0c3901ae390804c807b01c401e82c50c6201dc0398599199a190402682cb00d61842038c63d0592194a030c03d0586194a026c04d002201c40308cda80e314bc01e406194da16f2026c061007b004403884db0022133c11a84cd09a2130c026803d00e601dc03a807f0cd619c425082df07c213bc1ea846f09221304336407f8022133c11a88a500790136008803d009a0074038805f002230dc3554071807a01fc043801f0bba1664008807300ee155400e80710d1d021e00881570d5101be039807700dd01fe01e804d0bba01fc0438011003a1a9c52a862105961972043c011003a16ec03b807519e219ec2378d7d0d5501fe008801d0c860b24008801d0cb901be3298ccd0cad01362aa803d8c9e13dc01e867f002201dc03a80e90bba16ec026868319e2021c33e404d81d217742dd804d03e6041c33e404d8c9e13dc33c80110cd21344084807300ee002c26d85dd0b32064c33a8ccd0ce500f6008803d0c9e013408482c90c6e01bc439868280df0044270804d01660422026c64f00fe186c037804d059209bc31b404d807a19e4206801100e601dc33e8cdb0b7a17042ef859f0ce630dc666804c807b00440a9867901de00f431b807f0c3601bc13741538cfa03a42ee85bb020f336c33c40e989be004203fc2cb0c9d0046331801105861a02038cccd0d0d0186161865c802300440308626802301bc074807f00221ae41be823d0371004603f80e9059e01c40e4807700ea0b7c16e82d905b61afc33784d514461af40e182950116108c00884ba81d33224038c0e90c1a01c416f81530cc501c6331807700e601c435186970d1a33342cf85f90d7e03a430681070cde16d416781538596229c31340e980e21a5c331868d01ee33a2038c0e90d72)))) (q (q (ReplayFast.packedGroup 6 0x26d449e895101c626da03ec07307c2002400184ed00fa0a7c229879b05a2024e15882a1009901f603983e109da0ddc03880510012000c03c84530f360b440b3839705d901e61bb89bf130e08ac03e809d06a201e418c891680fb111c29c8029065101ce0048071000601f40498073000e02941ba8417078a0e740f187c10d29029e10d844e814b28444c284ed137a114c3cd8443087627d44cd832d007227a41a889148127002400180a701720a0413c827d073a08ac20b8453130a26f44cd8a13135610ec01c85c3122a115c1a689fe80fb01440018293053e1f6411382b105420f1420b89bd12d6266c2e3894880e70144039807d142226144de896b08a6086c21d899b0f8e317428687a90d9a048c4988127129101f60d0841714b20bd2039c305139e068417a407180a2002400188f511b601c420b88f300a6060c47a84530876000c46e88e311be00e404a88d506ce043a038c8db08a610ec46e88e3078a047403888d902fe014c11388df027e1f1c46b856b0a9901c609a811707660c1411382d109da09f4060400980e20024028c41d015204bc1e2400980e2002400188dd11ce238c028843b11b6060403388df0072025446a835b01aa0d341ce88ed082e0d9c479406791ea014e10d88e480130024029807100a2000c117822b041a32ec4df89df006625b4039818105f2047409f8c6302d624ca004c05300e2014421d8003001201f40548067081a105c0498149086a0132049c30304360aac15a811d014a024c06487a90a1a144c62e85410f8e266c4ae898f031a09fa049c9b112be262c101893c80cf02a41e2815b0292086c0528067073a2ff40494067806602f406a80670a1a143c2968c5d0a3202ac4d8874f127902ae3e3854f120102a606d8bff083a0e74049c373078101f603e841d180101f6076807d088a10d415580a500e501f6026811d027e0b4404980a9136a01f44f040a9815226c44af89c1127a0db413a8074815301543d4850d00fa27544b189ed06da06da03ecca506a21cac0af87a90a1e14640198ca91212331c47e404d878a105c1e0400980a601c4028843b01560f1420e83b500121c4c0728103035a057c0ba863f0fb200b4196807d136500b64da89d712ca1e84486400980e202ac1da83c5083a105c206805300120cb44da89d7138e00b44b2892b13ea09a410d8181024a06cc227804d0271002603880ab076a0f1420e841700a210ec00180a9043602b44f089d51366258c4f4899104d203240c0836b001102b6181835102f229ca054c003044e27143ec80a88157014c019807100a2000c08e8761026a04bc094843505a202a44e3832d13aa26cc4f68963030206fa054c2ff06a205e40b2405380e201440018975130e25e413480a912fa0cb44bd834b06a225fc47f8365015624e4029891f015a047409781ef0302256a056c3c5076610744c2803712b502ae4ba826903121ca40f7889f123d02a64ba80c9088a25c41da8939034e048c08e8cb912b501c603880510876000c4c18a0d11e2028e4dd89f3065a279c1a88913139a00e410d899880e3000c03889828137248401c88f880fb264401c890a80e301445068441088a10ec47889bb13ba283c4cc80c904d2299c01c854b189e244c1a689fd06d2041c0dd8a0b076e251a028c07100fa114c4ef8a11141a26fc47a8003130e09a420e896d00a20de41da8a0112960d9c03a405191ea000c4c389f700a2027203ec07109e201f415c84a700e2000c1ce8453017a035447a89bf130e277c5088917142a01540198269031a09543024091819202fc482407d80e2000c1ad837308a601f447a89bf130e277c508802f0186095402a8269031a17aa038c45311ea01c404e83b11419022e04588e9007e2372038cbfb08a6000c4c389df13ee2ffc028c8f5006626fc134896d030201441b2834b1401014647a89bf019201e40cc40038122000c0288c6706960884109844d0136028c3a4837701522f140b9846b0bce091c11c89f7140223d44df899d00b60d940648267015613c44ef8a2912da060417c807081570244001822104260144633844d0136028c3a480a9178a0d2c0b9846b11ea095c48b899d137e099c4fb8a0106ca329c2698a1112da060c03c81ee81530244001821304420144633844d0136028c3a480b106ee128c14084f1014e0e7420b8a0c81370244001821304420144633844d06960c5c00380a9016227dc50088f5142a0d9418681f109be06ac2ee8351068a163448b824701360c8429440a985361192052c11d027e04d446b89231242249c07e891a8007024411080ab0122088405288f5141a08841098035076a252c05483c5081a10744b68123000602ba054c9bf019204742d0814500ce24cc28e896c814b024411089ea8123024410b89d0812302444e288e500aa26bc064898d04ce08b43e4819b0356271c1a5808d068a272401789cd048e0d942b985c50bd625840d281a90af102464e888e5006a02440548217131a066c1b98453139a10ec47289af0192274c1d883b509da273c0f4893f06de062c00281b904da270c03580a5134502a6048830501b627440cd83730de60e72048c09111ca024e19689c681231e6c4e8408d938a0d44483408b806a00cc4bd407d922e0d44055407b941223d419589eb194a1c1c022828c80f323d44b68a0d024a) (ReplayFast.packedGroup 6 0x12d449a826b06de0662033c05f03060f1408e806b02ce0ed4011800300220154366850d0a2214b42bd893d129612d4033894c80f332ec4d9896301920e540b383c5076a047409f89410c1e24a202fc06b00460044001805f1292282c1da839502cd017e08583bb197625ac091817f137a284425a8a1304d6032402f89e9006a0cb40cc89f506d227fc039c45106f1017e4de826b06960d444ff805f122901ae0398961139e01ac0118011000627341ca8183135e032402a86eb02520ed408a85d1124a271c19689c50696023439d89c90a7a098c69d851680e7000c008806b00e608144e6407380e60e543754073860a04bc4e6406b877600440118073006a000c4e7893f135e27440c584b513a609ac1b78079023a32e40354079935e03240cc40738782008c49f89af138a1c8c18781ab120e013c4bb892500a709540c3402380460eec01188f30022000c1e0839511b20f14472811d0316015c4718003197604fc46d88d7019a15ec29a85630a02313c02984b511ee019e1b781b480a7238c00184ab0972014c21d84810916111c46f82670f8e29fc14388dd11c2091c66f4053800612e447184bd06f200a447682b10a720d9c46f8267010d008e008802311e20f141ca80028047239409a88f08023008c472802300a6236447883b511d623bc008832b11d1004601188f100a6236409a88ef11e60d84015800309560f14652840d084632041c685bf11ce160c46f818d0021008e0298003097612fc2558055019601cc03e8089065e0cc403c8ca509fa0ee401189f5136a0f146408361081a275c033838c811312fc50283b513e2281c1b589cb1372032c19683c513ca108c65285bf190232444cb89db0526041c2a581df0442260203ec003097e12ec0298073011228141da807c8113000c25f84bb00a601cc198807909fa0ee403ec135004501e64f383b500c101ce4a283c109fa0cc44a040678b0609a404f406193c2279419788e880a7000c25f845102160f041bc84bb09fa0d4a018c26700a6237a015c0cb019e238a001c0310056000c03088ef11be019c47480730456237422981d908761f1401c855111aa15dc391834f11d623b41af832280e701843df406780c223d43de800300c223bc19588eb11ea114c22088f706c610ec4788031019e00ac46f822711ba0ed40c788d9031605fc47988db08323032030c0310056000c0658067132e01cc4f2832d140a27c450484530876272c11083b5130225143e3803918ba24442868c97023a04840918061125901ce0018067141201cc11089ca80e7000c5048453087601cc4f8802b132e00c44c087c7007215444888577069e15c44fd4073800600ac4cb8031061e1c8c0d587f91222260421d803880cf00c40158331065e019c4ce899113261c8c3e484fd120225c44cf826b0189019e197833100ce1f3411089c50f92271a033c03104ce0cc401580030456089c229806700e225ec4c1830f0e4613f41d883b5009e23fc4c489851272247c1b1818b0e51019e21d8267065e0cc406587c70a92152c62e8c4f0a32143464b80671502279c22083b513da0ec44a0836302a627a2033c11d194a1c4c2a78067125624344f98121069e250c4f783b319020d744fa810713ad019e08e87130e4623e448983b5024223ea018c02b000626e4471898b019600c42868c5d06620cbc4d989b5137e1f2427e845312ea09cc0cf4031866226cc19789bb136a0c3c391804f124600c41da8121127900ae001802b008e2822030c10302e2259a023c21b139500ae033806100e601e410d802b00fa2fac14982ad053e0ac415182bb137e261c4ef894b04aa062448b8047011224cc0fa810c80fb086c4df8987049226b2015c079043601cc033806100fa2fac14f82a3000601544df89df129606240c9802b142901f603c821b00e6000c03380cb00c226fc4c389ad0fae00ac1bc8a151a32280203cc07300c22012039c067042e1f32030c0610006019c0398445088e282450a8079130e084c4e84079895a09ac19889eb0e46158448b40738006019c3eb821b004501c63f1898080c3000c4df89b911c6111419789b48067118c0d7400980c2241447f82491205000e01988f1000600cc4c1800300662834229843b00e21114220800906e601544dd8a0f133203241358159007215242a589130afa03541a6872313fa279c35283691352021c0bd8a3680e328340518982806701c400480030066114c14f822b042200a43838cc5013900ce03c807d00e60f84004807100a2000c21d809301360c14113897712c226bc21a89d30fb209f401980c7030609ac15280c100d6066204dc051014e086c1da809b12ea257c4e0898b127a0dbc139807481370154064809b12b626244b8893903060dbc0da8111024631ca04dc09b06de0d9c4cf8a0300720d3448c409b8192026c4ae89370316063a04dc0c90306063c4cf893b04d601d2049c9bf130e25b42248a15076a09ac1b78075129501e603e8073001201c4028800306ee328c1688093053e01e2049c37719460a042528bc508760f84028879b0886059c04980a5026a324c66080e101aa0ba4491809b123d02961bb8ca308760a04028804d023a073417a8609056e05ec13b80a5015225f44b2899313de0d9c04a40a981920dac0548939031e24ea054c36b00022654071894e814b)) (q (ReplayFast.packedGroup 6 0x87c11280410016018c130885f06ae09dc00486c11265000e001800113a2004400789c709fa1104009c37906a5003e4e586eb023a000402d89cd026624fc007832b1389003e0008045063e0c1c188835501a217ec111821d195e24944bb898d12c200ec0ec80df001d004606c83771ab500163dd8000800726bc00289cb019e000c00089d108a60874111843b088226344bb89c704ce00e40ec835f0656241c03f89cd138a0104657813312c205fc49f40058002000c4d789d104461e6c2298977138e087421d898d00721f1c483808d0aa20d341848577029e2722001c395000212fc4e68003138e06c41d88019180a108a001c001139a26bc4e580cf0956103402d835f065627146578045063e108c4b08311071a0d542c181e1036e270a000c00111ca00044788011002623ac00288e9065623bc20b83b311b2000c47a84b511ee0db4471826b078a047465d813f11b6007446b4005800223c4008800507662362002c00111e2004c475805b11c6000c0028023004a0d44025834f097623bc18f802b0f7a00c446e88ed06ba238c00880030956006c00f88e108d6210419e85010376239a00fc02900220e0c00184ab04f6007c0cb8245145e120c07a88db081a05fc0aa401b8022000c25582470f82096c03b817b00350096011800111c6000c25588d5004a23dc13585610f7a2372012c8d511c6000c25584b506aa0c440d5806f11ba1584133826511be00cc470402380021744478801311d6016c4718011000612ac25f84b906960e644768a1f06ca239c0e088e51976236a002c00500060d4460b40058022000c00284510f6500160008011000600140d5831108a20a141aa84b910ea0e6424581971061001646a88e3000612ac46e82610ac2099c132826b11be238447b8481035d00060088001000a004c4dd89e70e460c3c1db8913009e06ac4a3892f00a6260a009c3b1002100160008011000a0ec44dd40058002004400183b1141a01cc00880010662004c00183b1141a0edc4a384b5141e09ac1cc80c9006a12ac4fe830b00460bdc0028581051204740908161125d00161b4801106fe000c255843b088a0f2c4cc8457000a26a416a89dc8047004400083310026000c1d88a0d096a283c4fe836906160c5c1ab80c9076e251c1358035139a088410d8983133201d40ec89690106106c0b68958802700441d88a048003004400184ab000202740ed801306620cb44f889b5096a27e41d9826b1286008c4be8561121a0d344f789c706d232ec03a8964804702741968221138d004e0ed809d0022000c03089b313c2105c06484b5078a27b41d9811d04d60db44a0864d12a625044d98003096a27b4135811d002212ac009808b12f60a2403a856105ee258c02c890a802725044d98003096a27b4135811d01920e6400883750956004c48580490046091c04b82870bda157c494851101fd008e02485331ada05bc3d24013936627b4135808103de0d5c0c4818505da2752000c011004627cc4da8001082e0d441e2890d023a171412382550ffe25f2000c9b5019217440088003097e12ec4f88025078a0ecc08e894300260d544f7835d005a264c0d3800113ae05fc50f80d312c900b610d89c6802727c400184bb00220c441a78013009e06ac4868c0d125601c44b280dd0059009600184bb0ba2004420c8965004a27bc188834f009e06ac06e890d125601c4016ca1f02d200b2012c0110832259420689f1000612ec4da80c9194a174402a83e109560cd41ae8c070fe2161c2c28583060e158c2be81b7066e0ce44eb83c708aa287c0d081c502ba0ecc395895512862b5c63d40238ba201540088003065e009401183950832321c4b3802f0fe227ec014830706ca010c4c0803702460ecc4a240438052259c4dc8011000612ac3a182830382287c4ed403792ce26e406580550022000c25587a90382143428a89db0ade140450f8281067221041418455048a269a017c96713720044188834f009e06ac48880dd125a260450f812502d228cc4ed4023865e009400883c50766047401189b9128a00bc4fd8311069e06ac4888319130100be1978003097612fc2e8801106ca26e4065811d008e265c45a81a70002276c0bf8537143e072c4b340238ba20cbc01283c5023a00441d9800307320d2c1a88091004612e44df89171296280450f802f06ca277c13481890331008e001839900220dd425a802300220dd4001801f032e102a012c011000628145068395004a0ef400f8042804b000c25a839900220dd4011c2ed09dd004603383b90022000c1ca807d000600440118067006e283425a806b141e09ac4f3803500be0dcc043831305e6009c27680c900aa12ac1dd82210436260c4cc8089190205844ee892f031a0704271807705de04e44b480f1048e244c012819103f1022608e812d0372060c4b440878a46283201bc07d00ce017c0118011000612ac1a8830f0ba2013c0d58983122624bc2b0803704c6181c4b4407d9376019e033806b0022000c1ca8167061e0d441a58bfb0f3e319c00b806f194a0f6465d8d3d00f305e405a40678022000c1ca802300060044035805f1976059c1e283b5023a04fc033805512be25b449b891d019212d40c5857b12de158c135836f010d019e03583c5027e047401180030022017c03c8035018e060c03389231266) (q (ReplayFast.packedGroup 5 0x260018007001212e2003c0050002001c2298225043a088c21d800d02662732003c005000600040328a0d02660f140208c4b076a112450a89f700f61564028893302f203e2002c005141a0024002c00500060004003800b0972003c0018001142a252c4df8a0913ee09ac1b1832b13d6329465782e712da24cc08f801c801f036429f400b800e00140018001001612ac25d8223082e1564026801b028608740348297187e003c009834d002225da009c31f001600042e880030446119400983ab0465004e001835709760dd400080d90a4e02640098015004207b200ac1a1118e1ab2009c4ef04f22932007c00309760534007831506a20984285400f800605340138029069a0d0c13080788017000c0054007876200160018001000a003c00980070776013410c844b0079001e0098003000204740a38141000e283c4dd8947141625a406f826b06de055a009c9d1001f0004002800f002600f41e040138002088c1128015002625da00ac001027a2732009c001044a004c0a189cc80270014000801306a2047410e8225060a00540af89af0006274c49f89cf138a24944c6896104d6015c0c5836f007e037c0ec80cd036a02cc074852b192900560008225043a0aa40b240138002003c22984ab043a0894008c9af120e000c2b0826b04e6267a007c43b000200141118003044a08740068069139a25dc4e9893f139e26bc4c68c0306de062c04a8960800b000c00084bb077600142298225043a088c21d800312ee274c49f89cf139626bc4c6826b06de062c06781c8801b00040208977135e263401c8906800b000c00083c1000a0c94225832700ba02841e28423041a082c10c81c70329001600280128017000410e844e8013000411289cc800f003c00040038002000c0118009000e000c000800d01e60042004c0070006000406b8141043e04dc0368041002e011411282611266023c004827b048a118c1ab400780060004003800b0282087c00a8137008208941308917137e261c499825500310056237800317e20b3c000800b043e050406b806d008200541128219003e04ac48b89bf130e26740ff894a803f000414985f10555006636c87b701ee1e1a005c01900160f84003800308de0004042801f0047051c1128a0c803f000400680f08033000c0008019001f04ec007401980020034008c011001f0894499400b801e002c0018001003600640064011800204ec081400f8016000c000800f003600444f3804518ce0ee200dc001028e0f12008ca05081e058c18e8758801f000c0008011001e051c00cc1310775003e1e28a0c8017001c00180010846108406c81470bf6) (ReplayFast.packedGroup 0 0xc0008005000e12e41118225001204cc10e89d3131a0ed4006843d138d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20169 : (runProg 6 (evenMask 217) (s20169,get4 s20169 0) p20169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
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
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h52 h64 h84 h88 h93 h100 h102 h107 h110 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u122 (R u121 Z2949 121) 122)
  have u125 := (R u122 (R u121 Z2950 121) 122)
  have u113 := (R u122 (R u121 Z2951 121) 122)
  have u105 := (R u122 (R u121 Z2952 121) 122)
  have u89 := (R u122 (R u121 Z2953 121) 122)
  have u58 := (R u122 Z2965 122)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u118 := (R u126 (R u122 Z3204 122) 126)
  have u124 := (R u126 (R u122 (R u121 Z2992 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2996 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2997 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2998 121) 122) 126)
  have good : Claims4 f s20169 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5378 u90 90) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z940 u20 20),(R u122 (R Z6666 u52 52) 122),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u107 Z2440 107),Z4018⟩,⟨⟨Z247,(R (R Z5768 u106 106) u114 114),Z247,Z247⟩,⟨(R u71 Z1175 71),(R Z6847 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2852,(R Z4463 u124 124)⟩,⟨⟨(R Z487 u90 90),(R u122 Z6050 122),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R Z1655 u94 94) u128 128),Z7265,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z3326,(R Z4921 u90 90)⟩,⟨⟨(R u7 Z713 7),(R u122 Z6382 122),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z2022 71),Z7607,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3668,(R Z5204 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5403 u90 90) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1011 84),Z6728,(R u84 Z1011 84),(R u84 Z1011 84)⟩,(R (R Z2503 u110 110) u128 128),(R Z4099 u114 114)⟩,⟨⟨(R u71 Z318 71),Z5819,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1373,Z6925,Z1373,Z1373⟩,Z2873,(R Z4666 u124 124)⟩,⟨⟨Z548,(R u122 Z6118 122),Z548,Z548⟩,⟨(R u36 Z1768 36),Z7403,(R u36 Z1768 36),(R u36 Z1768 36)⟩,Z3385,(R (R Z4946 u90 90) u114 114)⟩,⟨⟨(R u71 Z751 71),(R u122 (R Z6450 u88 88) 122),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u57 Z2093 57),(R (R Z7689 u28 28) u88 88),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3756,Z5243⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5466 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1064 93),Z6786,(R u93 Z1064 93),(R u93 Z1064 93)⟩,Z2645,Z4223⟩,⟨⟨(R u7 Z336 7),Z5849,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z6980 u52 52),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,(R u57 Z2939 57),Z4734⟩,⟨⟨Z589,(R u122 Z6202 122),Z589,Z589⟩,⟨(R u102 Z1900 102),(R (R Z7442 u52 52) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3472,Z4988⟩,⟨⟨Z796,(R u122 (R Z6530 u88 88) 122),Z796,Z796⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u123 123),(R Z7751 u28 28),(R (R u107 (R Z2241 u105 105) 107) u123 123),(R (R u107 (R Z2241 u105 105) 107) u123 123)⟩,Z3808,(R Z5290 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5632 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z6817,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,(R Z2745 u61 61),(R Z4295 u90 90)⟩,⟨⟨(R u1 Z392 1),(R u122 Z5982 122),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1586,(R Z7078 u44 44),Z1586,Z1586⟩,Z3211,(R Z4794 u90 90)⟩,⟨⟨Z653,(R u122 (R Z6310 u28 28) 122),Z653,Z653⟩,⟨(R u7 Z1986 7),Z7494,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3548,(R Z5044 u114 114)⟩,⟨⟨(R u65 Z849 65),(R u122 Z6602 122),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2401,(R (R Z7828 u44 44) u52 52),Z2401,Z2401⟩,Z3861,(R Z5324 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5391 u90 90) u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z948 84),(R u122 (R Z6682 u52 52) 122),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u107 Z2446 107),Z4038⟩,⟨⟨(R u102 Z286 102),(R (R Z5776 u106 106) u114 114),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1207 u20 20),(R Z6854 u52 52),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2856,(R Z4571 u106 106)⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R u122 Z6066 122),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u1 Z1663 1),Z7293,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3339,Z4929⟩,⟨⟨(R u7 Z722 7),(R u122 Z6398 122),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z2048 36),Z7612,(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3696,Z5209⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5407 u90 90) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1018 84) u88 88),Z6741,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,(R u57 Z2509 57),Z4117⟩,⟨⟨(R u71 Z322 71),(R (R Z5826 u114 114) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1391 u89 89) u123 123),(R Z6935 u88 88),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,Z2877,(R Z4683 u114 114)⟩,⟨⟨Z576,(R u122 Z6138 122),Z576,Z576⟩,⟨(R Z1814 u100 100),(R Z7412 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3413,(R (R Z4950 u90 90) u124 124)⟩,⟨⟨Z764,(R u122 (R Z6478 u44 44) 122),Z764,Z764⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z7708 u44 44) u88 88),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3762,(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5610 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R Z6791 u52 52),Z1077,Z1077⟩,(R (R Z2660 u113 113) u123 123),(R Z4247 u124 124)⟩,⟨⟨(R u7 Z340 7),(R (R Z5862 u114 114) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z6994 u28 28),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R u57 Z2947 57),Z4748⟩,⟨⟨Z593,(R u122 Z6222 122),Z593,Z593⟩,⟨Z1923,(R Z7459 u52 52),Z1923,Z1923⟩,Z3500,(R Z5016 u106 106)⟩,⟨⟨Z800,(R u122 (R Z6546 u28 28) 122),Z800,Z800⟩,⟨Z2306,(R (R Z7761 u28 28) u52 52),Z2306,Z2306⟩,Z3826,(R Z5296 u124 124)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5641 u114 114) u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1137 7),(R Z6825 u44 44),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2769 u118 118) u125 125),Z4319⟩,⟨⟨(R u65 Z424 65),(R u122 Z5998 122),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1591 93),(R (R Z7168 u44 44) u52 52),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z3234 u61 61) u64 64),Z4800⟩,⟨⟨Z663,(R u122 (R Z6334 u44 44) 122),Z663,Z663⟩,⟨(R u7 Z1993 7),(R (R Z7520 u52 52) u88 88),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3572,(R Z5052 u124 124)⟩,⟨⟨Z873,(R u122 Z6618 122),Z873,Z873⟩,⟨Z2409,(R Z7845 u44 44),Z2409,Z2409⟩,Z3866,(R Z5344 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5395 u90 90) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,(R u122 (R Z6702 u52 52) 122),Z969,Z969⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z4055⟩,⟨⟨Z290,(R (R Z5781 u106 106) u124 124),Z290,Z290⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6865 u44 44),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2862,Z4631⟩,⟨⟨(R Z519 u43 43),(R u122 Z6082 122),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1692 65),(R Z7346 u88 88),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3353,Z4934⟩,⟨⟨(R u71 Z736 71),(R u122 Z6418 122),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z2059 102),(R (R Z7633 u28 28) u88 88),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3712,(R Z5216 u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5414 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z6762 u52 52),Z1023,Z1023⟩,(R u57 Z2525 57),(R Z4191 u90 90)⟩,⟨⟨(R u71 Z328 71),Z5834,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1428 84),Z6941,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4703 u124 124)⟩,⟨⟨Z580,(R u122 Z6158 122),Z580,Z580⟩,⟨(R u36 Z1831 36),(R Z7421 u52 52),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z3425,Z4963⟩,⟨⟨Z780,(R u122 (R Z6498 u88 88) 122),Z780,Z780⟩,⟨(R u107 Z2220 107),(R (R Z7723 u44 44) u88 88),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3778,(R Z5273 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5614 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R Z6807 u88 88),Z1082,Z1082⟩,(R u84 Z2699 84),(R (R Z4274 u90 90) u106 106)⟩,⟨⟨(R u71 Z361 71),(R Z5869 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1560,(R Z7018 u44 44),Z1560,Z1560⟩,(R u57 Z3022 57),Z4771⟩,⟨⟨(R u93 Z628 93),(R u122 (R Z6250 u88 88) 122),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u102 Z1963 102),(R Z7466 u52 52),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3506,(R Z5020 u106 106)⟩,⟨⟨Z805,(R u122 (R (R Z6562 u28 28) u52 52) 122),Z805,Z805⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7787 u44 44),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3833,(R Z5305 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5649,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z6833 u88 88),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2826,Z4367⟩,⟨⟨Z452,(R u122 (R Z6014 u44 44) 122),Z452,Z452⟩,⟨Z1597,(R Z7200 u52 52),Z1597,Z1597⟩,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4863 u106 106)⟩,⟨⟨Z689,(R u122 Z6350 122),Z689,Z689⟩,⟨(R u71 Z2007 71),(R Z7557 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3644,(R Z5056 u124 124)⟩,⟨⟨(R Z886 u20 20),(R u122 Z6634 122),(R Z886 u20 20),(R Z886 u20 20)⟩,Z2429,Z3881,(R Z5348 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5399 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1004 84),(R Z6720 u88 88),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2487,Z4070⟩,⟨⟨Z294,(R Z5785 u106 106),Z294,Z294⟩,⟨Z1358,(R (R Z6879 u44 44) u52 52),Z1358,Z1358⟩,Z2866,Z4646⟩,⟨⟨(R u107 Z535 107),(R u122 Z6098 122),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u36 Z1714 36),Z7398,(R u36 Z1714 36),(R u36 Z1714 36)⟩,Z3373,(R Z4939 u90 90)⟩,⟨⟨(R u71 Z745 71),(R u122 (R Z6434 u44 44) 122),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z2072 102),(R Z7645 u28 28),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3735,Z5239⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5433 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1053,Z6779,Z1053,Z1053⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4213 u106 106)⟩,⟨⟨(R u71 Z332 71),(R Z5840 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z6957 u52 52),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,(R (R (R Z2926 u88 88) u118 118) u128 128),(R Z4715 u124 124)⟩,⟨⟨Z585,(R u122 Z6178 122),Z585,Z585⟩,⟨(R Z1894 u38 38),(R Z7436 u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3443,Z4984⟩,⟨⟨Z788,(R u122 (R Z6514 u88 88) 122),Z788,Z788⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u123 123),(R (R Z7744 u28 28) u44 44),(R (R u107 (R Z2236 u105 105) 107) u123 123),(R (R u107 (R Z2236 u105 105) 107) u123 123)⟩,Z3801,Z5285⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5628,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1123 u88 88) u94 94),Z6812,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,(R (R Z2740 u54 54) u61 61),(R Z4286 u90 90)⟩,⟨⟨(R u71 Z367 71),(R u122 Z5962 122),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u93 Z1580 93),(R Z7049 u44 44),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4783⟩,⟨⟨(R u93 Z641 93),(R u122 (R Z6278 u44 44) 122),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z7474,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,Z3524,(R Z5036 u114 114)⟩,⟨⟨(R u1 Z814 1),(R u122 Z6578 122),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R Z7813 u44 44) u52 52),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3854,(R Z5312 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5764 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z6840 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2833,(R Z4447 u114 114)⟩,⟨⟨Z459,(R u122 Z6030 122),Z459,Z459⟩,⟨Z1614,(R Z7241 u88 88),Z1614,Z1614⟩,Z3319,(R Z4881 u124 124)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R u122 Z6366 122),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u71 Z2016 71),(R Z7590 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3656,(R Z5200 u90 90)⟩,⟨⟨(R u84 Z902 84),(R u122 Z6650 122),(R u84 Z902 84),(R u84 Z902 84)⟩,Z2435,Z3885,(R (R Z5374 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5379 u90 90) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z942 u20 20),(R u122 Z6670 122),(R Z942 u20 20),(R Z942 u20 20)⟩,Z2441,Z4022⟩,⟨⟨Z268,(R Z5770 u106 106),Z268,Z268⟩,⟨(R Z1177 u88 88),Z6848,(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2853,Z4467⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R u122 Z6054 122),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z7272,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,Z3328,Z4922⟩,⟨⟨(R u7 Z714 7),(R u122 (R Z6386 u44 44) 122),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z2023 71),Z7609,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3689,(R Z5205 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5404 u90 90) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1012 84),(R Z6729 u52 52),(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R (R Z2504 u110 110) u128 128),Z4103⟩,⟨⟨(R u71 Z319 71),Z5822,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1375,Z6931,Z1375,Z1375⟩,Z2874,(R Z4667 u124 124)⟩,⟨⟨Z551,(R u122 (R Z6126 u88 88) 122),Z551,Z551⟩,⟨(R Z1791 u43 43),Z7404,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z3386,(R Z4947 u90 90)⟩,⟨⟨Z758,(R u122 (R Z6454 u28 28) 122),Z758,Z758⟩,⟨(R u57 Z2100 57),(R (R Z7690 u28 28) u88 88),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3757,Z5244⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5486 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1067 93),Z6787,(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2646,(R Z4231 u114 114)⟩,⟨⟨(R u7 Z337 7),(R (R Z5855 u114 114) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z6984 u88 88),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R u57 Z2940 57),(R Z4735 u90 90)⟩,⟨⟨Z590,(R u122 Z6206 122),Z590,Z590⟩,⟨(R u102 Z1902 102),(R Z7445 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z3489,(R Z4989 u124 124)⟩,⟨⟨Z797,(R u122 (R Z6534 u28 28) 122),Z797,Z797⟩,⟨(R u107 Z2275 107),(R (R Z7752 u28 28) u52 52),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3818,Z5291⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5634,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,Z6821,Z1129,Z1129⟩,Z2761,(R (R Z4307 u90 90) u124 124)⟩,⟨⟨(R u1 Z398 1),(R u122 (R Z5986 u88 88) 122),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1588,Z7079,Z1588,Z1588⟩,Z3231,(R Z4796 u90 90)⟩,⟨⟨(R u30 Z655 30),(R u122 Z6318 122),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u7 Z1987 7),(R Z7502 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3550,(R (R Z5045 u114 114) u124 124)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R u122 Z6606 122),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z2403,(R Z7837 u44 44),Z2403,Z2403⟩,Z3862,(R (R Z5325 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5392 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z950 84),(R u122 (R Z6690 u44 44) 122),(R u84 Z950 84),(R u84 Z950 84)⟩,Z2451,(R Z4042 u124 124)⟩,⟨⟨Z287,(R (R Z5778 u106 106) u114 114),Z287,Z287⟩,⟨(R u57 Z1239 57),Z6857,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2858,(R Z4574 u106 106)⟩,⟨⟨Z493,(R u122 Z6070 122),Z493,Z493⟩,⟨(R u1 Z1666 1),Z7300,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3341,(R Z4931 u114 114)⟩,⟨⟨(R u7 Z723 7),(R u122 (R Z6406 u88 88) 122),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2050,Z7613,Z2050,Z2050⟩,Z3707,(R Z5212 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5410 u90 90) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z6744 u44 44),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,(R u57 Z2512 57),Z4119⟩,⟨⟨(R u71 Z324 71),(R Z5827 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1393 u89 89) u123 123),Z6938,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,Z2878,(R Z4691 u114 114)⟩,⟨⟨Z577,(R u122 Z6142 122),Z577,Z577⟩,⟨(R u36 Z1819 36),Z7415,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z3415,(R Z4951 u90 90)⟩,⟨⟨Z774,(R u122 Z6482 122),Z774,Z774⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z7709 u88 88),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3763,(R Z5270 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5611 u106 106) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1078 30),(R Z6795 u88 88),(R u30 Z1078 30),(R u30 Z1078 30)⟩,(R (R Z2661 u113 113) u123 123),(R Z4248 u124 124)⟩,⟨⟨(R u7 Z341 7),(R Z5864 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z6999 u28 28) u52 52),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4749 u124 124)⟩,⟨⟨Z599,(R u122 (R Z6226 u52 52) 122),Z599,Z599⟩,⟨(R u102 Z1951 102),Z7461,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3501,(R Z5017 u106 106)⟩,⟨⟨Z801,(R u122 (R Z6550 u28 28) 122),Z801,Z801⟩,⟨Z2310,(R (R (R Z7764 u28 28) u44 44) u52 52),Z2310,Z2310⟩,Z3827,Z5297⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5642 u114 114),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1139 7),(R Z6830 u88 88),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R (R Z2770 u113 113) u118 118) u125 125),Z4339⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R u122 Z6002 122),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u93 Z1592 93),Z7181,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z3257,(R Z4832 u114 114)⟩,⟨⟨(R u30 Z664 30),(R u122 Z6338 122),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u7 Z1995 7),(R Z7524 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3579,Z5053⟩,⟨⟨Z882,(R u122 (R Z6622 u52 52) 122),Z882,Z882⟩,Z2415,Z3868,(R Z5345 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5396 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z998 84),(R u122 Z6706 122),(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z4057 u90 90)⟩,⟨⟨(R u102 Z291 102),(R Z5782 u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1341,(R Z6872 u52 52),Z1341,Z1341⟩,Z2863,Z4634⟩,⟨⟨(R u107 Z523 107),(R u122 (R Z6086 u44 44) 122),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u65 Z1698 65),Z7370,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3355,(R Z4935 u124 124)⟩,⟨⟨(R u71 Z739 71),(R u122 Z6422 122),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z2064,(R Z7636 u88 88),Z2064,Z2064⟩,Z3713,(R Z5220 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5415 u90 90) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1044 u29 29),Z6771,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4192 u90 90)⟩,⟨⟨(R u71 Z329 71),(R Z5835 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1437 84),(R Z6942 u44 44),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4704 u124 124)⟩,⟨⟨Z581,(R u122 (R Z6162 u52 52) 122),Z581,Z581⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z7427,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,Z3427,Z4965⟩,⟨⟨Z783,(R u122 (R Z6502 u88 88) 122),Z783,Z783⟩,⟨(R u107 Z2222 107),(R (R Z7729 u44 44) u88 88),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3780,(R Z5274 u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z5615 u106 106) u124 124),Z88,Z88⟩,⟨(R u30 Z1087 30),(R Z6808 u28 28),(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R u71 Z362 71),(R Z5871 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1562,(R Z7027 u44 44),Z1562,Z1562⟩,(R u57 Z3029 57),(R Z4774 u106 106)⟩,⟨⟨(R u93 Z631 93),(R u122 Z6262 122),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z7468,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,Z3517,Z5032⟩,⟨⟨Z806,(R u122 (R Z6566 u28 28) 122),Z806,Z806⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7799 u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3835,Z5306⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5651,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R Z6834 u88 88),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2827,(R Z4431 u106 106)⟩,⟨⟨Z453,(R u122 Z6018 122),Z453,Z453⟩,⟨Z1598,(R Z7211 u44 44),Z1598,Z1598⟩,(R (R Z3261 u125 125) u128 128),(R Z4865 u106 106)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R u122 Z6354 122),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u71 Z2010 71),(R Z7580 u88 88),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3645,(R Z5193 u90 90)⟩,⟨⟨(R Z888 u20 20),(R u122 (R Z6638 u44 44) 122),(R Z888 u20 20),(R Z888 u20 20)⟩,Z2430,Z3882,(R Z5349 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5400 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1005 84),Z6723,(R u84 Z1005 84),(R u84 Z1005 84)⟩,Z2489,Z4071⟩,⟨⟨(R u7 Z306 7),(R (R Z5786 u106 106) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1363 u28 28),(R Z6880 u44 44),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2868,(R Z4650 u114 114)⟩,⟨⟨Z540,(R u122 Z6102 122),Z540,Z540⟩,⟨Z1720,Z7399,Z1720,Z1720⟩,Z3375,(R (R Z4942 u90 90) u106 106)⟩,⟨⟨(R u71 Z746 71),(R u122 Z6438 122),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2076,(R (R Z7650 u28 28) u52 52),Z2076,Z2076⟩,Z3737,Z5240⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5437 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1054 93),Z6780,(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2613,(R Z4214 u106 106)⟩,⟨⟨(R u71 Z333 71),(R (R Z5841 u114 114) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z6963,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,(R (R (R Z2928 u88 88) u118 118) u128 128),Z4718⟩,⟨⟨Z586,(R u122 Z6182 122),Z586,Z586⟩,⟨(R Z1896 u38 38),(R Z7437 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3445,(R Z4985 u114 114)⟩,⟨⟨Z790,(R u122 (R (R Z6518 u44 44) u88 88) 122),Z790,Z790⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u123 123),(R (R Z7746 u28 28) u52 52),(R (R u107 (R Z2238 u105 105) 107) u123 123),(R (R u107 (R Z2238 u105 105) 107) u123 123)⟩,Z3803,(R Z5286 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5629,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z6813,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,(R (R Z2741 u54 54) u61 61),(R Z4288 u90 90)⟩,⟨⟨(R u71 Z369 71),(R u122 Z5970 122),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u93 Z1581 93),Z7050,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4786 u90 90)⟩,⟨⟨(R u93 Z644 93),(R u122 Z6294 122),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1977,(R Z7479 u44 44),Z1977,Z1977⟩,Z3545,Z5038⟩,⟨⟨(R u1 Z817 1),(R u122 Z6582 122),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z7814 u44 44),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3858,(R Z5314 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5765 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R Z6841 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2836,Z4451⟩,⟨⟨Z460,(R u122 Z6034 122),Z460,Z460⟩,⟨Z1638,(R (R Z7244 u44 44) u88 88),Z1638,Z1638⟩,Z3321,Z4885⟩,⟨⟨Z705,(R u122 Z6370 122),Z705,Z705⟩,⟨(R u71 Z2018 71),(R (R Z7595 u28 28) u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3661,(R Z5201 u90 90)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R u122 Z6654 122),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,Z2437,Z3895,(R (R Z5375 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5380 u90 90) u106 106) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z943,(R u122 (R Z6674 u44 44) 122),Z943,Z943⟩,Z2443,(R Z4026 u114 114)⟩,⟨⟨(R Z269 u38 38),(R Z5771 u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1203 u20 20),Z6850,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2854,(R Z4562 u106 106)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R u122 (R Z6058 u88 88) 122),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),Z7273,(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,Z3335,Z4924⟩,⟨⟨(R u7 Z716 7),(R u122 Z6390 122),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2030,(R Z7610 u52 52),Z2030,Z2030⟩,Z3690,(R (R Z5206 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5405 u90 90) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1016 84),Z6730,(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R Z2505 u128 128),Z4109⟩,⟨⟨(R u71 Z320 71),(R Z5824 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1389 u89 89) u123 123),Z6932,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,Z2875,(R Z4675 u114 114)⟩,⟨⟨Z557,(R u122 (R Z6130 u28 28) 122),Z557,Z557⟩,⟨(R u107 Z1805 107),Z7406,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z3388,(R Z4948 u90 90)⟩,⟨⟨Z759,(R u122 Z6466 122),Z759,Z759⟩,⟨(R u57 Z2102 57),(R Z7698 u88 88),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3759,(R Z5245 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5501 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1072,Z6788,Z1072,Z1072⟩,Z2649,Z4235⟩,⟨⟨(R u7 Z338 7),(R (R Z5860 u114 114) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6985 u88 88),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R u57 Z2945 57),(R Z4745 u114 114)⟩,⟨⟨Z591,(R u122 Z6214 122),Z591,Z591⟩,⟨(R u102 Z1903 102),(R Z7446 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z3491,Z4990⟩,⟨⟨Z798,(R u122 (R Z6538 u28 28) 122),Z798,Z798⟩,⟨(R (R (R Z2294 u100 100) u106 106) u124 124),(R Z7753 u28 28),(R (R (R Z2294 u100 100) u106 106) u124 124),(R (R (R Z2294 u100 100) u106 106) u124 124)⟩,Z3823,(R Z5292 u114 114)⟩⟩,⟨⟨⟨Z141,(R Z5639 u114 114),Z141,Z141⟩,⟨(R u7 Z1132 7),Z6823,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R Z2766 u113 113) u118 118) u125 125),(R Z4309 u90 90)⟩,⟨⟨(R u65 Z415 65),(R u122 (R Z5990 u28 28) 122),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1589,(R Z7080 u52 52),Z1589,Z1589⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4797 u90 90) u124 124)⟩,⟨⟨Z657,(R u122 Z6322 122),Z657,Z657⟩,⟨(R u7 Z1990 7),(R Z7510 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3564,(R Z5046 u114 114)⟩,⟨⟨Z864,(R u122 Z6610 122),Z864,Z864⟩,⟨Z2404,(R Z7839 u44 44),Z2404,Z2404⟩,Z3863,(R Z5326 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5393 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z952 84),(R u122 (R (R Z6694 u44 44) u52 52) 122),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2454,(R Z4043 u124 124)⟩,⟨⟨(R u102 Z288 102),(R Z5779 u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u57 Z1251 57),(R Z6859 u44 44),(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2859,(R (R Z4583 u106 106) u124 124)⟩,⟨⟨Z514,(R u122 Z6074 122),Z514,Z514⟩,⟨(R u1 Z1672 1),(R Z7305 u52 52),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3351,Z4932⟩,⟨⟨(R u7 Z725 7),(R u122 (R Z6410 u28 28) 122),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z2054 u38 38),(R Z7616 u52 52),(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3708,Z5214⟩⟩,⟨⟨⟨Z35,(R Z5411 u90 90),Z35,Z35⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z6746 u52 52),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,(R u57 Z2516 57),(R Z4189 u90 90)⟩,⟨⟨(R u71 Z326 71),(R Z5830 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1425 84),Z6939,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2888,Z4695⟩,⟨⟨Z578,(R u122 Z6150 122),Z578,Z578⟩,⟨(R u36 Z1822 36),Z7416,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z3422,Z4953⟩,⟨⟨Z777,(R u122 (R Z6486 u52 52) 122),Z777,Z777⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7713 u88 88),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3775,(R (R Z5271 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5612 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,Z6797,Z1079,Z1079⟩,(R (R Z2663 u113 113) u123 123),(R Z4262 u90 90)⟩,⟨⟨(R u7 Z342 7),(R Z5866 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z7012 u44 44),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u57 Z3019 57),Z4750⟩,⟨⟨(R Z620 u29 29),(R u122 Z6230 122),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u102 Z1954 102),Z7463,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3503,(R Z5018 u106 106)⟩,⟨⟨Z803,(R u122 (R (R Z6554 u28 28) u44 44) 122),Z803,Z803⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7768 u28 28) u52 52),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3829,(R (R Z5301 u114 114) u124 124)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5645 u124 124),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1141 7),(R Z6831 u88 88),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2771 u113 113) u125 125),Z4355⟩,⟨⟨Z440,(R u122 Z6006 122),Z440,Z440⟩,⟨(R u93 Z1594 93),Z7195,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4834⟩,⟨⟨Z680,(R u122 (R Z6342 u52 52) 122),Z680,Z680⟩,⟨(R u7 Z1996 7),(R Z7542 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3613,(R Z5054 u124 124)⟩,⟨⟨Z884,(R u122 Z6626 122),Z884,Z884⟩,(R Z2423 u43 43),Z3875,(R (R Z5346 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5397 u90 90) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z999 84),(R u122 (R Z6710 u52 52) 122),(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z4058 u90 90)⟩,⟨⟨(R u102 Z292 102),(R Z5783 u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1352,Z6873,Z1352,Z1352⟩,Z2864,(R Z4642 u124 124)⟩,⟨⟨(R u107 Z526 107),(R u122 Z6090 122),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1706 u105 105) u113 113),Z7377,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,Z3357,Z4936⟩,⟨⟨(R u71 Z740 71),(R u122 Z6426 122),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z2070 102),(R (R Z7641 u52 52) u88 88),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3715,Z5221⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5416 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,Z6773,Z1046,Z1046⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4194⟩,⟨⟨(R u71 Z330 71),Z5836,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1443 u90 90) u124 124),Z6943,(R (R Z1443 u90 90) u124 124),(R (R Z1443 u90 90) u124 124)⟩,Z2910,Z4707⟩,⟨⟨Z582,(R u122 Z6166 122),Z582,Z582⟩,⟨Z1871,(R Z7430 u44 44),Z1871,Z1871⟩,Z3428,(R Z4981 u106 106)⟩,⟨⟨Z785,(R u122 (R Z6506 u88 88) 122),Z785,Z785⟩,⟨(R u107 Z2224 107),(R Z7741 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3782,(R (R Z5275 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5616 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,Z6809,Z1088,Z1088⟩,Z2719,(R Z4282 u90 90)⟩,⟨⟨(R u71 Z364 71),(R u122 Z5954 122),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1571,(R (R Z7032 u44 44) u52 52),Z1571,Z1571⟩,(R u57 Z3031 57),Z4776⟩,⟨⟨(R u93 Z635 93),(R u122 Z6266 122),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z7469,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,Z3519,Z5033⟩,⟨⟨Z808,(R u122 Z6570 122),Z808,Z808⟩,⟨(R Z2321 u61 61),(R Z7808 u44 44),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3837,(R Z5308 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5652 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z6835 u44 44) u88 88),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2830,Z4439⟩,⟨⟨Z455,(R u122 (R Z6022 u52 52) 122),Z455,Z455⟩,⟨Z1604,Z7220,Z1604,Z1604⟩,(R (R Z3263 u123 123) u125 125),(R (R Z4866 u106 106) u124 124)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R u122 (R Z6358 u88 88) 122),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u71 Z2012 71),(R Z7581 u88 88),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3649,(R Z5195 u90 90)⟩,⟨⟨(R Z890 u20 20),(R u122 Z6642 122),(R Z890 u20 20),(R Z890 u20 20)⟩,Z2431,Z3883,(R (R Z5350 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5401 u90 90) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1006 84),Z6726,(R u84 Z1006 84),(R u84 Z1006 84)⟩,Z2498,Z4091⟩,⟨⟨(R u7 Z314 7),(R Z5787 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1364 u28 28),Z6910,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2869,Z4654⟩,⟨⟨Z546,(R u122 Z6110 122),Z546,Z546⟩,⟨(R u36 Z1726 36),(R Z7400 u88 88),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z3382,(R Z4944 u90 90)⟩,⟨⟨(R u71 Z748 71),(R u122 (R Z6442 u52 52) 122),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z2081 u100 100),Z7668,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3738,(R Z5241 u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5439,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1058 93),Z6784,(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2632,(R Z4215 u106 106)⟩,⟨⟨Z334,(R Z5845 u124 124),Z334,Z334⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6964,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R (R Z2929 u88 88) u128 128),(R Z4723 u124 124)⟩,⟨⟨Z587,(R u122 (R Z6190 u88 88) 122),Z587,Z587⟩,⟨(R u102 Z1898 102),(R Z7439 u88 88),(R u102 Z1898 102),(R u102 Z1898 102)⟩,Z3470,Z4986⟩,⟨⟨Z794,(R u122 (R Z6522 u88 88) 122),Z794,Z794⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u123 123),(R Z7747 u28 28),(R (R u107 (R Z2239 u105 105) 107) u123 123),(R (R u107 (R Z2239 u105 105) 107) u123 123)⟩,Z3805,Z5288⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5630 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R Z6814 u44 44),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4291 u90 90) u114 114)⟩,⟨⟨(R Z386 u88 88),(R u122 Z5974 122),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u93 Z1582 93),(R Z7051 u52 52),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4789 u90 90) u106 106)⟩,⟨⟨Z647,(R u122 Z6298 122),Z647,Z647⟩,⟨(R u7 Z1981 7),(R Z7481 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3546,Z5039⟩,⟨⟨(R u1 Z823 1),(R u122 (R Z6586 u44 44) 122),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7819 u44 44),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3859,(R (R Z5321 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5766 u106 106) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R Z6843 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2839,Z4455⟩,⟨⟨Z462,(R u122 Z6042 122),Z462,Z462⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z7249 u28 28),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,Z3322,(R Z4893 u114 114)⟩,⟨⟨(R u7 Z707 7),(R u122 Z6374 122),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u71 Z2019 71),Z7598,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3663,(R (R Z5202 u90 90) u114 114)⟩,⟨⟨Z928,(R u122 (R Z6658 u44 44) 122),Z928,Z928⟩,(R u107 Z2438 107),(R Z3988 u90 90),(R (R (R Z5376 u90 90) u106 106) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5381 u90 90) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z947 84),(R u122 Z6678 122),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u107 Z2444 107),Z4030⟩,⟨⟨(R Z270 u38 38),(R (R Z5772 u106 106) u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1205 u20 20),Z6851,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2855,(R (R Z4567 u106 106) u114 114)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R u122 (R Z6062 u28 28) 122),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1659,(R Z7283 u44 44),Z1659,Z1659⟩,Z3337,(R Z4927 u106 106)⟩,⟨⟨(R u7 Z720 7),(R u122 (R Z6394 u52 52) 122),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z2047 36),Z7611,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3691,(R Z5207 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5406 u90 90) u114 114) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1017 84) u88 88),Z6740,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,(R (R Z2506 u110 110) u128 128),(R Z4115 u124 124)⟩,⟨⟨(R u71 Z321 71),(R Z5825 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1390 u89 89) u123 123),Z6933,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,Z2876,(R Z4679 u114 114)⟩,⟨⟨Z575,(R u122 Z6134 122),Z575,Z575⟩,⟨(R u107 Z1808 107),(R Z7407 u44 44),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z3390,(R Z4949 u90 90)⟩,⟨⟨Z761,(R u122 Z6474 122),Z761,Z761⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7707 u88 88),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3760,Z5246⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5505,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R Z6789 u44 44),Z1076,Z1076⟩,Z2658,Z4240⟩,⟨⟨(R u7 Z339 7),(R Z5861 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z6990 u52 52) u88 88),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R u57 Z2946 57),Z4746⟩,⟨⟨Z592,(R u122 (R Z6218 u44 44) 122),Z592,Z592⟩,⟨(R u102 Z1905 102),Z7454,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3498,(R (R Z5015 u106 106) u114 114)⟩,⟨⟨Z799,(R u122 (R Z6542 u28 28) 122),Z799,Z799⟩,⟨Z2295,(R (R Z7757 u28 28) u52 52),Z2295,Z2295⟩,Z3824,Z5294⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5640 u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1135 7),Z6824,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R (R Z2767 u113 113) u118 118) u125 125),(R Z4311 u90 90)⟩,⟨⟨(R u65 Z418 65),(R u122 Z5994 122),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1590 93),Z7145,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z3233 u61 61) u64 64),(R Z4798 u90 90)⟩,⟨⟨(R u30 Z658 30),(R u122 Z6330 122),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u7 Z1992 7),(R (R Z7512 u28 28) u88 88),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3570,(R Z5049 u124 124)⟩,⟨⟨Z871,(R u122 (R Z6614 u44 44) 122),Z871,Z871⟩,⟨Z2405,(R (R Z7844 u44 44) u52 52),Z2405,Z2405⟩,Z3864,(R (R Z5342 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5394 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R u122 (R Z6698 u44 44) 122),Z958,Z958⟩,Z2463,Z4046⟩,⟨⟨(R u102 Z289 102),(R Z5780 u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u30 Z1305 30),Z6860,(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2860,(R Z4627 u114 114)⟩,⟨⟨(R Z515 u43 43),(R u122 Z6078 122),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1689 65),Z7325,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3352,Z4933⟩,⟨⟨(R u71 Z733 71),(R u122 Z6414 122),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z2058 102),(R Z7623 u44 44),(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3710,Z5215⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5413 u90 90) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1022 84) u88 88),(R Z6760 u44 44),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,(R u57 Z2518 57),(R Z4190 u90 90)⟩,⟨⟨(R u71 Z327 71),(R Z5833 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1426,Z6940,Z1426,Z1426⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4702 u124 124)⟩,⟨⟨Z579,(R u122 (R Z6154 u44 44) 122),Z579,Z579⟩,⟨(R u36 Z1825 36),Z7418,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z3424,Z4962⟩,⟨⟨Z779,(R u122 (R (R Z6494 u28 28) u88 88) 122),Z779,Z779⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z7714 u44 44) u88 88),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3776,(R Z5272 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5613 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1081 30),(R Z6802 u44 44),(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R (R Z2665 u113 113) u123 123),(R Z4263 u90 90)⟩,⟨⟨(R u7 Z344 7),(R Z5868 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1553,Z7017,Z1553,Z1553⟩,(R u57 Z3020 57),(R Z4768 u90 90)⟩,⟨⟨(R Z625 u29 29),(R u122 Z6242 122),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u102 Z1957 102),Z7465,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3505,(R (R Z5019 u106 106) u124 124)⟩,⟨⟨Z804,(R u122 (R Z6558 u28 28) 122),Z804,Z804⟩,⟨(R (R Z2318 u46 46) u61 61),Z7777,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3830,(R Z5302 u114 114)⟩⟩,⟨⟨⟨Z194,(R Z5648 u124 124),Z194,Z194⟩,⟨(R u7 Z1145 7),(R Z6832 u88 88),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2825,(R Z4363 u124 124)⟩,⟨⟨Z444,(R u122 Z6010 122),Z444,Z444⟩,⟨(R u93 Z1595 93),(R Z7198 u44 44),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z4862 u106 106) u114 114)⟩,⟨⟨Z683,(R u122 Z6346 122),Z683,Z683⟩,⟨(R u7 Z1997 7),(R Z7548 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3620,Z5055⟩,⟨⟨(R Z885 u20 20),(R u122 Z6630 122),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u107 Z2428 107),Z3880,(R Z5347 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5398 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1000 84),Z6718,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z2485,(R Z4059 u90 90)⟩,⟨⟨(R u102 Z293 102),(R (R Z5784 u106 106) u124 124),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1353,(R Z6874 u44 44),Z1353,Z1353⟩,Z2865,(R Z4643 u124 124)⟩,⟨⟨(R u107 Z529 107),(R u122 (R Z6094 u52 52) 122),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1712,Z7378,Z1712,Z1712⟩,Z3372,(R Z4937 u90 90)⟩,⟨⟨(R u71 Z742 71),(R u122 Z6430 122),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z2071 102),(R Z7644 u28 28),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3733,(R Z5237 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5417 u90 90) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1051 93),Z6774,(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R (R Z2585 u54 54) u58 58),Z4203⟩,⟨⟨(R u71 Z331 71),(R Z5837 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1487 93),(R Z6944 u52 52),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2925 u118 118) u128 128),(R Z4714 u124 124)⟩,⟨⟨Z583,(R u122 Z6174 122),Z583,Z583⟩,⟨(R Z1893 u38 38),(R Z7432 u52 52),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3430,Z4983⟩,⟨⟨Z787,(R u122 (R Z6510 u88 88) 122),Z787,Z787⟩,⟨(R u107 Z2233 107),(R Z7743 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3789,(R Z5276 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5626 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,Z6810,Z1108,Z1108⟩,Z2735,(R Z4283 u90 90)⟩,⟨⟨(R u71 Z365 71),(R u122 Z5958 122),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1572,Z7046,Z1572,Z1572⟩,(R u57 Z3033 57),(R Z4782 u124 124)⟩,⟨⟨(R u93 Z637 93),(R u122 Z6270 122),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z7472 u52 52),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,Z3521,(R Z5034 u124 124)⟩,⟨⟨Z809,(R u122 Z6574 122),Z809,Z809⟩,⟨Z2336,Z7809,Z2336,Z2336⟩,Z3840,Z5309⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5762 u106 106) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z6837 u52 52) u88 88),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2832,Z4443⟩,⟨⟨Z456,(R u122 Z6026 122),Z456,Z456⟩,⟨Z1606,(R Z7234 u44 44),Z1606,Z1606⟩,Z3317,(R Z4867 u106 106)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R u122 (R Z6362 u28 28) 122),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u71 Z2013 71),(R Z7589 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3651,(R (R Z5198 u90 90) u106 106)⟩,⟨⟨(R u84 Z891 84),(R u122 (R Z6646 u52 52) 122),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u107 Z2433 107),Z3884,(R Z5351 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5402 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1010 84),(R Z6727 u44 44),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R (R Z2501 u110 110) u128 128),(R Z4098 u114 114)⟩,⟨⟨(R u7 Z317 7),(R (R Z5788 u106 106) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1372,(R Z6913 u44 44),Z1372,Z1372⟩,Z2872,Z4655⟩,⟨⟨Z547,(R u122 Z6114 122),Z547,Z547⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z7402,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,Z3384,(R Z4945 u90 90)⟩,⟨⟨(R u71 Z749 71),(R u122 Z6446 122),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u57 Z2089 57),(R Z7669 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3739,Z5242⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5442,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1060 93),Z6785,(R u93 Z1060 93),(R u93 Z1060 93)⟩,(R Z2635 u52 52),Z4222⟩,⟨⟨(R u7 Z335 7),(R Z5848 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z6972 u28 28),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,(R (R (R Z2930 u88 88) u118 118) u128 128),(R Z4731 u124 124)⟩,⟨⟨Z588,(R u122 (R Z6194 u28 28) 122),Z588,Z588⟩,⟨(R u102 Z1899 102),(R (R Z7440 u44 44) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3471,Z4987⟩,⟨⟨Z795,(R u122 (R (R Z6526 u52 52) u88 88) 122),Z795,Z795⟩,⟨(R (R u107 Z2240 107) u123 123),(R Z7749 u28 28),(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,Z3806,Z5289⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5631,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z6816 u52 52),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4292 u90 90) u114 114)⟩,⟨⟨(R u1 Z389 1),(R u122 Z5978 122),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1583 93),Z7075,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4793 u90 90) u114 114)⟩,⟨⟨Z652,(R u122 (R Z6306 u88 88) 122),Z652,Z652⟩,⟨(R u7 Z1984 7),(R (R Z7484 u44 44) u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3547,(R Z5043 u114 114)⟩,⟨⟨(R u65 Z843 65),(R u122 (R Z6594 u52 52) 122),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z7823 u44 44),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3860,(R Z5323 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5767 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z6846 u28 28) u52 52),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2848,Z4459⟩,⟨⟨Z465,(R u122 Z6046 122),Z465,Z465⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R Z7255 u28 28) u52 52),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,Z3323,(R Z4896 u124 124)⟩,⟨⟨(R u7 Z710 7),(R u122 Z6378 122),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2021 71),Z7605,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3665,(R Z5203 u90 90)⟩,⟨⟨(R Z938 u20 20),(R u122 Z6662 122),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u107 Z2439 107),(R Z4010 u106 106),(R (R Z5377 u90 90) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20169 ok20169)
