import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s40014 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408153) (lf 7674566193072293806102) (lf 57349)) (node (lf 12013854883) (lf 126453166161992) (lf 12013854883) (lf 12013854883)) (node (lf 9371806279240076607646) (lf 8043618185729653817398) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15101321425) (lf 1103490771497566246) (lf 15101321425) (lf 15101321425))) (node (node (lf 352267) (lf 3162439) (lf 882806692772347936) (lf 352267)) (node (lf 10994520702000933650442) (lf 136347495825415) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1026937276495052932) (lf 954865383100809274) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805189808295) (lf 720658405899026440) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812127763) (lf 3187075) (lf 8560181056392919564330) (lf 1812127763)) (node (lf 1466419) (lf 126451354222616) (lf 1466419) (lf 1466419)) (node (lf 16040714439) (lf 1117019159478976584) (lf 16040714439) (lf 16040714439)) (node (lf 7584161873) (lf 1044942872669356040) (lf 7584161873) (lf 7584161873))) (node (node (lf 10805747853) (lf 837768496066019380) (lf 10805747853) (lf 10805747853)) (node (lf 16711688377) (lf 981879284283686956) (lf 16711688377) (lf 16711688377)) (node (lf 16577519767) (lf 134699569741832) (lf 16577519767) (lf 16577519767)) (node (lf 1720444884563640414) (lf 828759097855049740) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1335429) (lf 3227941) (lf 936849887629803542) (lf 1335429)) (node (lf 99517413499043) (lf 7516815371) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557171377) (lf 1035927976699035702) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913024067) (lf 134702926594110) (lf 6913024067) (lf 6913024067))) (node (node (lf 253969) (lf 3244369) (lf 7305658340891777351716) (lf 253969)) (node (lf 97318390292645) (lf 1035926877187244056) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 954868679756578880) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 738678302235164680) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 46732801155093) (lf 94567060045848) (lf 936853188446388286) (lf 46732801155093)) (node (lf 169328347856916) (lf 7822239236948668891180) (lf 169328347856916) (lf 169328347856916)) (node (lf 101553901283135817486237712) (lf 1117015860944044108) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859795) (lf 5903624713299868942348) (lf 1859795) (lf 1859795))) (node (node (lf 4228128799) (lf 1144013269854748683) (lf 4228128799) (lf 4228128799)) (node (lf 105015911211163) (lf 819754093328646196) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733373595) (lf 1103463281961631756) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153061708313116862) (lf 8560199054298754662412) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 6272613645666841002010) (lf 2483101701)) (node (lf 56628540203047) (lf 1026940568519524363) (lf 56628540203047) (lf 56628540203047)) (node (lf 5570601027) (lf 981884781841825846) (lf 5570601027) (lf 5570601027)) (node (lf 128108474425509) (lf 1103496271203270726) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1433739) (lf 3277151) (lf 8191246171619522560036) (lf 1433739)) (node (lf 3154468903) (lf 1026926274868150296) (lf 3154468903) (lf 3154468903)) (node (lf 13893198019) (lf 8486511185782886891584) (lf 13893198019) (lf 13893198019)) (node (lf 15168258218) (lf 936838887815544840) (lf 15168258218) (lf 15168258218))) (node (node (lf 10256524826167014998022) (lf 125351036649479) (lf 1044949475108126800) (lf 10256524826167014998022)) (node (lf 11437512784544503578662) (lf 9371783753541599313964) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916739) (lf 9150611997831264501844) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 7305586270103599759372) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966579351) (lf 1144014369366392843) (lf 14966579351) (lf 14966579351)) (node (lf 1548461) (lf 8486367063997741006900) (lf 1548461) (lf 1548461)) (node (lf 1826911) (lf 1103472078725873686) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 828753600833699860) (lf 3326211) (lf 3326211)))) (node (node (node (lf 73735) (lf 3440955) (lf 7674728324857902694426) (lf 73735)) (node (lf 12416589991) (lf 1117015861950873696) (lf 12416589991) (lf 12416589991)) (node (lf 46734143692867) (lf 8412580091001303466042) (lf 46734143692867) (lf 46734143692867)) (node (lf 108203214782563847118798886) (lf 882782497342062600) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957257) (lf 3260783) (lf 7305766428382346068006) (lf 5435957257)) (node (lf 1450033) (lf 139646433067032) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 1035944469373550664) (lf 6376005711) (lf 6376005711)) (node (lf 13503584177088541343790) (lf 107764488110088) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 85232590957989897410068490) (lf 94563100622859) (lf 7674755369545411149892) (lf 85232590957989897410068490)) (node (lf 135802505322647) (lf 954857684640301100) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295802005) (lf 9372063002007264231514) (lf 14295802005) (lf 14295802005)) (node (lf 16712130793) (lf 7305631306099873546252) (lf 16712130793) (lf 16712130793))) (node (node (lf 123708011454623) (lf 1008911876090232843) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691372719) (lf 9371900851529957670964) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967070927) (lf 1103496268653133856) (lf 14967070927) (lf 14967070927)) (node (lf 3326221) (lf 7674737328758622568468) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548869) (lf 3195163) (lf 7305649325995941199894) (lf 548869)) (node (lf 8338730055520019054755) (lf 9329049672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926223028256) (lf 9371783759039157452854) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025113761) (lf 1103512761730449446) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1400971) (lf 3293511) (lf 1044936279357980704) (lf 1400971)) (node (lf 11611234467) (lf 819749693805658136) (lf 11611234467) (lf 11611234467)) (node (lf 56630151028807) (lf 1008908578629353530) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076843046387410583718) (lf 101165136265224) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403094675) (lf 3383707) (lf 936849889374634032) (lf 10403094675)) (node (lf 12282405043) (lf 6715425585324827770924) (lf 12282405043) (lf 12282405043)) (node (lf 44535523156041) (lf 1144050653250650184) (lf 44535523156041) (lf 44535523156041)) (node (lf 974899) (lf 999907975236206600) (lf 974899) (lf 974899))) (node (node (lf 14832377997) (lf 98965375221812) (lf 14832377997) (lf 14832377997)) (node (lf 1414164371814629418) (lf 9371954890327439704108) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 2040033) (lf 134701180551176) (lf 2040033) (lf 2040033)) (node (lf 141304358953199) (lf 891813890684928012) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1335431) (lf 3211559) (lf 7674701301061115166742) (lf 1335431)) (node (lf 11611185285) (lf 139646433067019) (lf 11611185285) (lf 11611185285)) (node (lf 141300197695665) (lf 981884780365316150) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789603) (lf 134705074077790) (lf 15369789603) (lf 15369789603))) (node (node (lf 385035) (lf 3391829) (lf 7453250307880231714852) (lf 385035)) (node (lf 97318390243469) (lf 864791188308672536) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874309) (lf 1116998268757835840) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835916005) (lf 855771894291628040) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12147925139) (lf 102263641554968) (lf 936856486981271620) (lf 12147925139)) (node (lf 101716973740181) (lf 819749697698054188) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159329751184) (lf 1144039658134208588) (lf 123159329751184) (lf 123159329751184)) (node (lf 2040053) (lf 6493920523659648335884) (lf 2040053) (lf 2040053))) (node (node (lf 6375596059) (lf 100064618414134) (lf 6375596059) (lf 6375596059)) (node (lf 855787295844155546) (lf 819754095744565300) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 120410684874907) (lf 1103490769752735756) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249067201) (lf 7305586274501646270484) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4630618117) (lf 3391797) (lf 828753601236353050) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 119856096477274) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13356277955) (lf 9371954895824997842998) (lf 13356277955) (lf 13356277955)) (node (lf 1099005867797004452) (lf 1103509465611436106) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1695879) (lf 3408225) (lf 6494019617145101828134) (lf 1695879)) (node (lf 7449468967) (lf 116553870278680) (lf 7449468967) (lf 7449468967)) (node (lf 44535388921925) (lf 1026926275673751616) (lf 44535388921925) (lf 44535388921925)) (node (lf 925741) (lf 936839987327189000) (lf 925741) (lf 925741))) (node (node (lf 12282224791) (lf 9060614168) (lf 7674728344649111994430) (lf 12282224791)) (node (lf 105015777091763) (lf 8043645201829859950636) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728659) (lf 1117009263874408532) (lf 1728659) (lf 1728659)) (node (lf 2089207) (lf 6051225687487578062860) (lf 2089207) (lf 2089207))) (node (node (lf 35736342749209) (lf 981886979388424203) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356211743) (lf 1035926877187407924) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913153249393756454942) (lf 1103489670912180246) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3547567) (lf 7305703368091958116372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3277119) (lf 8560226083593100328986) (lf 1237127)) (node (lf 15637815461) (lf 1035953267949748324) (lf 15637815461) (lf 15637815461)) (node (lf 55531042054213) (lf 102262098165818) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643239) (lf 720657306387382280) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10805715085) (lf 3482023) (lf 7674737338654227218470) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 1008926169741606936) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731147) (lf 119854284357704) (lf 7449731147) (lf 7449731147)) (node (lf 16040911055) (lf 122058139484168) (lf 16040911055) (lf 16040911055))) (node (node (lf 14698111123) (lf 954857688331354156) (lf 8560289157077627813956) (lf 14698111123)) (node (lf 9076626847213796245654) (lf 1035922479140929580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728663) (lf 1117015860944175200) (lf 1728663) (lf 1728663)) (node (lf 17249018041) (lf 6272640659568023879692) (lf 17249018041) (lf 17249018041))) (node (node (lf 123708011454609) (lf 105560632983563) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117023) (lf 1008905280094470196) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202699612319) (lf 1103478676735262756) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260687) (lf 8191291198819703324692) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548875) (lf 3326235) (lf 7674593214670058078230) (lf 548875)) (node (lf 55528894341157) (lf 116553870311435) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691421881) (lf 8412580088802280210486) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709890896033) (lf 1103509463463952426) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 9887797105876965343236) (lf 3490121) (lf 8191237162221244547104) (lf 9887797105876965343236)) (node (lf 6862972516324592599178) (lf 981879282806915096) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12027736546106405347334) (lf 1116994970223247418) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 62129454243941) (lf 936831191234035720) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013723795) (lf 3539327) (lf 7453376415266868084784) (lf 12013723795)) (node (lf 12550856883) (lf 8043591158634331406380) (lf 12550856883) (lf 12550856883)) (node (lf 53331750395977) (lf 116555749425228) (lf 53331750395977) (lf 53331750395977)) (node (lf 1666396739890462770) (lf 1044946171204288520) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 990879889287708812) (lf 954862082686615563) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 11584834533905444192282) (lf 1035922479812231212) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 52232909905947) (lf 134702925594632) (lf 52232909905947) (lf 52232909905947)) (node (lf 141304358756543) (lf 7453340366678639755276) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597579) (lf 3326247) (lf 7453376400973216923670) (lf 1597579)) (node (lf 15369281669) (lf 1026937269984591883) (lf 15369281669) (lf 15369281669)) (node (lf 9445602264933595545776) (lf 1144014369366573110) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859779) (lf 1103490773108179006) (lf 1859779) (lf 1859779))) (node (node (lf 647215) (lf 3539285) (lf 891813892295540772) (lf 647215)) (node (lf 846773498580123788) (lf 1144014369366392856) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12101532530700077023300) (lf 9150539929242110165056) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 136355080093924) (lf 999887084514967560) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14295408773) (lf 9060319256) (lf 909835988728627270) (lf 14295408773)) (node (lf 9002857885867424759972) (lf 837764093523214380) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15034097808) (lf 139646433361996) (lf 15034097808) (lf 15034097808)) (node (lf 2023543) (lf 7305577262904345001996) (lf 2023543) (lf 2023543))) (node (node (lf 10805829787) (lf 981884780365135883) (lf 10805829787) (lf 10805829787)) (node (lf 12685107381) (lf 8412553066105004310580) (lf 12685107381) (lf 12685107381)) (node (lf 990912328639266970) (lf 1103472078591655956) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1157564758855778496) (lf 828750302298767380) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 10000375941) (lf 3522869) (lf 8191120065332397817882) (lf 10000375941)) (node (lf 15503515811) (lf 1144034160575987723) (lf 15503515811) (lf 15503515811)) (node (lf 13624729795) (lf 1035927977370370102) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 1103512766159634536) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7600842271574581133446) (lf 3539297) (lf 855785095410728998) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 7516782616) (lf 12819243183) (lf 12819243183)) (node (lf 42336231399437) (lf 1116998268758130752) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 882798990016725000) (lf 1957999) (lf 1957999))) (node (node (lf 18143619768329) (lf 139647037456408) (lf 8560181067388035842110) (lf 18143619768329)) (node (lf 105015777091735) (lf 9371810775139363586092) (lf 105015777091735) (lf 105015777091735)) (node (lf 186922681647172) (lf 1008926170815397978) (lf 186922681647172) (lf 186922681647172)) (node (lf 2023607) (lf 7010456379322219577356) (lf 2023607) (lf 2023607))) (node (node (lf 53330676293657) (lf 1144016568389681163) (lf 53330676293657) (lf 53330676293657)) (node (lf 96111964126363120197550110) (lf 954862082686812212) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321435) (lf 1103509462121775126) (lf 15101321435) (lf 15101321435)) (node (lf 3227913) (lf 936849887495585812) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40133852274697) (lf 3375425) (lf 7231871362397781671968) (lf 40133852274697)) (node (lf 1044936280432230564) (lf 1117018060974129252) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 97926681079912863791333380) (lf 981886979388571706) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288199) (lf 101165002031112) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14027071633) (lf 3252619) (lf 7010555475006696325162) (lf 14027071633)) (node (lf 11879702701) (lf 1144034160575987736) (lf 11879702701) (lf 11879702701)) (node (lf 14027448523) (lf 123152819290184) (lf 14027448523) (lf 14027448523)) (node (lf 140203773452495) (lf 891817184522125320) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805797013) (lf 1026915282100977708) (lf 8560289158177139441734) (lf 10805797013)) (node (lf 12416639157) (lf 8043735273822407524396) (lf 12416639157) (lf 12416639157)) (node (lf 2023623) (lf 9371981942711529554020) (lf 2023623) (lf 2023623)) (node (lf 2105565) (lf 8560036924712169029644) (lf 2105565) (lf 2105565))) (node (node (lf 2885984291) (lf 5100863499) (lf 2885984291) (lf 2885984291)) (node (lf 140200551866527) (lf 9371972909123995729972) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843297) (lf 1103490771363348516) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 6272586621870053474326) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277089) (lf 7674638250666331865110) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 125353386082380) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197744825) (lf 100060658991158) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345375905) (lf 1103496269726875696) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 11610988677) (lf 3342667) (lf 8191291205416773091360) (lf 11610988677)) (node (lf 24741897609229) (lf 1144008871808172056) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503843527) (lf 1035933474257174592) (lf 15503843527) (lf 15503843527)) (node (lf 62129454243913) (lf 882790193923571720) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7748434236364146507923) (lf 9060286475) (lf 8560226095687728234544) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 6863008545114027376684) (lf 12550824083) (lf 12550824083)) (node (lf 53331750363153) (lf 119854284357708) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007219) (lf 1044957166320730120) (lf 2007219) (lf 2007219))) (node (node (lf 990895282853150860) (lf 1035926879402246196) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 103916399648939) (lf 1144008871808729132) (lf 103916399648939) (lf 103916399648939)) (node (lf 1558297154224209946) (lf 134704133701640) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 140203773386943) (lf 8560181039900245147660) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 7158066364012550996100) (lf 3260715) (lf 8191291199919214952470) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 1117009265149542484) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602263833815416992) (lf 9371900852629469298742) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7047258149) (lf 1103503967650562116) (lf 7047258149) (lf 7047258149))) (node (node (lf 1302673) (lf 3490139) (lf 7674701308757696561188) (lf 1302673)) (node (lf 3288719403) (lf 102262098051096) (lf 3288719403) (lf 3288719403)) (node (lf 1663051) (lf 8486484164185122619456) (lf 1663051) (lf 1663051)) (node (lf 15235375275) (lf 101166075904008) (lf 15235375275) (lf 15235375275))) (node (node (lf 1237015) (lf 119855827861528) (lf 1071965575314260038) (lf 1237015)) (node (lf 1499191) (lf 8412553061706957799468) (lf 1499191) (lf 1499191)) (node (lf 5704933395) (lf 9371927890719907987540) (lf 5704933395) (lf 5704933395)) (node (lf 8523800679) (lf 8559955859918876213260) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671579287) (lf 1035927978913873974) (lf 10671579287) (lf 10671579287)) (node (lf 12953559213) (lf 864790089333997620) (lf 12953559213) (lf 12953559213)) (node (lf 1810651) (lf 1103496267847827476) (lf 1810651) (lf 1810651)) (node (lf 3252619) (lf 8191075026037589147668) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 3473719) (lf 891813891624452122) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 1026943869671735392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15235375299) (lf 9372062982216054931510) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 720652908340805640) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 3288473613) (lf 3228009) (lf 936849888703545382) (lf 3288473613)) (node (lf 16040452267) (lf 125351037075480) (lf 16040452267) (lf 16040452267)) (node (lf 12248998395249496195084) (lf 125351037075528) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 69826438291535) (lf 882802288551657480) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1261025489527668744) (lf 819749699509993516) (lf 7453376426261984362564) (lf 1261025489527668744)) (node (lf 105015642841239) (lf 1035922479140896812) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916741) (lf 1035947768579670106) (lf 14295916741) (lf 14295916741)) (node (lf 25233924214) (lf 7674539165976971395084) (lf 25233924214) (lf 25233924214))) (node (node (lf 10625756967207516225552) (lf 105558217064459) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691405495) (lf 98963563315252) (lf 106115691405495) (lf 106115691405495)) (node (lf 17114603743) (lf 1103478676466827296) (lf 17114603743) (lf 17114603743)) (node (lf 3178765) (lf 7305793440084505690132) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205143287027277830) (lf 3522881) (lf 828759099197227040) (lf 9740205143287027277830)) (node (lf 127555698294948) (lf 126452897808486) (lf 127555698294948) (lf 127555698294948)) (node (lf 125358554259650) (lf 102262098198586) (lf 125358554259650) (lf 125358554259650)) (node (lf 127008828350631) (lf 936830091722391560) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1543675923) (lf 3449251) (lf 8781442906086034505770) (lf 1543675923)) (node (lf 11879686289) (lf 1035953265466703896) (lf 11879686289) (lf 11879686289)) (node (lf 13893198023) (lf 125351842578504) (lf 13893198023) (lf 13893198023)) (node (lf 7584210993) (lf 891820483057057800) (lf 7584210993) (lf 7584210993))) (node (node (lf 10403094669) (lf 1116987274648551468) (lf 10403094669) (lf 10403094669)) (node (lf 16711622839) (lf 9371900847131911159852) (lf 16711622839) (lf 16711622839)) (node (lf 14161600663) (lf 1117019159479058534) (lf 14161600663) (lf 14161600663)) (node (lf 1810621) (lf 7305676342096147333132) (lf 1810621) (lf 1810621))) (node (node (lf 11476967587) (lf 123154362794056) (lf 11476967587) (lf 11476967587)) (node (lf 9371810785588751548590) (lf 1144013269855240244) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1585320401457250336) (lf 1103512761596231716) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227927) (lf 828750302432985110) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 90117) (lf 3424537) (lf 8191075027137100775446) (lf 90117)) (node (lf 15235080355) (lf 7516782599) (lf 15235080355) (lf 15235080355)) (node (lf 1581121) (lf 8412553067204515938358) (lf 1581121) (lf 1581121)) (node (lf 17248821471) (lf 1103496269055787046) (lf 17248821471) (lf 17248821471))) (node (node (lf 614411) (lf 3211591) (lf 891813892027105312) (lf 614411)) (node (lf 102816082665643) (lf 136347495825419) (lf 102816082665643) (lf 102816082665643)) (node (lf 125358554259588) (lf 9371900854828492554298) (lf 125358554259588) (lf 125358554259588)) (node (lf 9076870068535266394310) (lf 738672804676943880) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3422740499) (lf 3219847) (lf 8781695107665167712298) (lf 3422740499)) (node (lf 3691421747) (lf 136347495825432) (lf 3691421747) (lf 3691421747)) (node (lf 16040845519) (lf 1144040757645852744) (lf 16040845519) (lf 16040845519)) (node (lf 7583965233) (lf 1071964470836232200) (lf 7583965233) (lf 7583965233))) (node (node (lf 12684894357) (lf 864790093561856052) (lf 12684894357) (lf 12684894357)) (node (lf 1116998273120780468) (lf 9371927868729675431980) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1108007568218308758) (lf 134700106678280) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1720444884563640382) (lf 7010555458514021908492) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1597573) (lf 3260709) (lf 999900282413105174) (lf 1597573)) (node (lf 125905692565667) (lf 9329049676) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557171361) (lf 100063074910262) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504023779) (lf 134703329247300) (lf 15504023779) (lf 15504023779))) (node (node (lf 385041) (lf 3293521) (lf 6494019616045590200356) (lf 385041)) (node (lf 97318390292621) (lf 98963563118616) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874311) (lf 981890277923455040) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 747685501624123400) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46732801122309) (lf 94567328481304) (lf 1044939579503476798) (lf 46732801122309)) (node (lf 1387137825643986964) (lf 8043600165833586163756) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 101553901350691461298487312) (lf 1144037459110920268) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859763) (lf 6051198665889813790732) (lf 1859763) (lf 1859763))) (node (node (lf 6375612447) (lf 837769590141796363) (lf 6375612447) (lf 6375612447)) (node (lf 102816351084699) (lf 7822239241346715402292) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066955) (lf 1103472078054785036) (lf 122610245066955) (lf 122610245066955)) (node (lf 1148553160883421374) (lf 8781559983183671934988) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4630585349) (lf 3260721) (lf 6272631660065350516762) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 1035947770123173978) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5033746499) (lf 9371927874227233570870) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 1103503967784779846) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695883) (lf 3318163) (lf 8560181053094384680996) (lf 1695883)) (node (lf 4228243499) (lf 105560632983576) (lf 4228243499) (lf 4228243499)) (node (lf 14698537163) (lf 1008911877164236864) (lf 14698537163) (lf 14698537163)) (node (lf 130857051963562) (lf 101166210138120) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10256632915856673923078) (lf 125353386082328) (lf 1071971072872398928) (lf 10256632915856673923078)) (node (lf 11437512784544503578646) (lf 864785691287486508) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916691) (lf 9371972926716181774420) (lf 14295916691) (lf 14295916691)) (node (lf 2040055) (lf 7453160222693544607756) (lf 2040055) (lf 2040055))) (node (node (lf 14966841503) (lf 102259682131979) (lf 14966841503) (lf 14966841503)) (node (lf 1564735) (lf 864790092018352180) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 1103473178237517846) (lf 69825498701915) (lf 69825498701915)) (node (lf 3350935) (lf 7305658332095684329492) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3506491) (lf 8560172040397571784730) (lf 188423)) (node (lf 15637815463) (lf 1117015860944044043) (lf 15637815463) (lf 15637815463)) (node (lf 55531042021443) (lf 864793390553235514) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214755541699262988326) (lf 891789696731021320) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 3288604689) (lf 3285391) (lf 7305793449980110340134) (lf 3288604689)) (node (lf 35737416622125) (lf 981901273039798296) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747535) (lf 116555749425224) (lf 7449747535) (lf 7449747535)) (node (lf 110621361578709332299202606) (lf 108863999754248) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12550660251) (lf 94567328743468) (lf 8560199085085080240196) (lf 12550660251)) (node (lf 7010591510958326464662) (lf 981879282807177260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 1026943867859796064) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130745) (lf 7453205258689818394636) (lf 16712130745) (lf 16712130745))) (node (node (lf 12953329809) (lf 1026926274868150283) (lf 12953329809) (lf 12953329809)) (node (lf 106115691372703) (lf 981883682330198068) (lf 106115691372703) (lf 106115691372703)) (node (lf 17114587355) (lf 1103503965234642976) (lf 17114587355) (lf 17114587355)) (node (lf 3162383) (lf 8191246162823429537812) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286727) (lf 3244315) (lf 7674584207470803320854) (lf 286727)) (node (lf 1351717) (lf 136348502523976) (lf 1351717) (lf 1351717)) (node (lf 1441187619047604256) (lf 864791188845625398) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 141302345490593) (lf 134702523826218) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1663115) (lf 3342663) (lf 7674701306558673305632) (lf 1663115)) (node (lf 12550774955) (lf 864785690750451736) (lf 12550774955) (lf 12550774955)) (node (lf 12027628456416746422278) (lf 1026922977138868282) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9076870068535266164902) (lf 855766396733407240) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013707411) (lf 3408255) (lf 7305766433879904206896) (lf 12013707411)) (node (lf 12550840499) (lf 810742495758942252) (lf 12550840499) (lf 12550840499)) (node (lf 53331750412361) (lf 1008922871206674508) (lf 53331750412361) (lf 53331750412361)) (node (lf 811091) (lf 1044943972181000200) (lf 811091) (lf 811091))) (node (node (lf 12684796045) (lf 98961147199499) (lf 12684796045) (lf 12684796045)) (node (lf 1414164371814629402) (lf 1026915280557473836) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16711950549) (lf 134701314785288) (lf 16711950549) (lf 16711950549)) (node (lf 141304358953183) (lf 909828289194442764) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1597575) (lf 3227943) (lf 7305793441184017317910) (lf 1597575)) (node (lf 15369347237) (lf 981901273039798283) (lf 15369347237) (lf 15369347237)) (node (lf 141300197695649) (lf 1008906378532192310) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892579) (lf 134705745166440) (lf 1892579) (lf 1892579))) (node (node (lf 647179) (lf 3424597) (lf 8560054952304818077732) (lf 647179)) (node (lf 103915728511117) (lf 100060658843672) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120437257) (lf 1144019866924712000) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257893) (lf 882793492458504200) (lf 15638257893) (lf 15638257893))) (node (node (lf 14295408787) (lf 102263909990424) (lf 999906881764573252) (lf 14295408787)) (node (lf 99517816152213) (lf 9150404810258172526636) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027440272) (lf 126451354222668) (lf 14027440272) (lf 14027440272)) (node (lf 2007269) (lf 828743704692031500) (lf 2007269) (lf 2007269))) (node (node (lf 4228112407) (lf 100060658843659) (lf 4228112407) (lf 4228112407)) (node (lf 846779546229620890) (lf 9371765743541136310324) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253867210) (lf 1103496267310956556) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17249018081) (lf 7674521155976508391444) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2483200005) (lf 3424565) (lf 6494019610548032061466) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 1117012563684425818) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13624713411) (lf 8486529194683838267446) (lf 13624713411) (lf 13624713411)) (node (lf 1099004218327990436) (lf 1103512764146368586) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1433759) (lf 3440993) (lf 828755801064947750) (lf 1433759)) (node (lf 7449600047) (lf 123151745351704) (lf 7449600047) (lf 7449600047)) (node (lf 5436448843) (lf 9150611986836148224064) (lf 5436448843) (lf 5436448843)) (node (lf 827469) (lf 1044926379994693640) (lf 827469) (lf 827469))) (node (node (lf 819742003734659206) (lf 7516389387) (lf 8560172060188781084734) (lf 819742003734659206)) (node (lf 101717107957927) (lf 8412580083304722071596) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569923) (lf 1144030862041284692) (lf 14698569923) (lf 14698569923)) (node (lf 17114783927) (lf 6272586616372495335436) (lf 17114783927) (lf 17114783927))) (node (node (lf 53330676293663) (lf 1026922976333217803) (lf 53330676293663) (lf 53330676293663)) (node (lf 69823350956087) (lf 98963563282484) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658228184424664121374) (lf 1103490770423824406) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3383707) (lf 7674638249566820237332) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1368199) (lf 3309887) (lf 8781587012478017601562) (lf 1368199)) (node (lf 15637880997) (lf 125353386180708) (lf 15637880997) (lf 15637880997)) (node (lf 55531042086981) (lf 1116994970222919738) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726957799) (lf 738671705165299720) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 11879456909) (lf 3359091) (lf 8191246172719034187814) (lf 11879456909)) (node (lf 11216124826914795126800) (lf 1026940568519524376) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6375989319) (lf 1144034160575987784) (lf 6375989319) (lf 6375989319)) (node (lf 16040911023) (lf 127555697704968) (lf 16040911023) (lf 16040911023))) (node (node (lf 14698373275) (lf 981879282806915083) (lf 8560199086184591867974) (lf 14698373275)) (node (lf 9076653869361651826838) (lf 94565516804140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827015) (lf 1144037459111051360) (lf 1827015) (lf 1827015)) (node (lf 16712016057) (lf 828753600296828940) (lf 16712016057) (lf 16712016057))) (node (node (lf 1008911880453079184) (lf 105562445316160) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 105015911309487) (lf 8486529193584326639668) (lf 105015911309487) (lf 105015911309487)) (node (lf 17114587343) (lf 134702523777060) (lf 17114587343) (lf 17114587343)) (node (lf 3293455) (lf 8560226080294565445652) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286739) (lf 3178785) (lf 6494019608349008805910) (lf 286739)) (node (lf 55528894275589) (lf 119852807847947) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115691421857) (lf 864791191529979958) (lf 106115691421857) (lf 106115691421857)) (node (lf 17248821457) (lf 134702523875376) (lf 17248821457) (lf 17248821457))) (node (node (lf 81000834017446539126980612) (lf 3162443) (lf 8560172043696106668064) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1026915279751708696) (lf 1417261) (lf 1417261)) (node (lf 12027736546106338197510) (lf 1144016568390123578) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500755045) (lf 999881586956746760) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161207443) (lf 9059893259) (lf 7674737344151785357360) (lf 14161207443)) (node (lf 12282388643) (lf 8412526040109193527340) (lf 12282388643) (lf 12282388643)) (node (lf 62127843418185) (lf 1117009263874179148) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023669) (lf 999913472794427400) (lf 2023669) (lf 2023669))) (node (node (lf 990895282853200020) (lf 981883680853491723) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105016045559987) (lf 9150620983040286703660) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232909840411) (lf 134703328296968) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310388959) (lf 7674728317161321299980) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1335443) (lf 3162411) (lf 7674737329858134196246) (lf 1335443)) (node (lf 99517413499013) (lf 1035944471588290644) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602264933595545760) (lf 8412670160794827784246) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1859747) (lf 1103509464806129726) (lf 1859747) (lf 1859747))) (node (node (lf 81605370723245044590002182) (lf 3359067) (lf 936849888569327652) (lf 81605370723245044590002182)) (node (lf 846771849111306380) (lf 864793387331960856) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12101532526851584983048) (lf 9371900858127027437632) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040878283) (lf 1044923081459761160) (lf 16040878283) (lf 16040878283))) (node (node (lf 14295670933) (lf 5100470283) (lf 936857586492899398) (lf 14295670933)) (node (lf 9002857885867424759956) (lf 837764093791649836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 1144050653250650188) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 7453151215494289850380) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805829783) (lf 1008906381149601846) (lf 10805829783) (lf 10805829783)) (node (lf 12685107373) (lf 8486340042399976734772) (lf 12685107373) (lf 12685107373)) (node (lf 999919527894007962) (lf 1103478675661520916) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162371) (lf 7231844334202947633172) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074117765) (lf 3359031) (lf 7305703371390492999706) (lf 11074117765)) (node (lf 12282355879) (lf 1144034161448697946) (lf 12282355879) (lf 12282355879)) (node (lf 14161600707) (lf 9371981917422762115126) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 666609712007053320) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187857) (lf 3391845) (lf 882806693175001126) (lf 1187857)) (node (lf 16040468655) (lf 116553870311448) (lf 16040468655) (lf 16040468655)) (node (lf 5167996941) (lf 1144019866925006912) (lf 5167996941) (lf 5167996941)) (node (lf 69826572574823) (lf 891806189405683720) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 18143619751945) (lf 810742494416699403) (lf 8191291221909447508030) (lf 18143619751945)) (node (lf 101717107859607) (lf 94563100852268) (lf 101717107859607) (lf 101717107859607)) (node (lf 186922681647124) (lf 9371954915616207143002) (lf 186922681647124) (lf 186922681647124)) (node (lf 2039929) (lf 7231817308207136849932) (lf 2039929) (lf 2039929))) (node (node (lf 53330676293649) (lf 105562176553024) (lf 53330676293649) (lf 53330676293649)) (node (lf 96114251527134608856825886) (lf 981883680853688372) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025195727) (lf 134702523695130) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260681) (lf 1044936278552674324) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9739988966106397196292) (lf 3408193) (lf 7305658338692754096160) (lf 9739988966106397196292)) (node (lf 127555161342116) (lf 1117018059967332363) (lf 127555161342116) (lf 127555161342116)) (node (lf 97926681115943859833552900) (lf 1008908577555447866) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108608413863) (lf 855765297221763080) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14027202705) (lf 3375481) (lf 7305703380186586021930) (lf 14027202705)) (node (lf 106114751783085) (lf 1026943867054456856) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448519) (lf 1117015860944044104) (lf 14027448519) (lf 14027448519)) (node (lf 140203773452463) (lf 936853181466918920) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10805797005) (lf 1026915279751708683) (lf 8560226109981379395658) (lf 10805797005)) (node (lf 136901614297269) (lf 8412670155297269645356) (lf 136901614297269) (lf 136901614297269)) (node (lf 1630359) (lf 1117018059967430756) (lf 1630359) (lf 1630359)) (node (lf 2105533) (lf 8781397853597086302220) (lf 2105533) (lf 2105533))) (node (node (lf 2886000675) (lf 116557292929096) (lf 2886000675) (lf 2886000675)) (node (lf 140200551833775) (lf 1035926877858742324) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332689952801) (lf 1103496268921569316) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293461) (lf 7305604289999667413014) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3326241) (lf 855785094336987158) (lf 1106053)) (node (lf 11611185315) (lf 125351037075467) (lf 11611185315) (lf 11611185315)) (node (lf 106115691323553) (lf 954863182198407222) (lf 106115691323553) (lf 106115691323553)) (node (lf 9445746397716005126304) (lf 1103503966308384816) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 774698310208405636) (lf 3457357) (lf 8560226086891635212320) (lf 774698310208405636)) (node (lf 3020251173) (lf 98960878764056) (lf 3020251173) (lf 3020251173)) (node (lf 1035941177349128326) (lf 105560633049152) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500755017) (lf 891797393312530440) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1220629) (lf 9060319243) (lf 8781695110963702595632) (lf 1220629)) (node (lf 6863008549520194945170) (lf 7084369473998944649260) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843385361) (lf 1117012562409111628) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023651) (lf 1071984262045827080) (lf 2023651) (lf 2023651))) (node (node (lf 1302559) (lf 98963563118603) (lf 1302559) (lf 1302559)) (node (lf 103916399583387) (lf 9372062976718496792620) (lf 103916399583387) (lf 103916399583387)) (node (lf 1558295504352788506) (lf 134705073340424) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1153061708850118878) (lf 8781541968785162420236) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1089541) (lf 3309867) (lf 8560226081394077073430) (lf 1089541)) (node (lf 8412526040113556504708) (lf 1144030862041055243) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 8265123229802647207990) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 1103509465208782916) (lf 6778560549) (lf 6778560549))) (node (node (lf 1433745) (lf 3539291) (lf 7674728330355460833316) (lf 1433745)) (node (lf 3288719399) (lf 1144016568389681176) (lf 3288719399) (lf 3288719399)) (node (lf 99739700883462732043010058) (lf 981890279399964736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15973761226) (lf 855774093314916360) (lf 15973761226) (lf 15973761226))) (node (node (lf 30238247673875) (lf 119852807421963) (lf 936859785516154954) (lf 30238247673875)) (node (lf 30239992635415) (lf 8486340038001930223660) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107586627) (lf 1008922872280514644) (lf 6107586627) (lf 6107586627)) (node (lf 8523800631) (lf 8781316788803793485836) (lf 8523800631) (lf 8523800631))) (node (node (lf 12819095707) (lf 100064618741814) (lf 12819095707) (lf 12819095707)) (node (lf 1581245) (lf 864790089602433076) (lf 1581245) (lf 1581245)) (node (lf 15101305045) (lf 1103503964429336596) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 8560009907512451268628) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221798021) (lf 3522871) (lf 936849887898239002) (lf 13221798021)) (node (lf 11879637157) (lf 1035951068658057312) (lf 11879637157) (lf 11879637157)) (node (lf 8338874188302428700867) (lf 864793387868880954) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 738667307118723080) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435957261) (lf 3309929) (lf 999900283486847014) (lf 5435957261)) (node (lf 12819226791) (lf 126450682920984) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 7516815432) (lf 1695823) (lf 1695823)) (node (lf 69826438291503) (lf 891809487940616200) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269787) (lf 837764092583575563) (lf 7674737355146901635140) (lf 1269787)) (node (lf 100617327796375) (lf 94565516771372) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916693) (lf 9371981937213971415130) (lf 14295916693) (lf 14295916693)) (node (lf 25233924200) (lf 8191048000041778364428) (lf 25233924200) (lf 25233924200))) (node (node (lf 87046201075363972919787536) (lf 954868683179196480) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691405487) (lf 1116991671688069172) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321375) (lf 134702523744288) (lf 15101321375) (lf 15101321375)) (node (lf 3195149) (lf 7674728321559367811092) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1138699) (lf 3547567) (lf 7231916398394055458848) (lf 1138699)) (node (lf 1400875) (lf 126451354222603) (lf 1400875) (lf 1400875)) (node (lf 116561454579844) (lf 1116994970222952506) (lf 116561454579844) (lf 116561454579844)) (node (lf 135805726941383) (lf 999880487445102600) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1812111379) (lf 3473785) (lf 891813892698193962) (lf 1812111379)) (node (lf 106114751766673) (lf 125351842578456) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972619) (lf 1117018059967332424) (lf 14966972619) (lf 14966972619)) (node (lf 62129856913489) (lf 909834881834975240) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12684845205) (lf 1116987274916986924) (lf 12684845205) (lf 12684845205)) (node (lf 12953526453) (lf 8265123224305089069100) (lf 12953526453) (lf 12953526453)) (node (lf 16577716423) (lf 1144040757645934694) (lf 16577716423) (lf 16577716423)) (node (lf 140753864720572) (lf 7453250294686092181516) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 12013838499) (lf 125353386082376) (lf 12013838499) (lf 12013838499)) (node (lf 9371810785588751548574) (lf 837769591081353270) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 193520556703776) (lf 1103478676869480486) (lf 193520556703776) (lf 193520556703776)) (node (lf 3277079) (lf 7010483406417541988374) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155653) (lf 3490073) (lf 8560009908611962896406) (lf 155653)) (node (lf 12013887651) (lf 9060614216) (lf 12013887651) (lf 12013887651)) (node (lf 35738356162593) (lf 837769593765707830) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321377) (lf 1103503965637296166) (lf 15101321377) (lf 15101321377))) (node (node (lf 1155211) (lf 3227975) (lf 936849888300892192) (lf 1155211)) (node (lf 11745468587) (lf 136348770959472) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 8412697184591615311930) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 747680004065902600) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5570224147) (lf 3416479) (lf 882806693846089776) (lf 5570224147)) (node (lf 3959857203) (lf 139646433361944) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125297862) (lf 136347495825480) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129454063665) (lf 909835981346619400) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14832378005) (lf 98965106786356) (lf 14832378005) (lf 14832378005)) (node (lf 1531963) (lf 8412724198492798189612) (lf 1531963) (lf 1531963)) (node (lf 1843413) (lf 134700240912392) (lf 1843413) (lf 1843413)) (node (lf 1720444884563509310) (lf 7674638245168773726220) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1138823) (lf 3309861) (lf 1044936278686892054) (lf 1138823)) (node (lf 125906229436579) (lf 136347495530507) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557105825) (lf 1144014369366540342) (lf 106115557105825) (lf 106115557105825)) (node (lf 1876195) (lf 134703463465030) (lf 1876195) (lf 1876195))) (node (node (lf 647185) (lf 3342673) (lf 7010528450110397169700) (lf 647185)) (node (lf 103915460059301) (lf 1116991671687872536) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535120453641) (lf 1026926274868248640) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960349040712) (lf 792721498568917000) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10182981044251920580612) (lf 98965106622488) (lf 891820490707484740) (lf 10182981044251920580612)) (node (lf 169328347742228) (lf 8264961094718503436332) (lf 169328347742228) (lf 169328347742228)) (node (lf 101553901350691461298454544) (lf 125351842578508) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1728691) (lf 6124985642184786214924) (lf 1728691) (lf 1728691))) (node (node (lf 2080595991) (lf 837769595577647158) (lf 2080595991) (lf 2080595991)) (node (lf 855787295844221098) (lf 8412535051706494795828) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245066907) (lf 134702523580428) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249067257) (lf 8781695091172493295628) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1409392645) (lf 3309873) (lf 6493992588950267789338) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 1035947770391609434) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5570617411) (lf 8412724203990356328502) (lf 5570617411) (lf 5570617411)) (node (lf 128108474179749) (lf 1103509465343000646) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1302663) (lf 3342687) (lf 8191291207615796346916) (lf 1302663)) (node (lf 7449468971) (lf 1144019866924613656) (lf 7449468971) (lf 7449468971)) (node (lf 14698504387) (lf 9371954901322555981888) (lf 14698504387) (lf 14698504387)) (node (lf 925797) (lf 882796790993436680) (lf 925797) (lf 925797))) (node (node (lf 10256632915856606773254) (lf 125351036649483) (lf 1071984267011932264) (lf 10256632915856606773254)) (node (lf 11437512780695877238806) (lf 864785691555921964) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794259) (lf 1035944470044786772) (lf 1794259) (lf 1794259)) (node (lf 16712130743) (lf 7674521151578461880332) (lf 16712130743) (lf 16712130743))) (node (node (lf 8191210140627843104918) (lf 954865381221548043) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356244535) (lf 9371810779537410097204) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701903) (lf 1103478675795738646) (lf 69825498701903) (lf 69825498701903)) (node (lf 3449251) (lf 7674593213570546450452) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 3522875) (lf 7453376403172240179226) (lf 319495)) (node (lf 15637880999) (lf 1144037459715145824) (lf 15637880999) (lf 15637880999)) (node (lf 46734412161093) (lf 9150449853951027707962) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777123) (lf 936825693675814920) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5436088337) (lf 3309935) (lf 7674728331454972461094) (lf 5436088337)) (node (lf 35737416605713) (lf 1026937269984591896) (lf 35737416605713) (lf 35737416605713)) (node (lf 5302214727) (lf 1117009263874179144) (lf 5302214727) (lf 5302214727)) (node (lf 13503584176538181550126) (lf 111063023042568) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14698143899) (lf 954857688062918700) (lf 8191291225207982391364) (lf 14698143899)) (node (lf 9076653869361651925158) (lf 1008900880974053420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 9150612004428334268512) (lf 1827027) (lf 1827027)) (node (lf 17249018089) (lf 6272631652368769122316) (lf 17249018089) (lf 17249018089))) (node (node (lf 15100813457) (lf 1035933476472012864) (lf 15100813457) (lf 15100813457)) (node (lf 140200686117047) (lf 9371927873127721943092) (lf 140200686117047) (lf 140200686117047)) (node (lf 14967070879) (lf 1103509462792863776) (lf 14967070879) (lf 14967070879)) (node (lf 3211535) (lf 8560181044298291658772) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155659) (lf 3277083) (lf 828753600967917590) (lf 155659)) (node (lf 29140078338083) (lf 139647037456456) (lf 29140078338083) (lf 29140078338083)) (node (lf 1441187619047604256) (lf 864791189114060854) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101305041) (lf 1103490771766001706) (lf 15101305041) (lf 15101305041))) (node (node (lf 1155085) (lf 3424585) (lf 7305793446681575456800) (lf 1155085)) (node (lf 12550791339) (lf 94563100622872) (lf 12550791339) (lf 12550791339)) (node (lf 98531217785703672605851654) (lf 9371972912422530613306) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 882787994900283400) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161191059) (lf 3441023) (lf 7674728336952530599984) (lf 14161191059)) (node (lf 12148170915) (lf 810742496027377708) (lf 12148170915) (lf 12148170915)) (node (lf 62127843434569) (lf 1026937269984591948) (lf 62127843434569) (lf 62127843434569)) (node (lf 811059) (lf 1071965570347876360) (lf 811059) (lf 811059))) (node (node (lf 14832279693) (lf 98965375254580) (lf 14832279693) (lf 14832279693)) (node (lf 1414164371814563866) (lf 9150611975841031946284) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16644833492) (lf 134701985955848) (lf 16644833492) (lf 16644833492)) (node (lf 141304358887647) (lf 936849886958714892) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1204363) (lf 3260711) (lf 7674728322658879438870) (lf 1204363)) (node (lf 12148056197) (lf 1008922873824018516) (lf 12148056197) (lf 12148056197)) (node (lf 141300197630113) (lf 1026920777310109750) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007363) (lf 134706147819630) (lf 15504007363) (lf 15504007363))) (node (node (lf 385055) (lf 3473749) (lf 8781415881189735350308) (lf 385055)) (node (lf 846773498580123812) (lf 1026920777309929496) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 57729259970569) (lf 8412670166292385923136) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016103) (lf 891800691847462920) (lf 16712016103) (lf 16712016103))) (node (node (lf 117110136283283) (lf 105562176487448) (lf 1044942878038360132) (lf 117110136283283)) (node (lf 103916265447573) (lf 9371765739143089799212) (lf 103916265447573) (lf 103916265447573)) (node (lf 123159329751184) (lf 1117019159478976588) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007253) (lf 7010429357724455305228) (lf 2007253) (lf 2007253))) (node (node (lf 6375596055) (lf 954863185621057590) (lf 6375596055) (lf 6375596055)) (node (lf 855786745484361882) (lf 7084387492795500675124) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253867162) (lf 1103509461450686476) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 17249018049) (lf 8559964871516177481748) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630683653) (lf 3473717) (lf 7010528444612839030810) (lf 4630683653)) (node (lf 11745419427) (lf 1144034160575987719) (lf 11745419427) (lf 11745419427)) (node (lf 14161584323) (lf 1026920778115612726) (lf 14161584323) (lf 14161584323)) (node (lf 1099005867796758692) (lf 1103509466014089296) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1695903) (lf 3490145) (lf 828759099599880230) (lf 1695903)) (node (lf 11879702699) (lf 125351037042712) (lf 11879702699) (lf 11879702699)) (node (lf 44535388921869) (lf 9371972915721065496640) (lf 44535388921869) (lf 44535388921869)) (node (lf 827437) (lf 1071947978161569800) (lf 827437) (lf 827437))) (node (node (lf 18143619768341) (lf 136348502523928) (lf 7453376422963449479230) (lf 18143619768341)) (node (lf 101717107957911) (lf 8486367059599694495788) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569875) (lf 8412724223781565628506) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 6493947545257412608012) (lf 2023655) (lf 2023655))) (node (node (lf 35736342700049) (lf 102262098051083) (lf 35736342700049) (lf 35736342700049)) (node (lf 34638576148527) (lf 1116991671688036404) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913288357932668928030) (lf 1103496267982045206) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178761) (lf 882806691967041556) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1630343) (lf 3326271) (lf 7305649331493499338784) (lf 1630343)) (node (lf 15637881009) (lf 125351842578443) (lf 15637881009) (lf 15637881009)) (node (lf 55531042021381) (lf 1144016568389795898) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407277777095) (lf 747678904554258440) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14026940557) (lf 3391859) (lf 8560181054193896308774) (lf 14026940557)) (node (lf 11216124835161333678096) (lf 1035947767908483096) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449731143) (lf 1026943867054456904) (lf 7449731143) (lf 7449731143)) (node (lf 17114718415) (lf 130854232637448) (lf 17114718415) (lf 17114718415))) (node (node (lf 120409073868947) (lf 1008900883591462956) (lf 8191291226307494019142) (lf 120409073868947)) (node (lf 9076653868811560468630) (lf 1116987273641558060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023647) (lf 1035953266137808996) (lf 2023647) (lf 2023647)) (node (lf 9445854497302812360888) (lf 7305658327697637818380) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1335331) (lf 1144019866924613643) (lf 1335331) (lf 1335331)) (node (lf 140200551866551) (lf 1026919678603984948) (lf 140200551866551) (lf 140200551866551)) (node (lf 17114587295) (lf 1103486373316771876) (lf 17114587295) (lf 17114587295)) (node (lf 3326223) (lf 8781587009179482718228) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548883) (lf 3211553) (lf 7305676347593705472022) (lf 548883)) (node (lf 10773132750418740527108) (lf 123154362794060) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115691389105) (lf 9150449851752004452406) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101206689) (lf 1103489672657010736) (lf 15101206689) (lf 15101206689))) (node (node (lf 95117487743109) (lf 3195211) (lf 7674737335355692335136) (lf 95117487743109)) (node (lf 26941055131685) (lf 94565516541976) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893165251) (lf 9372062984415078187066) (lf 13893165251) (lf 13893165251)) (node (lf 57731273498697) (lf 1044917583901540360) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12013756563) (lf 100064618266635) (lf 8191246178216592326704) (lf 12013756563)) (node (lf 12282388627) (lf 810742498443296812) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192781) (lf 1144030862041055308) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007267) (lf 1044949469739221000) (lf 2007267) (lf 2007267))) (node (node (lf 990895282853200012) (lf 1008905281637974068) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 105016045559979) (lf 9371981911925203976236) (lf 105016045559979) (lf 105016045559979)) (node (lf 1558297154224275530) (lf 134703462531080) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140204310388927) (lf 7453376395475658784780) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597587) (lf 3195179) (lf 8191246163922941165590) (lf 1597587)) (node (lf 125906229502117) (lf 116557293158484) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602264933595480224) (lf 8486457137089800208438) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1876069) (lf 1103490773510832196) (lf 1876069) (lf 1876069))) (node (node (lf 1187979) (lf 3391835) (lf 1044936279626416164) (lf 1187979)) (node (lf 846773498580074636) (lf 102259682131992) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12101532530700077023240) (lf 8265123235300205346880) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040878251) (lf 765702099425329160) (lf 16040878251) (lf 16040878251))) (node (node (lf 117110136283269) (lf 116557292929048) (lf 999907981276201030) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 7822257251347178405932) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107603027) (lf 8412697198885266473044) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 7674512144379207122956) (lf 8121147495) (lf 8121147495))) (node (node (lf 12819112095) (lf 1026920777309929483) (lf 12819112095) (lf 12819112095)) (node (lf 1548475) (lf 837768494254080052) (lf 1548475) (lf 1548475)) (node (lf 15101305051) (lf 1103489670777962516) (lf 15101305051) (lf 15101305051)) (node (lf 3187075) (lf 7305631310497920057364) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3408183) (lf 7674638252865355120666) (lf 13221601413)) (node (lf 15503581351) (lf 1026943869403299936) (lf 15503581351) (lf 15503581351)) (node (lf 15235342531) (lf 1116992771199991862) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 675616911396012040) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1140957193) (lf 3424615) (lf 891813892429758502) (lf 1140957193)) (node (lf 11745452199) (lf 119852807847960) (lf 11745452199) (lf 11745452199)) (node (lf 44535388872717) (lf 9372062987713613070400) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856897071) (lf 936842186350477320) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1261025489527685140) (lf 810742500255236140) (lf 8560226103384309628990) (lf 1261025489527685140)) (node (lf 135802102669479) (lf 954857684640268332) (lf 135802102669479) (lf 135802102669479)) (node (lf 1531270608053633044) (lf 1026940569324912730) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 206716307161192) (lf 7305604284502109274124) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10625612834976808763408) (lf 105557948629003) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 96114251527134608588390430) (lf 1008905279020564532) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202833862875) (lf 1103472079396962336) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293449) (lf 7305766418486741418004) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760533807327459983364) (lf 3440961) (lf 7674593220167616217120) (lf 79791760533807327459983364)) (node (lf 127555698213028) (lf 1117018061242564708) (lf 127555698213028) (lf 127555698213028)) (node (lf 125908377182403) (lf 1026922976333365306) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526599) (lf 882786895388639240) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 936845490254913676) (lf 3408249) (lf 7453277332776530870314) (lf 936845490254913676)) (node (lf 12953460911) (lf 123152819290136) (lf 12953460911) (lf 12953460911)) (node (lf 14966989007) (lf 1144037459110920264) (lf 14966989007) (lf 14966989007)) (node (lf 1144045712428351662) (lf 999903577189629960) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12684894363) (lf 1026915282369413164) (lf 8560289163674697580624) (lf 12684894363)) (node (lf 12953526455) (lf 954857686519414828) (lf 12953526455) (lf 12953526455)) (node (lf 2023575) (lf 1144039658134306916) (lf 2023575) (lf 2023575)) (node (lf 2007261) (lf 6494019602851450667020) (lf 2007261) (lf 2007261))) (node (node (lf 3422871587) (lf 119855827861576) (lf 3422871587) (lf 3422871587)) (node (lf 140200551833759) (lf 9150620987438333214772) (lf 140200551833759) (lf 140200551833759)) (node (lf 193520556818512) (lf 1103503965503078436) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162391) (lf 7674539171474529533974) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 882806692101259286) (lf 1138821)) (node (lf 12148056227) (lf 126450682920971) (lf 12148056227) (lf 12148056227)) (node (lf 141300197744817) (lf 981884780365283382) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859683) (lf 1103509463866605616) (lf 1859683) (lf 1859683))) (node (node (lf 139275) (lf 3178833) (lf 6272640672762163413028) (lf 139275)) (node (lf 26941055082509) (lf 98961147199512) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453701) (lf 1116998268757803072) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642341) (lf 936833390257324040) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 46732801122323) (lf 123154362793995) (lf 882809992917844030) (lf 46732801122323)) (node (lf 1482805) (lf 819749695013699628) (lf 1482805) (lf 1482805)) (node (lf 62128917192721) (lf 1026943867054456908) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023635) (lf 5534689831825006821388) (lf 2023635) (lf 2023635))) (node (node (lf 2214846491) (lf 1116991672695062580) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276715) (lf 6863008549512073887796) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765570287405265141786) (lf 134705744510984) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1153061708850118846) (lf 7674755338759085572108) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 872488965) (lf 3178801) (lf 8560289131788860375062) (lf 872488965)) (node (lf 1368103) (lf 1008926169741606919) (lf 1368103) (lf 1368103)) (node (lf 4765294659) (lf 8412697182392592056374) (lf 4765294659) (lf 4765294659)) (node (lf 13134550210374361710628) (lf 1103512763743715396) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1695889) (lf 3162463) (lf 7453376408669798318116) (lf 1695889)) (node (lf 4228259887) (lf 981890277923356696) (lf 4228259887) (lf 4228259887)) (node (lf 12175202411205714526218) (lf 9371927879724791709760) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15973761194) (lf 882795691481792520) (lf 15973761194) (lf 15973761194))) (node (node (lf 30238650343447) (lf 123154362794008) (lf 1044946176573243466) (lf 30238650343447)) (node (lf 34638307581975) (lf 837764096207568940) (lf 34638307581975) (lf 34638307581975)) (node (lf 1745107) (lf 8486529211176512684116) (lf 1745107) (lf 1745107)) (node (lf 7986798647) (lf 5682272791614206427148) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966579355) (lf 100063074762763) (lf 14966579355) (lf 14966579355)) (node (lf 12685058221) (lf 8043645206227906461748) (lf 12685058221) (lf 12685058221)) (node (lf 1843421) (lf 1103509461987557396) (lf 1843421) (lf 1843421)) (node (lf 3293443) (lf 7305649324896429572116) (lf 3293443) (lf 3293443)))) (node (node (node (lf 882795696851353733) (lf 3359035) (lf 7674701303260138422298) (lf 882795696851353733)) (node (lf 12416508069) (lf 123154362925152) (lf 12416508069) (lf 12416508069)) (node (lf 1613893) (lf 864793388137316410) (lf 1613893) (lf 1613893)) (node (lf 65427854647335) (lf 765688905285599240) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 2214731785) (lf 3162479) (lf 1044936279760633894) (lf 2214731785)) (node (lf 16040452263) (lf 7516815384) (lf 16040452263) (lf 16040452263)) (node (lf 5436465227) (lf 136347495530568) (lf 5436465227) (lf 5436465227)) (node (lf 13503584177088541540398) (lf 936845484885409800) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 10404224882845061103626) (lf 837764098019508268) (lf 8191246189211708604484) (lf 10404224882845061103626)) (node (lf 105015642742935) (lf 1116987273641525292) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804037) (lf 1117012562409291866) (lf 14832804037) (lf 14832804037)) (node (lf 141303956300009) (lf 8559982881516640485388) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12953329823) (lf 981890281211904064) (lf 12953329823) (lf 12953329823)) (node (lf 106115691405471) (lf 1144013269854945332) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202833862863) (lf 1103489671583268896) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244301) (lf 8191237155624174780436) (lf 3244301) (lf 3244301)))) (node (node (node (lf 106507) (lf 3195205) (lf 7305703374689027883040) (lf 106507)) (node (lf 90067113590792198824411146) (lf 126453166243942) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 125357547602052) (lf 1144016568389828666) (lf 125357547602052) (lf 125357547602052)) (node (lf 135805726941351) (lf 1044916484389896200) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3422724115) (lf 3506553) (lf 7453376411968333201450) (lf 3422724115)) (node (lf 12953460881) (lf 1117018059967332376) (lf 12953460881) (lf 12953460881)) (node (lf 16040714443) (lf 1144039658134208584) (lf 16040714443) (lf 16040714443)) (node (lf 62129856913457) (lf 936856480001851400) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12684845197) (lf 819754091852234763) (lf 12684845197) (lf 12684845197)) (node (lf 136902151184565) (lf 8412697176895033917484) (lf 136902151184565) (lf 136902151184565)) (node (lf 14966907031) (lf 9372063008604333998182) (lf 14966907031) (lf 14966907031)) (node (lf 2089087) (lf 8560054939110678544396) (lf 2089087) (lf 2089087))) (node (node (lf 15235063971) (lf 125353654517832) (lf 15235063971) (lf 15235063971)) (node (lf 9371810785588751483038) (lf 837769591349788726) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101321437) (lf 134702523793446) (lf 15101321437) (lf 15101321437)) (node (lf 3293463) (lf 7231844335302459260950) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 286725) (lf 3522841) (lf 6272631657866327261206) (lf 286725)) (node (lf 15235113123) (lf 7516782603) (lf 15235113123) (lf 15235113123)) (node (lf 175926223028272) (lf 9150422830154240180278) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490641) (lf 1103509463195516966) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1269899) (lf 3260743) (lf 999900283084193824) (lf 1269899)) (node (lf 102815948431523) (lf 139646433361931) (lf 102815948431523) (lf 102815948431523)) (node (lf 56629748359235) (lf 981886980865081402) (lf 56629748359235) (lf 56629748359235)) (node (lf 8781695141208057757862) (lf 792716001010696200) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10134659219) (lf 3359103) (lf 891813893100847152) (lf 10134659219)) (node (lf 3959873587) (lf 1144050653250650136) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 139646433361992) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 936857579513495560) (lf 974931) (lf 974931))) (node (node (lf 12684894349) (lf 98960878764043) (lf 12684894349) (lf 12684894349)) (node (lf 34638576050203) (lf 1008900882047959084) (lf 34638576050203) (lf 34638576050203)) (node (lf 2040021) (lf 134700912082952) (lf 2040021) (lf 2040021)) (node (lf 1720444884026638398) (lf 882806691430170636) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1204359) (lf 3162407) (lf 7305766419586253045782) (lf 1204359)) (node (lf 12148121765) (lf 136348770959436) (lf 12148121765) (lf 12148121765)) (node (lf 106115288670369) (lf 954863182198439990) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789635) (lf 134704134553680) (lf 15369789635) (lf 15369789635))) (node (node (lf 253963) (lf 3375445) (lf 7305676355290286866468) (lf 253963)) (node (lf 95119232770189) (lf 837769590141796376) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259986953) (lf 105560633081920) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860044872) (lf 101165807435784) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10182981059645083369476) (lf 100064618266648) (lf 909834889216999492) (lf 10182981059645083369476)) (node (lf 101716973740197) (lf 8486322023603420708908) (lf 101716973740197) (lf 101716973740197)) (node (lf 15034097870) (lf 1117018059967332428) (lf 15034097870) (lf 15034097870)) (node (lf 1108019663920054450) (lf 6272559594774731063308) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 4228112411) (lf 864791193073483830) (lf 4228112411) (lf 4228112411)) (node (lf 855787295844221082) (lf 8486322028001467220020) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245001371) (lf 1103489670241091596) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249067233) (lf 828744804740546580) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2483134469) (lf 3375413) (lf 6272640667264605274138) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 119854284357643) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6644359235) (lf 1008906379606097974) (lf 6644359235) (lf 6644359235)) (node (lf 1099005867797004484) (lf 1103512763877933126) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1433735) (lf 3375457) (lf 8560226089090658467876) (lf 1433735)) (node (lf 4228243495) (lf 5100863512) (lf 4228243495) (lf 4228243495)) (node (lf 981897982089117834) (lf 8486529200181396406336) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 925773) (lf 891803990382395400) (lf 925773) (lf 925773))) (node (node (lf 12282159251) (lf 126452897726488) (lf 7305793463174249873470) (lf 12282159251)) (node (lf 93696104730988573316399126) (lf 7822284272944942678060) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728707) (lf 9150621005030519259220) (lf 1728707) (lf 1728707)) (node (lf 17114783975) (lf 5903651734897633214476) (lf 17114783975) (lf 17114783975))) (node (node (lf 1318945) (lf 954865384912748602) (lf 1318945) (lf 1318945)) (node (lf 69823350956091) (lf 98961147363380) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701855) (lf 134702523662358) (lf 69825498701855) (lf 69825498701855)) (node (lf 3514795) (lf 7305676346494193844244) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 3244351) (lf 7674755346455666966554) (lf 581639)) (node (lf 12416589989) (lf 1144037459110920203) (lf 12416589989) (lf 12416589989)) (node (lf 55530505183301) (lf 1035930175722291258) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608643271) (lf 675621309442588680) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5436219409) (lf 3342703) (lf 8191237165519779430438) (lf 5436219409)) (node (lf 62126769446957) (lf 116555749425176) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989323) (lf 1035947767908483144) (lf 6375989323) (lf 6375989323)) (node (lf 17114718439) (lf 114361557975048) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550627475) (lf 954857684640038923) (lf 8560226106682844512324) (lf 12550627475)) (node (lf 9076653869361651925142) (lf 1026915279751970860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728711) (lf 1035951067114553440) (lf 1728711) (lf 1728711)) (node (lf 141303956185273) (lf 7010501415318493364236) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15101075617) (lf 105560632983559) (lf 15101075617) (lf 15101075617)) (node (lf 140200686117039) (lf 8486511179185817124916) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202699612367) (lf 1103473179177041956) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244303) (lf 7674755343157132083220) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286731) (lf 3293467) (lf 7305658333195195957270) (lf 286731)) (node (lf 29140078338053) (lf 116557292929100) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926222913568) (lf 7822284278442500816950) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101304993) (lf 1103503965905731626) (lf 15101304993) (lf 15101304993))) (node (node (lf 9887652990688889487364) (lf 3457353) (lf 7674728328156437577760) (lf 9887652990688889487364)) (node (lf 12550758563) (lf 954857684640038936) (lf 12550758563) (lf 12550758563)) (node (lf 12027736542807803314182) (lf 1035930176393625658) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 891795194289242120) (lf 1908841) (lf 1908841))) (node (node (lf 10403111059) (lf 3506559) (lf 8191237171017337569328) (lf 10403111059)) (node (lf 12148170899) (lf 7822230229749414133804) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192783) (lf 1035944469373550668) (lf 62128917192783) (lf 62128917192783)) (node (lf 679987) (lf 936859778536783880) (lf 679987) (lf 679987))) (node (node (lf 846764701211852940) (lf 954862086109429812) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1414162721943142426) (lf 9371972904725949218860) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1794139) (lf 16443179016) (lf 1794139) (lf 1794139)) (node (lf 141304358887615) (lf 1044936278015803404) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335435) (lf 3309863) (lf 8191237156723686408214) (lf 1335435)) (node (lf 15369412773) (lf 1026937272333533268) (lf 15369412773) (lf 15369412773)) (node (lf 7121298999747529801888) (lf 100063074943030) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504007331) (lf 1103489673596534846) (lf 15504007331) (lf 15504007331))) (node (node (lf 647199) (lf 3490133) (lf 7010555471708161441828) (lf 647199)) (node (lf 792728653582860428) (lf 100063074762776) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 57729796874249) (lf 954868681635692608) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016101) (lf 936836688792256520) (lf 16712016101) (lf 16712016101))) (node (node (lf 12147925125) (lf 9060286488) (lf 1071964475802632260) (lf 12147925125)) (node (lf 101716973625493) (lf 7084387488397454164012) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329751184) (lf 136347495825484) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007221) (lf 7231790286609372577804) (lf 2007221) (lf 2007221))) (node (node (lf 6375858207) (lf 954863182198259723) (lf 6375858207) (lf 6375858207)) (node (lf 12953559227) (lf 837768491569725492) (lf 12953559227) (lf 12953559227)) (node (lf 999920078253801626) (lf 1103512759985618956) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17248821441) (lf 7305604288900155785236) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630814725) (lf 3506485) (lf 7674611231267590848538) (lf 4630814725)) (node (lf 12282290339) (lf 1144034161180262490) (lf 12282290339) (lf 12282290339)) (node (lf 15235326147) (lf 9371972910223507357750) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 1103509466953613406) (lf 1892455) (lf 1892455))) (node (node (lf 1695919) (lf 3514795) (lf 7305703377987562766374) (lf 1695919)) (node (lf 11879702695) (lf 126450682888216) (lf 11879702695) (lf 11879702695)) (node (lf 5167996997) (lf 1035933474928508992) (lf 5167996997) (lf 5167996997)) (node (lf 630829) (lf 792726996127137800) (lf 630829) (lf 630829))) (node (node (lf 13745439023113) (lf 136348770959384) (lf 7674737351848366751806) (lf 13745439023113)) (node (lf 105015777091751) (lf 864785693971841068) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 8486511200076538052698) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 828747003226963980) (lf 16577781943) (lf 16577781943))) (node (node (lf 53328528744465) (lf 1116994971498381370) (lf 53328528744465) (lf 53328528744465)) (node (lf 69823216705591) (lf 1144013269854912564) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357382577569822) (lf 1103503964563554326) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211529) (lf 891813891221798932) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40133852209157) (lf 3350935) (lf 828753601639006240) (lf 40133852209157)) (node (lf 101166882275492) (lf 125353654616164) (lf 101166882275492) (lf 101166882275492)) (node (lf 97926090784102505085681668) (lf 954865381221695546) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 792714901499052040) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879587985) (lf 3424627) (lf 8560226090190170095654) (lf 11879587985)) (node (lf 11216124835161333661712) (lf 119854284357656) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 7449862223) (lf 1035951066443415624) (lf 7449862223) (lf 7449862223)) (node (lf 17114718383) (lf 882809985133166600) (lf 17114718383) (lf 17114718383))) (node (node (lf 8043618172539877081226) (lf 1008900883859898412) (lf 8560226107782356140102) (lf 8043618172539877081226)) (node (lf 106115288719541) (lf 1144008871808434220) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826967) (lf 9150621013826612281444) (lf 1826967) (lf 1826967)) (node (lf 2105589) (lf 7453232280287582666764) (lf 2105589) (lf 2105589))) (node (node (lf 2617548835) (lf 9060319304) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866543) (lf 9150611980239078457396) (lf 140200551866543) (lf 140200551866543)) (node (lf 9371954918371161129118) (lf 1103489671851704356) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195157) (lf 8781695095570539806740) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548899) (lf 3244321) (lf 7305703369191469744150) (lf 548899)) (node (lf 10773348923200854310916) (lf 123151745384459) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691389089) (lf 9371810780636921724982) (lf 106115691389089) (lf 106115691389089)) (node (lf 17248821409) (lf 1103490772168654896) (lf 17248821409) (lf 17248821409))) (node (node (lf 11611021453) (lf 3244363) (lf 8560181050895361425440) (lf 11611021453)) (node (lf 26941055131661) (lf 1116987273641295896) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503777987) (lf 105558217130048) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642343) (lf 101165404733448) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161240211) (lf 105562176487435) (lf 8560181059691454447664) (lf 14161240211)) (node (lf 12550824099) (lf 9371756731943835041836) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192777) (lf 1026940568519524428) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007251) (lf 1071971067906097160) (lf 2007251) (lf 2007251))) (node (node (lf 990895282450497676) (lf 1026919677798285323) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105016045559963) (lf 1116987273641852972) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558297154224275482) (lf 134703730999304) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 140204310257855) (lf 7674737324360576057356) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597603) (lf 3244331) (lf 8560181045397803286550) (lf 1597603)) (node (lf 125905692565637) (lf 116555749425163) (lf 125905692565637) (lf 125905692565637)) (node (lf 9445602264933327044768) (lf 954863184077553718) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6778806309) (lf 1103496271069052996) (lf 6778806309) (lf 6778806309))) (node (node (lf 1187975) (lf 3440987) (lf 7305766427282834440228) (lf 1187975)) (node (lf 1433647) (lf 1026922976333217816) (lf 1433647) (lf 1433647)) (node (lf 12101532530700077006856) (lf 8412697187890150195264) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040681643) (lf 792723697592205320) (lf 16040681643) (lf 16040681643))) (node (node (lf 954862087049461892) (lf 119852807421959) (lf 1044943977549987910) (lf 954862087049461892)) (node (lf 9002857885867424645268) (lf 8043618180232095678508) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933443) (lf 981901274516242516) (lf 5704933443) (lf 5704933443)) (node (lf 8121147447) (lf 8191020978444014092300) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966595743) (lf 1026920779927552054) (lf 14966595743) (lf 14966595743)) (node (lf 12953559221) (lf 9371783757939645825076) (lf 12953559221) (lf 12953559221)) (node (lf 14832853205) (lf 1103490770289606676) (lf 14832853205) (lf 14832853205)) (node (lf 3195139) (lf 7674566191972782178324) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 882806692369694746) (lf 11074183301)) (node (lf 15503646887) (lf 1026943867054456843) (lf 15503646887) (lf 15503646887)) (node (lf 14161633475) (lf 1144014369366868022) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365607) (lf 693631310173929480) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 2214731789) (lf 3457383) (lf 909828290939273254) (lf 2214731789)) (node (lf 12819226795) (lf 123151745384472) (lf 12819226795) (lf 12819226795)) (node (lf 5436448781) (lf 119852807848008) (lf 5436448781) (lf 5436448781)) (node (lf 69826572574767) (lf 101166881308680) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1261021641035644936) (lf 819749693805658123) (lf 8781587032269226901566) (lf 1261021641035644936)) (node (lf 105015642841255) (lf 1026915279751938092) (lf 105015642841255) (lf 105015642841255)) (node (lf 186922681532436) (lf 9371972930014716657754) (lf 186922681532436) (lf 186922681532436)) (node (lf 206716307161192) (lf 7453178237092054122508) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10625756950164884619280) (lf 105562176585792) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 96114251522628260181950494) (lf 1026919677798481972) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025195679) (lf 1103473178908606496) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326217) (lf 7674701299961603538964) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205138888510980100) (lf 3506497) (lf 7305676353091263610912) (lf 9740205138888510980100)) (node (lf 127555698294950) (lf 1144039658134208523) (lf 127555698294950) (lf 127555698294950)) (node (lf 125908377182341) (lf 1035930175722324026) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526567) (lf 891794094777597960) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1204243) (lf 3424633) (lf 8560081977201117233194) (lf 1204243)) (node (lf 12953460909) (lf 1144037459110920216) (lf 12953460909) (lf 12953460909)) (node (lf 16040730831) (lf 1035953265466703944) (lf 16040730831) (lf 16040730831)) (node (lf 7584211025) (lf 1044939574134423560) (lf 7584211025) (lf 7584211025))) (node (node (lf 14832378011) (lf 94565516541963) (lf 14832378011) (lf 14832378011)) (node (lf 136902151184567) (lf 9150539918246993887276) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967005383) (lf 9372063007504822370404) (lf 14967005383) (lf 14967005383)) (node (lf 2007229) (lf 7010528436916257636364) (lf 2007229) (lf 2007229))) (node (node (lf 11208532131) (lf 119852807815179) (lf 11208532131) (lf 11208532131)) (node (lf 7084410014100092207262) (lf 1116991671688364084) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 193520556818464) (lf 1103509463061299236) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211543) (lf 6125039690877872898070) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 891813891356016662) (lf 1204357)) (node (lf 15369281699) (lf 9060614220) (lf 15369281699) (lf 15369281699)) (node (lf 141300197744801) (lf 1008906378532159542) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913040483) (lf 1103512762401538096) (lf 6913040483) (lf 6913040483))) (node (node (lf 139271) (lf 3211601) (lf 828753601907441700) (lf 139271)) (node (lf 3288703013) (lf 1026919677798285336) (lf 3288703013) (lf 3288703013)) (node (lf 57729259987013) (lf 1144019866924679232) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454227529) (lf 1044919782924828680) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 46730922074117) (lf 126452897726475) (lf 891817192172601406) (lf 46730922074117)) (node (lf 169328347856932) (lf 819749695282135084) (lf 169328347856932) (lf 169328347856932)) (node (lf 101553310987325458780586000) (lf 123152819290188) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 5682263784414951669772) (lf 2023603) (lf 2023603))) (node (node (lf 2214846487) (lf 1116991672963498036) (lf 2214846487) (lf 2214846487)) (node (lf 105015911276699) (lf 7084369478396991160372) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350171) (lf 134706147213320) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153061708849987774) (lf 8191264172823892541452) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 8781695096670051434518) (lf 1409359877)) (node (lf 56628540137507) (lf 1008926169741606923) (lf 56628540137507) (lf 56628540137507)) (node (lf 5033730115) (lf 8486484158687564480566) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425541) (lf 1103492972668338246) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1302667) (lf 3244383) (lf 7674737337554715590692) (lf 1302667)) (node (lf 7449485359) (lf 1008911876090232856) (lf 7449485359) (lf 7449485359)) (node (lf 12175256455500754599946) (lf 8412724209487914467392) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15973564586) (lf 891802890870751240) (lf 15973564586) (lf 15973564586))) (node (node (lf 84022336846697872777953286) (lf 123151744958475) (lf 999913478834339920) (lf 84022336846697872777953286)) (node (lf 65424633159703) (lf 9150422824656682041388) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698586323) (lf 1026937270790029396) (lf 14698586323) (lf 14698586323)) (node (lf 17114800375) (lf 6272568601973985820684) (lf 17114800375) (lf 17114800375))) (node (node (lf 12819095703) (lf 1116992772475125814) (lf 12819095703) (lf 12819095703)) (node (lf 1548469) (lf 8412580087702768582708) (lf 1548469) (lf 1548469)) (node (lf 1810645) (lf 1103469879702585366) (lf 1810645) (lf 1810645)) (node (lf 3318163) (lf 7674584206371291693076) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3391803) (lf 7305793443383040573466) (lf 1105927)) (node (lf 15637733541) (lf 123152819290123) (lf 15637733541) (lf 15637733541)) (node (lf 42336097181763) (lf 7822284280641524072506) (lf 42336097181763) (lf 42336097181763)) (node (lf 108203214782563847118798918) (lf 792710503452475400) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473609) (lf 3244399) (lf 1071957877524906022) (lf 3288473609)) (node (lf 16040583343) (lf 136347495530520) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 139646433067080) (lf 5436465223) (lf 5436465223)) (node (lf 13503521126143398363182) (lf 104465953177608) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10404368998033136959498) (lf 94567060308012) (lf 8560181070686570725444) (lf 10404368998033136959498)) (node (lf 135802505322663) (lf 1144008871808401452) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832803989) (lf 1144034160576168026) (lf 14832803989) (lf 14832803989)) (node (lf 141303956299961) (lf 8781343810401557757964) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 15100813471) (lf 1008911878707740736) (lf 15100813471) (lf 15100813471)) (node (lf 140200686117051) (lf 8412670159695316156468) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202833862815) (lf 1103490771094913056) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293453) (lf 7453376399873705295892) (lf 3293453) (lf 3293453)))) (node (node (node (lf 221195) (lf 3342661) (lf 855785095008075808) (lf 221195)) (node (lf 10994466657705893576714) (lf 1117019160485757030) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1026937276495052932) (lf 8412670162993851039802) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143297191) (lf 1071938082556772360) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5570207763) (lf 3539321) (lf 7674737340853250474026) (lf 5570207763)) (node (lf 864788446912544912) (lf 1144039658134208536) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966972615) (lf 126451354222664) (lf 14966972615) (lf 14966972615)) (node (lf 62129856716849) (lf 999906875724562440) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14832328845) (lf 837768490630152203) (lf 14832328845) (lf 14832328845)) (node (lf 16711622837) (lf 8486484153190006341676) (lf 16711622837) (lf 16711622837)) (node (lf 16577716375) (lf 1144050653250650224) (lf 16577716375) (lf 16577716375)) (node (lf 69826438225983) (lf 8781415867995595816972) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11476983971) (lf 126452897726536) (lf 11476983971) (lf 11476983971)) (node (lf 9371810785588483047582) (lf 7822257256844736544822) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025212113) (lf 1103489671985922086) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326231) (lf 7305631311597431685142) (lf 3326231) (lf 3326231)))))))
set_option maxRecDepth 524288 in
private def p40014 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3423f8c8e30fe14bce25292f18dfe1482977c40503a94bb60409244a5d722043e652e99012220a94bd29703b54b9e22184bea487490c05952e585824862971c0f311094b86441889592062252442c089059a03423f1c06101661f8c48087cd00ee001c48247e781661f8c3f3890111e21f3444280750012122a96dc0b30fc61f9c48088f10f9a221496d848aa5bf01ac16780d0a5bb12ac28f52d7834e01fc96b52db801201da96cc33d24494b5e08092d5867a4912969c03d01254b4606f84e5257d4b3626e806108864b32967c061259b129424652cb81be13ac32a92bea59322742905275858249d23f6c7ed01650f5e3bf83d6a58f02cc3f189010f9a01da962c5610b194b0e030815102814b0693888a0a57f129c3dcc0610f714a660a89298a57b1f8c0595213a4260bb2482d21b048923b648288ed0e211f7e04787df105d4aee30a852ea56b018495a52b9a4e2210295bc0dd00f3018403c52b5808201ca959c15101ba0aec91252b180c24842957c40505d94ab62f98524a44b018492788c3105e090c00980072449493e03087d50ffa493a921d243049121a64718868a5571fe44055231803202cc91887b69077230c41d52a9819e14ba953c1f905614a96083927a911721bc4454827904e02ca3f2c7e5016548ce1c380b324660572951d27303a94a8603080d5011e01d494fd2710fb909f6040827ca53b0f1c203529b9216217e482885ea533018406e819f03aa04fc94bc7f9102d20e647188388fc3229443787e08fbf230c3ef529591ee21d23dfc7bf11491ef646187bca41314d490447c78f8e22ba949c7330ead4a4648588b5920a22d247bc8f911ed1fae3f580b291532414454528f829a0c828dec305064120ce41991bd05d147be203885da3de2172946c25b06c94a2e8ff831ea5130c1418f528783761002942c85110f623fc8c1528390a221ec47f8758a5030c1c1e7838a920f24244839202a4ff13dc068527d8a0617ba93dc069037e0d440a5526b860a49aa93cc0b3246220d293bc901106549d60599243243120ae478882aa4e7205c938c8f10fa149860329260a4df05440ea524580c602cc9228144a4db20f4176526b863e476c1c5526992122172933c0cd080149968ff8756a4c720d441f82eaa4c300fc0395201a4021d5a3edc9030fb5485690a82eaa4ab020403281f324aa09fc414925f920620d2921d243105549760f38438a47f019492a48278fc624043ec47c381b20a7417547bf81661f0c3f647b5904e20bc3da87bf0f9a222491f525b8fce02ca3dcc0b30fc61f9c3da87b90f9a221491fd23f00ed49664788884a4af20bc4618888a4ab07cc12252538886124a928c0f10c2a07aa927c073000a04fa926c08f05d21f6c41fc903107d492e045924989e20342923d2450165490692080b28ff323c43fc52458ff2490e47887e6a4831fa48d8813e908b1efc422523f801212323fac9010fe948ae031922aa47b018c02080dd02a2484603980b324221f3291dc8e3101948869108826a473069409f52379202209a404c903101122064808880a46b02cc919c8092463240c3f2522f88360ff2916c81303ad48ae080922981661f9c3dc87f90281489e083814a8ff71fec471882ca44b04fc03992238fea488648087cca43f20543f7c9030fdd48763df882ea43720bc05987bf0fd505be043816ea43307cc121416f821e05ba90bc2e9242b02cc909c83d242324043f1520fa30e1d52906c08702dd4626399918887f7242c3c143f987f6032c1fc485b819a0ff23e4c7c910b5476e8ed885ca41708041018726a413154c45787590f8f1f1c47e47cb8e66480c3e58906a40f1cd434d8754a40b22bc18287c7109e0c82901c7330f09474e8e9885ca4030c848ffc8f51093241442451fb8e5e47ea3e2c8f70f8a21d420347cb8f9623cc3ac51fd85c2101a8fdc309066547e608d8320a3ef1c3c19051f58e661d628f9d1a9007147c60e885f6a3df1f2c43851ed9156154a8f5c8cd0f8e21dc20451e98e761e128f3c1d10811479643888539212214a8f1c5f523c322a448288c8a3bf0744549484b909610243e28874a3bb241c8edc909108d4766181832091df23bc38848ab91f222aa8ebc73f0f3920163e38804a3ab22e44678862914f229c459c9091165474e48488f2a3a31f1442b8342a39f23e442551cd87761dea8e5c2d7052147262fa853191ee23e446545278a4e02f429846478e56191a8e3c7a50ed9471639d83cb0681470e00f803508f50a960fc82a5052147061ef83a6a37f15f42bb81188c23114430851bd920220f28ddc3b3075546e63d491b787721dea8dac06d0e9a126a8d9c8872363238c3fd51af8936199c3388726a35b0ec41858330a357030c0648038a35307ec0fe8726a34f1dac2c651a58a06034245ec9011179468e30484f50a5d468607782fea33f147c44089011139186616986f48c23022c27c84c68c0f1864308877a8bff181c2ff877aa32b022c2259194a33b13cc8cdc06d0892126a8ccc4f30a5d465e0db860909ea17ba8cac4f1098d464e11c8225007146461e0877aa31f07fc14848d3920a234a8c6c67f22f1462e0868117032546263ab8783230f23cc8c2c909120d460e39b8758a30315042a18038a2ff1d648bec709063d45ee18383c5071145e60ff82d504b145de28985171a41) (ReplayFast.packedGroup 6 0x17842a285aaa7d71bec32886dea7d306e40a553e7880a068495153e583560cf409f53e38a8a16d42e885aaa7c3036c02484d50125498e14a81f124c54f7e0c293dd83064d0a3dec7bd04894f6e0d9841b03d54f660da81eaa6bf13d49af530f8c664c3a9ebc6750cf61c9a9eac72f0ef54f4e0c4818726854f462df877aa79f48fc1c393cda78620a29e5c2d105fd114e22a84530e4d4f26445848aa78f02041619232a78b0efc198521381020b0c1c39212a787497c1405221a44209129e0c6150a4d4efe98e847a884b10b4212877aa77b13cc24d53bb826e16fc0ca53b98a6a16529dbc1ef256a488412153b58e361db29d9c30906614ec63e693af89c2233a9d6c069037e0342210c4210ef54eae3a487a70bb21e7a9d4c03d0956135403a929f01214e9e0e0814aa74b0b4c17f53a3882a0fda916c7f524594e863128646a73f0aac17f539787fa0ffc1da9396a6a70b040f9808100ca496c3f5882b10764d4a9c4c82b271149e60349278a73b035401e8072a7371ea43ce5399870e069c0ae539786220eaa1eec3dd01a14e5616881c325f146960e191a4a5af07c413f92d7042d4e4e37a93918c561b029c7c43d09154e364378830a717016c23d5315837e01a498a538986724b929bec50326f94e1e1b083590e4d4e1615d86530dfa1b7a8d2c2df23494e0e31286c0a70318ac344537fa582147a939d27303ad4df63cc9364a6f70c141c45379a512476c1c4537789aa02429bac33907ed4dce7ca86551f414dc618f884910e6101a3ddc14123621eea95ec0e925794dbe20c877aa6db112423d536b8012122a9b4c7290ef54d9e467922ca593233c964536585be1bd29b1c03304754d86094821d00714d7e300852e8f231e443bd535d82824aac0af535b91861b8299fd33f07ed4d6636086250c6608ea9abc29301354d5619c9244a6a7090c140833926a30e141fb534f870a05729a6d1a904754d2e9388076a69314048cd53478c8a09da9a2c72f0e520e0a9a1c6170ef54d061fc83f70e924cfe16f879aa67b10f4246533b8e921e6a99cc1bf244d4cde28080d0a4c70ae4931827ea66b1e6416f83fea667191423f52398fea48e2998c38508060fda997c007265b49c4039532b833a00fc951532981da026a993c645264b112423f532381020a540f88832a643488c039531f90f2102298ec44f089a1c9a98dc1a9119d4c06039922324714bee16f878f07fd182e305877aa5e70fdc1fc82df25cf1e9c3a485d90f354b764298846a5af208441b52d3919a17d2968c2bb249b0364023829d24994b3e29a84650aa14b2e0a89238a57b181c29752b38ea20d921b5d30b03d50d8e1b1871f06d520ce15c8832a49b01f492647df80fa1f7a482c0651209490e0329242a35f01b48d752af81ce4bca956c08325a14a8615d92ca8f6b019c3da523d833e48f292ac0e125b9494e27092ac92130af4957490381064b9a480c2c725ad23e6273925291e301f495048ef833e4c02475c06d25f523a60cf92c291cf067c95948e589be4b3a471c07d25a52376160925480ef018403b407380c201ca03ac06100e9057603f815c84870194121409380fa024a13fc08104fd057e03f815e82c301fc0b0448f80ce123a246c0670919023e03e808e897b020c25e448b80ce122a249c067092512460338490848f0194123424b80ca092a124c0650491051603181448283018c0a0414380c6050a09fc063027d12ee04184ba812301f4048428181020a0225fc083097d236e47c88ee91ab23e446a488d91f2223242bc8f910ad200e47c880291b323c446c482191e22082467c90125791ece48087b29127240446e487b9202224a43cc87b10f1219643d886490a321ec428480790f6201a466c8cf119922e646788b8915f233c4574891919e224246bc8e911ad226e474889a911f23a4447471192121c42437c86f11cd231643788c4914b21bc452487f90de21fa461c8c311c9230646188da904b230c412487d91c6230240cc8e310311ede48187b6903f240c43e47c19206207a388c8eb0e2100663e080188f771eec00c47b78f6e00623d9c7b300314a8e06e806125454c661c381a705860f42972c06525c948e6080806324714c460ce9310a39702248e551c78e52471a152c0890549468e07891a2898f022c263409b810a026a324c72b0c910cd63978334a31b01ac8c6425980d60962148c0890521463e044918e893701b424d414b80d2052a326c72b0c99192e395864a8ac71cb42b143338e5e0cca19bc72f066d0cc639783308edb1ca43b651ad8e5e46b28bcc06b22f14c5e3d3877aa62b0b7c93f4833906609fa951d2a300e54c4e0d9922780d2489a988c07f01f60572987c63100714c363d8877a8fa31f44478884105d21b24176526181be49820c8c0690366052a0c7c1910ef2063a985c42b0ef520fe15e80e3080a0ba241ac83f10694c26013803509354c1e078852ea60b17bc41cc5450b61203641c880ca60703c42955219a49e21ae461886a886f1dc43bc8430885f10dc3b9842e913321bc44c47df8576036490c82970fbd20be03e80d9053a011c04747bd80321ef4417530181f2053409f52ff810e06f497c527983660342909d279050102ce05986ff24254bf627f868c848b019412247e98fd202ca97dc0f309e6034297cc0f325ef13d406852f585ea)) (q (ReplayFast.packedGroup 6 0x3fc485289cf200e3d9485490a3034e0f34132825900c60364855864f1d6a4ab4853867f215a1bf4a00926c9fe30a4c045801d011200bca7a4f498526022c042801d011200bc7a483871f0653d47b34f4d9e963fc4825904d067a0a74823825d20853d26149808b003a02240178f4d29ea3d22857c3cf23113e0e14c82951f05427647a884925113d36042808705320a547a64f679ece0a5c8574a4b8116021c2ea85ae947316f40f38194939f4294803833d213926fe29a8552933f022c04385b729dd253e4e789bf060e0eec042802d003a021c1bd894f133e41142158a39032e04dc396877a947316fc2dc8a39149653ee29a812129f3154ca7bc321277721444585045810a00b400e80872776063a7a4c0850112021c7a49043052e4112a7ad383047553ce1dd94f1810a022415854ef8a7e16c2a76c3bb29d7021404482b2a9d31ea43cf46658cca1c9aa6fc3bd29bd539e1dc808501125382a72c08b01121b249c186cd14dd4bae27292eaa9c70224042877929c30bdc15854df844e0acaa6ec73729b947468e8890ca9bb0d0c3ac87c911fd50ce3979432936f022c04486cd136d536e2e18596936f4e0c4db54d9805a02fc0a554578772515aa6bd223027d535602a809aa9a708141038726a9a3020415c87eaa99f0f0499454cd89ca110c24994cba5c212fa3d9c06503de1ecaa64c4e90886196c24954c78cb61242a62c08309ce233aa61c2c7035e496a10ac1ef0429530639c8782a97f03bca5ec1b501a152ee07794b7836e0342a58c4f30a550a8616682a1295b07e41485493a106441c88f92f3836a0b4420d83f6a237109c20b910aa20704040d292449fdf10244398875109223dc8bf460ba95a06d40f594b1296e182c7f7874928fd3fbe0da92f30706524c1df83c3038e0ffc06080c705b60b4416b83ab02e205cc0b38335032208b410e8227045e00e48818fef223652eca5e8cff1ada1a8c67b4cff8d421a7467f54bda52623fc43c94bd0d8a102466754bd8812331aa5dcd710d8a35ea88dc735207e446ca5d875711fe21e43628409199952ee5cc86cd1ae9446e39a8757231223fc369887922361024664511b8d9a10245a7503f8d2e1a6c3498cf89fdf446ca5e873929761e0c7f78911207e21e42048c9ca97b35fc3648b9aa9771b4c6b994b98d9a2e5a88dcd6f0d9a2e4a881c74d0c5a1a1281fc6990d2a35ca7f7d11b1fde3e9481f8f1b22060a5c0a78a968c170e0c1df872f0b7a182a483c90711e5508e2a29422a96f06d4a56838303d616f41df872f036a4bec3bd54b58e6e1d5250cd4b513de11a450c54b588d611944fd54b3899a132479754b1a95a0e0ca4981b5077e1cbc0f592f30b7a09ac19a817107560b5c98b83fea95f505c8c154938e3e0c2ca4954ad836a07ac2de87290e861eaca4994ab876a1dea9f9d3f3091552a6280879aa94b03c40748f34a943137c252949f9d261242a4ac56b08aa1e6c33a849a8727105c0da83390e3e524c185838307265252a4bc6ff24c50e4e20b87250e3e524c185838306320644a4b8317073e0e4c1ce8723036a02ec07494a52942527aa53c03d099a0242a52c3ff0f4a1c7c392825904ca52942c1867f0f355296391871f266a528e2b58682a9434cd435e549f8b06161c3b58273293a065c2dc86110d81527602b81368fb31f64047549b8cfe0962a4cc7ab0ef5525e0da80ef292b16240f55493836a0fdca4080bb03d552460d2810102b9523e2c38136a5834b04290548da53e023aa45c26b1e29522604482d701a1521e07c81011e3d521608a920ca453018c914548380b600e2a40c3f707f20b7c2ec947f8f4e1e6aa3ec5d907f151ee316874f0e4d20d615c82e9106a09f2a3cc2b903e20a5413f54778dfe0bb2241c4f90905491e0cf9247028551d618483bf066551ce0dd83a105ae0fdaa38c3a1239551be2c2847aa8db03ac04d546ba39e21d2a34c433030a1deaa33c3d906220e92a32c2d10801518e2818618a8c346143c0545f838e17daa2ec5f728b72334487545991562432a2bc2f70871515611383308b7716ec3bd54538a8a16b2a28c2d707fd513e076852c8907114424d447988f2008c241544d80aa512e225847aa8931c8c32554478b8617daa22c30b0755510e29f8562a8830f1c1c6543f846a0cd2a1ec30b066950ee3a88582a8731d441b3543786060f2c1a154358e421924323805b089a11eaa19c3b70ef550c643091cf237950be14591baa85b189435d542b83ce10caa14c3c3074d509e2dc9422a84b23242fa542382d616b22ccc5c30b3147b603f8083280e14d48f688b6a8430b5c1fe541f83a217eaa0ec6290c4e00e2a0dc71d0b555066395877aa82f4a5420441df83ca077c068541582660cd2a09c72b232129ee1e18408943b28743638a7aa8230a2c35e540f8c4a1922a06c28b0749502e182838ea8130bdc2184391860e0f3c1c854078a6a166a943c2d707424a1aa02c7490f45500e032888924b2487492d800f0489500604184e9119d4ffe04280e901a14ff63ed88829f0b038406a80df1f094bae22184a71deb1234749d2eb00ed3a2e77a8e8b035e3a4a77ac1ab035a3bd297bc1b701e24bda9fdc06311f246cc0a243d1857a10141e853f98086037c2568076a7ef18ac35d53f58b7a06629f9d2eb00e94fc67d1865b1f294fbe0878190a7db) (q (ReplayFast.packedGroup 6 0x3a1650683cb13a527964f28784930724a44c189db1d0a4b4e3a18a4a9d0b249c49e892912a224b41e591e913cb4b4c48749db818e0314035806906c61d141b48a4b06220ff24c1c92912a21d8c4c149ad879647a44ccc407130b21e4488498380d60dfc7f88379124a24b4493830307961cec3c2890b1222212443c831f2a6a101a494c0c5016e1cfca89876b06fe3fc41bc81eb130624f449689270b0e2494181806b004e006c09b89350bea2324468884910f20c7c105827305c2101c1e28929076a261449c898f8b7205ac0c94985841622a429a85510c761174a924983931e2614a8983790e7e1dac7f8837f00da01ac013801b134e260c0e8899513b6161c09b952329da26b409089991cf61e6434549db80d601a4013801b1d0a0534a478e6c93071cfca89876b1fe2263c4c2837f00d6009c00d898313b627942c381372a4654aca76c06d004e006c09b9523024239dc32a8e7c93b7544c1bf873f0ed63fc44c18379131e269c4c2806d00d6009c00d868b0b0e04dca9181211cf639b43cc89ad80d2009c00d81372a460484733833d1ce5269e4d981d1134d263e4c280c5016e1cfca89876b1fe207ac064852f1d5d2616a8983790e7e1dac7f8837f00d654cc4c2893d125a249ca9b8924930b544c3b5837f0e7e3fc41bc85872a66263ca7689f9135254bc4c2498f80d6263c51689ad13b654de2fc8303119223444248879063e103ca9ac20b05c209caa99d4ed2a261cfc3b58ff12a6327e449781d113a553b6013801b2a260dfc2c38137018a02dc39f876b1fe207ac1bc95311332031405b81eb019201b4035852f2a6653b484a8655213554ce06480b70a5e01b4035806901ba28cc49e8913125a249c4a481cb0d3243bc8b7903b1fd6090424480f9245154c606480b700d200ac00d951908fe14bca8d89b9146705440a98faa9373423c256909a9333296c4a389e5133226e451981d12a5f0c0c09085f90642473c465552da066129c81d552b824239b2a94d5191285549e2dc877aaa4b19344a15523926a28b40e889daaa27161ca89552180da01a480f8ee302a2420aa24c23528920cc2a8fc06b00d20c241b455138e7e471c015801b0d5e11fc06480b70a5e544aa8ec06920423b9c0a89084aa3725243628942aa3301b403595178c461a22a8ac6af08fd544e773806d226644a425089f30d5e2862a88d13f2a1f032405b852eaa1b01ac03483e506c5542e3e98887094a122c0048074aa131adc35c868287a306841e85507a446050aa82c2bb2805540e15d89048f6b1ed4122550186220ecc1d354ff8b720662a7ec2c904894d2e28f934b114153e68d5849aa9eb140424d54ef8c561b0aa76d073094a41d2a74c0cd017a07aaa72c6e90c561a0aa40c44b098d519e07d815ea7231d2c3ce5369857e036492d45a58b4a48329aec59302c10f5e0d782cb07ad4c2e0d2810102894a1603181ad0fd549b62a384590e4d488605b80b50896016401c51b78b4e184287bc2c104950f4e3be87991de610141e950f583560512878c1a5020205349ae4c8f83a2505c3ad4b918e6a4b9c5c88c8f0e6e1cd49d583ed21ea4b9a647c6e7191d2e461c293ab25ce0b7c2ec87a70e6a1cdc87890f507ea43e453e8a790dda16f40ef861b21ee34ac3678b90a1f31b9c97350f781a2077c07690f3878206549fa8109241943c61c285d925ce1cd439b90f121e6410c87ac6e718a143ce3738ccea1e34eac2da85d928a606ec398840329021cc42a285d925ce4f8c87886e7202543c697393ab0e6a1cc41ac86b30e4e1cac3738d2b0d9635b2864c1df208d42b61d79466a1570ebc3bd50a98e8e1e6a853c7350ea9429629e90a38ea21c9a826c7af236d412e383870929f1411e2de861aa0871d2c1f294e8a02715142d584830b05401e0da94889fe30e045254f7f832a064c028809a9eef1924323805b28953dd6187812d066916562e185949e9b0f2c2044f49811602249c84f3f9d86434c25090d494b31d04525c7ad0ed9273e4e789229473021404482350565273e042808905ee089c15749b7844e0cda4d2d22100ed26063668a7492d31eb49b449638116021c2dc85ae92b31b3452c4923a9ca248a4aac08b01124e0a4a7c22f0c9124ae2da8a4a924725744b143cd8702253c1e6892b29ce25641bd89810b7e2554491830712d204844db498186f6255449183070e6e26044b48975824225d24c0c37b0e5a0eec985904492bb022c044895c92eb4a0c190495d8d964e0c4ba492b879a25741c0894f134a53b4105892b02360cbc4c08303250a0c8a495c3b9010a0224043818f084e0ac21e6c381129e0f3449589a4938f0eec0428087147124ae1bd892a936f4a14190492b93020c0c4958085010e0eec8c188f510920c8408d8121032e16fc4e343cd8702253ca6c80850112021c1bd83bb208a109c20b8f49136e3d341bd83bb208a109c20b8f490182022c042807b011200bc4e78f75079a3ddc14e8f3f067a3da27bbd013067a43221e6c265079a09627bac085011243c414e8f76879b193c0d383cd079e401c7bd8f3f1eea3df472e8063255a037c7bc867f1efe1bf47f850078c9e0a7402390131d9e43dc87a806301aa4bac879867f21f250047f887cd0d4601da7f8c4e91ecb1b8c46187ea939f0dec1dd9045084e105c7a484030182022c0428089005e) (ReplayFast.packedGroup 6 0x552608f92c52a913e4e035908f21ca550c2138f92aa93032405b806b0a5e423c872826d2a863e4e0c0910d08064b447c95515819202dc036806b2a2a14bc874909504da550c0c0911308064b447cb505380da01a402f90531e82405c3ef9014a0a703740a888e72602414aa8ac68f023e032405b806d00d214bc81981512a2a2532aa3d531137227ccaa384a104d6032405b806d0a5e42faaa3c50f023e4b144f980c9016e551ca98826b1371551e29790baaa8b0b1c96c5541aa8a047c06480b7258a5504250953caa8b12b425395449373143c4f989b92a8212b4aa2c11f019202dc03692c50a5e456aaa0c0c9016e01b4297916e937327cc06480b70942129c4dc953d8a5e459a4dcc50f0d17047c962450f93e6032405b850f0d16129c2978fea92f32124192468b93e6032405b806d12f11a1e345871b0d0d143e4f980c9016e01b428789798a5e3f82287d53113e61284a9e950f1fb626e42ae89790a1e09ac7df450f8d1e55040358fc500823fa4034811f05765514aa3951506f6143aaa3c40301be0a4c1dc82e90ef6210421592711f6e28cc039554580d63f1415d80df03de01a47d580c52a863edc519819f11ce4ad496c83390f9a3f5c91b9335048a196c7f65543818a02dc0f5497980d63f1408f80c5016e18d43228fbf008207bc4bc8293042e20843e088410f9e09b47e580df05760ba4039840303a207ac7db49798d1e02dc00d809b1e6a25e414e954184da3f2a4bcd51512f154f6015801b0e5a1cac23f8db4aa6f00f4908553193e6032405b95310a5e3f42a98c9f32a1b047c036858d0ac25432a90d01d02a24202a8ad1c90eb55436a879505a2664cce2509128a48f00ac00d9332a45754148e3c0110925417e2a7858ca07b43ec14b91069fef0b24a004fb98fea04fa75ec15121193a168a3890120bd29c603680691ffe053c7da49ff81f227e699088e893eb1ccc3c049f38a2e144450f49db882e07aa4e9c6b104da09ac3278ed91d7a26ee0f795029373047c2c6499d876a0ff225dc443097524be0d2922a9253017c19e82c7122a491a463c32d07760e0a287c979133a08445384463818a02dc0f5851c823f031405b892908c6047c3b588c70a1e07ac49784a5093a3b842b0851d2a3d24be3b59521125d143e036802b0036143c77195152a75143e015801b094a127428749a7aa763b8a4c1c9bb1365231e08f86af2a81047e2318929018a02dc036806b00d240f40f587430b0e276c4d3950d13f254c44f985f71192231c4549185130603844dc91c71f72178c4fa89bf029e047c8028fff1fee1954a5049b9941a3a148f44983aa6227e44e980c5016e07ac036806b00d2260c7598ea31d5a3a0432a833d137227faa86c0c5016e07ac013801b2a1a48c4a8e814d135204dc1bf952f80da3b8c2518eea935301b4a9749a7818a02dc0f589a9134e5434918552f9cfa128c73b49db86f229ac4ed4ef5802e001c77a49b993723aa2a8ec06d00d23a542518e8eaa1b01b403484af094a40dc0a89096a46301b475984a31d5940f6497892894d71cfc8e3498f876a263a231c92908c624ba51ac6c514a927ee255902a925f547c497450faa2a3b82231c7ad0e520324062806d00d601a4013801b2a5e1dac3b084632a1a40f41b4872508da04dc2c185ef0a1e147248cc06d123212942558fd8923301b473b849d1ce91476034951c8a1f5444a93446d8f5a1ca41dd93d088c7161ca97876b0056006ca9b86af2a7a11fc23189f9145a11b452a44638056006c49486af08fe1dac034805f0d5a28d448c89a913e627ec4ff8241047e281428e850f1d123b8409e813b08c528d628b8a3508da29aa4ddc517137511b62348ee088c711b42319230aa7b24a4a9786af0ed600ac00d847f2a7a55064fd86c5140954fe09e813b246154f6036953b894a12ac8925537aa5e1dac49495372a7601ac015801b2a2a434aa9dc0e100da01ac03484ab0086403486a8151029e137c21e906f1f82122c0c088831ed61f6c9bb55398f9a2204245553780d63b0aa9ad3fd0121292e3a28377149554ce3a1876caa5f1d0c7f8552d8242155aa8fc93d0a2e25229b8d2b50f9a0904467503d8e8a0dcca8f500386064dc2758d2b905d526e699a868a9307031405b81d103d63ac2494c0691252260c80185871372544481e8fb12a3b3e9ca8e8e7100d254ae0a68e88aa3b01a47d38ea69f63009c00d83bf026d3e9e7d8815102a63e9a7d8cfb1029e3fe281ec929130603248018587137202dca88951d0a5e40f2a92c24b0ff6051281ec76b00d20e0481e8eaf2a473a440a68e78aa3b009c00d832d026d40f6034802700365494800814f291e3eda4dcc5870ada547481e876b2a1e0e04036806b0056006c23d95232a4a426c84a908f20ea26e432a89f313fe546450c552580da01a40a8952d2a61548e0368eaf1e2a3c1c77e849f2a61547606480c50bde1ca405b81eb0f5a549aa8dc14f2041400e2c39002aa2705448435511818a02dca76c3bb03d5400e8019510a07b032405b852f2a39400e4c180c9016e1daca768fb90a523c4a7dcc381004e006c801948f1f71400e0368069207a40d480184a72a613ee60a781511f7153b606280b7070207aaa47c37f026d260e4c18929127a254439c85f5118e46143c086d31291260e4c189470d52546aa30d461118d)))) (q (q (ReplayFast.packedGroup 6 0x39ee76a826d1cf53b5626f80e7142b3b543978a149dab0b040408069004e006c09b872d0ac21dec746817b118e3a6419c91029d831cb409b4e7b9db23634516c561145928660ab86030bfa08341e984890a1e031c035805f005236647648ee71e2a1dac50c85611dfa1dec1e083b5118e062c14883391cca3b54024826d0fbe3b72517c16b06220e9a50ccd990c0617f45164a0f9432283c2338a2e8a1f00ac00d84a3093e111c77e448987a601b40ab8f090c0617f41068d950b0a28b21e9c157041a143c1e98585094212ac22e806d0912180430686131c8628b2244c06d00d2009c00d950522da40cc3028137212a0cbc06e8151033e122485f43d3841a055c28783d30c0617f42c28e7a9d7b4a0c8de4e7b804e006c7d893d5026d39ae06e8069205a42ec0cf84888d174234252908e87a700ac00d83d30d1612942238a35a2ca1854848468b80da00ac00d844722b90f4e1e9806d00d2009c00d80dd0d16457489a90350ac2067c09b832f09124302345c3d3094a129c345860d0c26161451a4e6784da443a51ac8691c7228b67d8877a90d300ac00d847a8d1703740349165207245d42b0819f248e4314244d27325690f4e015801b07a6111e2b0847a87a701b403483d3094a457481586051d790f4e1e99165205a18140a8908e87a7180430a902f02a242420abc20d0a1e047c223868b14b6055c25284a12a1a298434d8069258a24f41e9826b2a1e40b485d81511f250f4e96280c9016e54f20abc50f088e1a2c52d811f14c21a6c10680c9016e055c9628e6682af143c08f8a610d16296c34d87350eaa23f44028447123a083451692c5127a055c0ac8489093a121c08f8ec1009e543c789950f07a512260cf811f14c2296c34d87350eaa23cc8c288fb111e122448e805f13723bfc25b865b01ca3c0c1368ed905761fa44348a350f02299251ac2bb033e1df43cc8eef067a10141ea4a2d8a1e047c530868b14b61a6c39a875511ea22a4223820d2a1e3b9c24e8ee10ac2155c5164a15865a1dea345c20d0a1e111c34586ab146a2972345ca15023e298406480b7258a1a2c733cf01093a54c250ac4a52a8200ac00d8a150ac2197250ac4a1094a032405b806d00d214bca82902d127a0544aa4851b84d642ea223c20d0a36111c34784af2a81111e28d820d088e143c7358a551cce032405b806d0a5e28548b7826b1ce718943254a1594ba144c50a4e6b8d8a2972733c06d2a7654324d9c3c112d9146e223850f023e298449e868b0c3a01b4785806b1d8e01a47478ee314c2247406480b70a5e29743588f070a361434327826b04da1d6c75f8edb11fa07bca818805033e056230ec06d14c23b8c3458f0b019202dc2978a5d1e0e1d6c47d88d704d609b4355864b1db6296c30e86ff0e6a197a345c6a314b9111e345820c86d723d442491d8841b26cc106806d1cee111c7f084af1fca3f3c3b589191b6e01a47d4850f018a02dc2c6893d0aba05447da951106d5277e2868a5c936708340368e77088e3f8425784ab00da39dc0348fa91fc618147da81511fca3f3c3b5894d0b0a24d42ec89512526265647a88a90aad252649885131291111e036820d1fc61804a87420d841a143c223950f094a031405b806b00d23eac7e88fc5127a05447db81eb082e0dd47eb833d1365111e10684a1094a111a32ec6ab08fd17e606480b70a55111e015801b088e51bc7ee44478b0a00ac00d860108f63f6a222d2b5067f488c474420d841a162408f420d9cf6143c015801b0aca15b410686011cf251bc48c420d80d639b40348e671ce2031402f891d127a2984a878e791352137c2518445088e17e419d87eb1cfe211490e833f0cba121c3aa88fd100a05641368e6f04d639ac10681ef13be090c2028339266a39ca106c91d00be100c1ba837b05d226cc4ca820d041e54fa19fc91d067e296a2fcc0c5016e03940738e691cde109c0f5444780d2399c06280b70356067c73989db1cd10cfe738844500d639b40348e671b06017c19d833f1cfe0c04332444580d639b415d826d1cdd0cfe92d9259092600542238445248a0cfc2fc433b8cb60b2492d9259092600542238445248a0cfc19d85f98eaa1c44479450f819202dc2f889f30a1e17e42978e788bf317c428789f3019202dc03685f9240f14bc78345f993e6143c2fc92071d83047c06480b70a5e3b049628efd093e522aa94c49f1df9481e06480b70a1e27cc2978ee68cb325343ac92070eb61cc44a3868f0d4254a22fcc50f13e6047c32c85f9119623dc40181592a8e1a3c24f89b90caa25344a386a10eb2250c3989518aa8f143c08f89f30cb217e4465880302b223dc3ad894caa6314bc78a46598a1e032405b852f0cb154563118648937301ac9628ec491231d6c25b889111f919664f98f131dce047c9628efd087a013c24f8f150cb20f4e1e9826d1db90f4e0348e91033e01ac76481ef01c60f4c081465980fa01fc73281791d39040e15d805f0fca1faca8187b7243a197432c8103020a090c388953f11e61d544a643d380d63b2415d80691d22067c06480c500be009c05584ed0912139478b82451e1e20a441687b710d2040474e85a70bde48341c283d28a1f27cc08f806b00d254c428789b9258a551ca8a84a12a920374a8790e5205a07bc0a892b512261f341369237221a0aec91e84890489) (q (ReplayFast.packedGroup 6 0x3a3424e8e909233128ca94455f82ae1704941821900de0f4c29c832d0ef6184c28d80270036161409b832f0c961da427581a3141e3c0477e826d0d6203942af8ed90c9e48aa2afc49d01ca274c780451b923239e21e9c02700361cbc39681371b050cb627581a307a6195424f8e75065a3ec4768818b0776162c04082c11cc20e0c06b851a87a70f4c135855e87a717040e387790ee6186c275801b0abe533c1e9455f8abe39f21e9c76b142a09b406380291db23adc72f83c1076a259414883d2942b1de43b980e31cda25c473a8a151da125c61e08965a5061614325896508d225c2736c3b5088d14e6037821900da01ac7638e6d1d8a1274764860d0c2614e42afc5851f6114e60358d8b0ef501be036806b00d201bc29c84ab095a3b0486a8fc3201e43a470090ed0ed6543c2af86150c2641cc0a8877b00d601b41e0826b031609b449090a11eda0a748674ec18a72010c256806f02ae3ebc7df85f10c1a18543098fb503463b04034806d203e3ea606e8faa9d8303742f8806d00d23b047d590369d830374309860d0be201b40348ec11f563ea2760c76b018e00a4760877b0782062c13683b502f6231c148833920a53ed6063806d00be00a47da9083212e377c3b5877b0782062c13683b5118e3d8483e829106721f7c83b4fbfaa1e3ebe29c84ad095601bc10c81570b8201b403491331fc240cc73d916f035a1dac135826d2226157c7d7858d0ab64a0c2c1864b0e9a1ac27dec33d11cd3ebe15d80df00d201b481980c7018a4f7484a861b02a2239c3d787a725b20ce41ff914e9f57054475ad27300e5157e2af85bd0b193a163e6807281270a74049453980de08640ab806d224a3f6471a8eb522b612bc742853927be423229cc06d22b61384034902b02a214e2742c06d22b61384070806920563a1434585f302a224f2742c06d00d6438c034902b018a02dc0f5841702e23a1275ac0c9016e14bc036821900de44947ec80692056009c00d8615211a054475a8f93129a162ca474f938d1e1a6c350894712863e1631186469d6b0864037806d00d240ac30a908d02a2141c892915f09621dac447894d11f61d6a737c26d221914e60d685f10b1216144a689350eb623d445485550a7214d44d4c14112a3172446287fe8a370ce4921406f894a128410c806f019202dc2958fda80df055c2e089a9094e129425084eb043201b403580690bf244a481690e50ed606b4037858d0ab6160c3a8874912523e4c28d492980be03740a88913129a24a475a89509cd709ac325406f894a128410c8069205a01ac8729129004e006c2f88585026e0cbc85d81ef00de423c0a88e6a80df055c25284a1043201a481681ad22521dac03590e509d605c40c0826d20c23e14886807f00de121ca8149a9894e12942508219019202dc29591668433032405b802b0036086423d85611cde26a425284a71cfe3faa4d4c02b003611ec2b080c9016e26a473c8e7fa8de14a2737c01b005611f43228fcf0ed611ec2b0855d0ab2086410681570b82032406380b700da01a42c285830a521d343a887491f7a0e0c21086f51f5639e47378e7f1f5e1bfc53c4fab89d601ac03484a51f563f147df8fcb1fda06b40f780df0576196c48f89049f7b055c2e0806d00d200ac00d847b0ab2160c3a4874d0e3e03242b0847d0c7e19140638029066a0ef41d882910dea1af27d7c06b1cda196c73f47bf80d2068c0d68e808207225425e406f8576037c253805f1daa496c03792590206124c009823f2489108621484208a471efc29142199f9e08340ab80c5016e01b47e3921b1fc239dc2578fe5043217c42f98fb503d6469ca88842b129315743bd421980da39dc2578fe51f921dac0348fa9035a1384070806b1f86017c4a48fdf24b6208441582190d62193c135824503de3ef210cc6350c8a3ef402081ef043248f4121831d1f6a0ce419e8383082e3f524a4c06d1cee01a47d48faf1f6a05444a44faf8b1e01b473b84af1fca3f240348fa9035a1384070805f1f5e4e263f692c5918a17227d7c06d00fa01fc79881731f5d3f26035806d1f860aec1368fc89fbf0324036808329023f7a3e3c7c70eb54a0e03680690e42491e38d8582a47f1b4c1e594c09f8f3f3c0ab950f1f8e486e2b088689f8f1834036820d0c261dec30a85f100d200ac00d8fa91f6a06b423d858b00da39dc0348fa902a203740358fc3018e00a41da83c107760efc0eb82910706205c9c48fc6a21f031401383b52419440e458885106493f3e015801b08f63f3c06480b7218b16142974fcf80da21a42b08e711f9e12947e850c18e4a40be38f85829fc71f1c2a84fdd818e03143d787a707fd3b5606f82bb1d9f233c91487cd000a01ca75ac33b231139ee72084ab1c69396e0f98904945b0b0491f4a1984f645ea48bc1ab25b1241e15d819f00be0cf42028243122e486a2fec9072525143e4158244888f031c01482930522111c72d82951cb9122639b926523b1111e14b829d1d690f4e14c8ece841b00ac00d872d0e5611fa0abc5f907a60834015801b0912055c789849d088e3bfa0abc20d02ae0f4c244850f0bfa180c50c849d0056006c73d8a2d088e3b8273dc06b0056006c2238ec4945b3b04516877b0ed639ec7684ec1804e006c3978ec09da3031c0148fb10ac20f041da82911da128b66ce8a2d1e01) (ReplayFast.packedGroup 6 0x245e4ef806d00d627e4876916f222e454415d80e1122d27e6036806b095e43a4889914f0576037c48b49df80da01a481984af206d248607e821900da248428d891c924301bc08d8921234e274e2df815692430864036806f01fa146c4e9814f1cf6183c30b877b07822484367893093af0b9c20749d380da01a44fd90328a37032405b92ba865b146c136832c923b247425584ad22dd24768ad84af22bd246e13386488a3709b421395430c1e146c213806d018e01a401495430c2a185c3bd83b507820a44133891d095e40cc85f8f97123643fa48ec06d00d240dc86191011f32246e0a782991241146e213826d065a117e9e99542865b01b41068e45055712b471a40fd843201bc03680fd21060cb483e845f0bfe0aac28d806d1bbe032405b84af212a1ede2ad85288bff02dc00d809a8a3709b484b445f80da01a47ff80f900d641cc08d8a71007e017c015801b1ec201f406a851b0fba0244133906d256a07bc3e787b70fde117c092908d0a9e11ea28dc06d1ec2035408d8a710a3511860d59544865b01bc03680fd2106086403680691ffe03e408d8a7100d641cc93087cd0f9e1fbc01f81250a9e21a484684ad08ca118484b826b20da246c3d940fd80de086401f806d00d601a40a9832d0bfe2474056819f0342407c8079033202e12ac2579261205640dc3e687cf0ed648dc3f788690a9e049400980fd048653744a6491d843201bc0a9806d00d601a448e90e92066444c48fc0f9067e498248ec21900de054c06e803f13e63ad240ac54f024917fe10c80dd00de00fc0368069102a27cc48e85ff203d247640a89f3043212bc03780dd007e17fc036806904da40da477c19f25452056196821900de01a403690330f7f03e40a9861d81ba00fc4fc45ff833e3eaa1cbc19f1f510cb606480c7018a02dc0368069065a067c0ce81a10346407c7f99027206a17fc8878411072e0ff42ea852e8bff0cb40cf806900da068c81a8dcb0bfe543a196c0c9016e0cb4297451b807e4cb2196c21900de054c06e803f0a360cb22adc60d141d146e9968816865b17c410c806f02a603740eb421980da01bc06380b71b2a3b8c1968ead0a36156c783860d0432035c0718e631db6283c210939e843318342f8806d00d23a3c0a68d950432283a2adc5f100da01a4747819f01f205340a087f9102e03940eb451b80da01a4747806f1dc60cb4756819f01f205340a087f9102e543c78380e513e6075a1e9c0d701210cb603680691d1e03e406480b7065a481caa1806d00d23a3c20b8ef1035601ac76384271db60aec19e80e707a64914480807d1d3605cc73143d38a16277a196c06d0c2a01a474786051e1206b478384e10c2e03e40f385bd00d63b1c05b858507a63a6c03f832d10d225c41368edb01ce24049228ef10672182a196c06d1e0e01ac7638d95016e0b1c778860b06720cb21e9c06d1b2a05d43bd433b808a0492196c77b00d601b476380c700be00a40c383b50782398c148807d01b649d4769421980da01a4747819f01f201ac76380c7018a017c0eb8817102a1fe440488ef27ca0ce4778841107ee0e141cb93111d35073e390856280df032405b832d0a5e01ba0abc53d0ac501be037821900da055c7718ee1093a3b9a0abc21900de25c428d832d02ae1704036806b00d2017c3b583d30b1a1efc2ad89b90b061d343a489d3039e3c3477c8ec71e0e13bc16480e50be6247452d8a650c3a1b4c52a84670a45073e10c806f0a3625c43b581570b8201b4034832d0b1a156c2c1874d0e92274c1e989b90f7e1a3c03584eb12ca073c24e85f31d8a3c0c32d8a5a839f01ac02f8ec91e2e196c52d894714fe247c0e7833a93a7032406386f4937301b47558eaf093a3ab24b8c06d088e3be478384a91e15111e48c8f01093a3c521e9c1570b8201a403782190a36031419680b703d6105c745818102e2109c201951100da01ac3b591a70ab6160c38f83a704d60f4c27587df118e111c4dc8907893a3b22463ce65093a39823efced9093a3b72223c07d00be0aec06c8447242d0f4e036806b1d8e3b6c73192d11d7d0cb6037821902ae01b419687df07a616f44638ead27ba39da463c5bd07a6231c73a93dd1d55231e24f88c70c2a3acc483826d1d49241e46386151cd2127c75986130b7a0f4c2e0877b04d6062c7368970918f12742de83d30a364f7475747df865a01bc10c806d1dc63b84753849d0c2a3b9a196c06f043201b41968ee31dc212742fc8ee68a7301b477184eb0192031c44588c509261734327865b0efa1bd4776432d8a7201bc10c8157018e01b402f802907a616f41968ef91cee274c785876b120e398c02489d7078209b41da88c71db60a4419c87df1da5275e48381c70b82283c0368e631df2186c78387af09aa09ac1368a1f13ae0ad476d82e712bd241e03680691d1e071c2e080c7018a062c507861b1e0e1ebc3d384e101ca09ac1368ebf1db607bc15d89071de23f741fe8339070a090c414880902f2524474d4a0f8c261dea4e9c06d09523c1c30989d31cc6062c3bd49d380da12a4783861300d23a3c063805f005201f406b80490ef63ec41e0858b076a05ec46382911d360ce47698101058207cc12188290fb61edc22f8090865b16f4196455f80da01ac3a68688865b055c10c806f0a720cb41e9877b0c2624642af496580d2))) (q (ReplayFast.packedGroup 6 0xcb4231c93d0cb2118c47e4907920e01bc0a6891b0cb223f446688fb111e25342f8858d0ab2067c093845d01fa032405b806d00d601a429485f50b8213ac94185830abe1d443a489470d3612dc49490ee923700ac00d858708f5241e037814d065a24f2093c06f024e05344f980e5033e208e07c922d0281049e07e84a500de03e410a8907065a246c9188e590ed609b42c68ea50a9e039c0358ea3057602dc015801b08fa026c31a864505263a8402581ef042e20744118821246e1fc44208243024e0ba419c831d08060e0a48dc20d0056006ca888915922e252423d47bd80d63a8c02f86b10c9e09ac3de8ea0920f0cb4015806f01fa0854434855d008a129410680f9003611f4483877b122a245e2159542922b006c015847d011a48c4322826d1d420ad4752829d12da14444af49078c6a01f4252806b2a223a8c918864504da3a8475281ef05760a7410b881d246e1ecc24382448f7b07bc3de439b84da246a152c3950549031e0cf80e3245100a603f807d0102031c01489071cae39741cd83c10521241e00d94ce904b0ce4a3947f380d6241c76247979d56127c1368eb28c3b067c07c922d0a1a399c8b4453980de03e430e451d8eb614d47f14463919a17ea10cc8cd10ed0856037811b042a147407e806904323a24252851b2a3508660378215029e0864037811b042a147407e8ee1093a146c7734219842a01bc08d821908c60cb6015801b28dd086610a806f029e046c28e851b1dce00ac00d832d08f6157410c432d842a01bc08d81e70a390866035821500de053c7618d8f0236147403495110ef6107c1b18edf067a260a10ac21500de01a474480f904323b9c07e849d1dc20cb43fb87ef2a5e00ac00d847b08fa153c3228eb900960492196c32d042a03f410c8ee7094601bc0348e8901f201ac761806d27ca3b7c2868ee90c0a27cc08f8a610bfa29943cc87971dda196c52d862b0d190cb610a82191dce01bc0348e8901f23a9c0cf80e513e60cb40348e89033e0f2640b81d6843301a410a8e8900d63b0c07e82191dc210f41e487ff0a363a9c0cf950f0be2180429c8ee88793146c10a806f00d23a2407c8ea7033e0502196c7f90281086606480b70056006c73f421581fa032405b84a5094e085406e821922824aec8444219842a037406f80d501fa12942508219221244147c0832d20f1086606480b70a5601b407e84a52a0a085406a8f8d00de01a481080f900d6436401f8269216607bc05b802b003611f404d83c90c6a0a4c3f98825042d0856037803f00e61f3c10a821900de03f42528069204203e43f7803f0791086628d821900de01a43e687f501fa12948429021102b067c407c0f90281086606480b70a521f4c40c80690be2180410c8ff92046197e0d181d6843301bc3e687f501f20864843850d835a050210cc06f01f20cfa10ac7cd0fea03f425284a100de01a4894901d01f2085430a88e92101085607e84a1094a543c89440fd80de01a40368215203e08640a780fd007e146c89980e11d0a085410c806f00d201b480f814f01f203f428d913301c214343029135035a138432f83c30c2e183c71281c70fea04fc19c880f2956524a407c06d00d6435402f802905c20aec467808100fa01fc87d8f8920b209bc15394708cbf01a4036901f00d6435402f8363223e0b1c19e89152481143610c806f00d201b410a901f029e03f428d951f22650f26015801b102a11ea196c20d0192006ca6792bc842b2484037821901fa0cb401f806d023601a428d89170ed609ac1e4814f00e2405c804865f204e08547a0850d02e603ec7f9421580d201b4035814f201e00fc14e81ef0576493428484030fba2084415821504860c7419c83828a1b01a4036806b201e0aec106851b206602dc02f801b02e624947f9880f247601fc0d388450fd214349ab82ea924b01a4036806b201e0aec06480c700be00a40b98ff300fe069c9cc815f02ba40542c7838529020a44818829309ba485c201845e8cbf01a4036806b201e09ac80481ef05761dac1068417125a0ce412188290fb6142422f8f408a130a7404743c9843201bc07e832d00da146c48b826b0ed600fc08d806913be038403987cd0fea14241e4901701f24f9488d910b2a8624b43028339222a06b409f450980da146c48b826b0ed60cb401f811b00d601a480790cf01f201a4036806b201e0384489805f00e61f343fa865f21c20af40d588cf0a1224c232fc06900da01ac8078417125a550c19c8605027e06b487543c981c22534489868f038e00fc08d806d00d20aec93087cd0f9e1f543fa92370f822114135892506721cdc3aa88fb11fe235c43c892d13f207bc12283c9204e03e43d986210cbe1024a3b43c9a46e0aec0f78245122601b4034805f067a0f2432f86210c3e1ecc10b80fb053a3fcc0b98f40879351dc27183c9119d27e60368069201242dc07c93e4925b031c062841707ee0e0c493c3b5287924960368069124e4edc121837506e24024009892d124a4f947f749df80de086407e806d1242146c48b876b129a1a3c22e832d00d643a488984b10576037c44788fb04d61d5485f8737276d245e196806d00d6277c0a780f91226245c20b95430c0a27e425790e9222645b493081ad0f9a1fd40a049f9829e01b4035805f21da45bc88b91710576038493081ad2761) (q (ReplayFast.packedGroup 6 0x4a2c3ad4e8d8d56191a745c6a90c463a0a743c6a91f093a163b58ea69adf0bdc6b747818e721b4c3c04e838e821a0a4bcc97911e93a0601c83191cff152439348a78a6a501c45385509ceb039c9644e6fa39e22da736c7130ef539ae17d82b49cd3032c0f545318bf614c43ad4e67a816476c9444e658d561922731c8b110a24762730c2370c95397e36994c09cbb06c40684e598456192a72ac22b0c91372e17b842e9adf08ac15a4d01a206155a67fc73f0f3d33ee94d878299ef47dc2a94a7f81c24d2a53cc5bd21e529c62b8949494cb08b49b04a61834e4f1a52ec1a7242520ce040883294b70384a854a559f063d9a51cc07d26d128d603294c2943f0384a504a15835a4fea507c4ed27d527ee27192ae8bff141c2ff433b81de4f6a049c0fb0675011e02380929233129c48c49f983524d724f9c72d2149277e27694c693731a4c67f49b381b64dda4d4c0f32961260e16894be92e3036c9d4496d82a64caa4b2c0e524a5242607189089207139448148f980ce23e2478c03d11e124962dc892482fb06f40be43d3808a0f4a4afc2dd293525761e591e8929b070c99a49498b72508a4a3c10f27d1238e06a88e292870ebc8e048918f52224228dc1bd0a350a9616b82a4927b0ef451c49398d9e257249ac7a523ad24c616a918e925b245c4e549298cb61a2a492c16b0b5d247e0b5891b8b5a1c941d5491780fe0204a0549158a060b6406849138d52528a46ac6af11a9241e188836491ab0e0453548c787be1e72448c3e527211f9e3f3800300224fca434c74927351fce46787df8022122a123cef5048d1f0639186888f7b0544aa247b581be1a2a3cbc72506d11d8e91180748c17105c3054717852a20fa345cef50f69198628181c30f3217ba32cc1f321ed18762f194528c271e9c3cf460d8d3e1a643518d6e8bff129448e45f98e9e188c34145a98d22169634f869d1a0114e667d903f19ed085601e82148a37045c2d2450983de0b1c12144878a7e16b2231c62f0071117e399920f0f01111e20083ff075e0eaa196c66d29e9085606a948d00e5083608b85a9241905f627d85a70bdd049e087927a823f0ef4a2440fd837e0ffa064c1f704b101be14582ac80bf1b4c3c1890d10ae23541a0870d0cc1013695581608053196ca7e401b80d200a410a80fd023e017c037801b1b0a3a0428d8917009a3a44a8e8949234d006e03480c9016e00ac00d84a1094a049c294804d122a4002037c11f0052085407e806f02fa054c06e84a7094a00fc03480c9016e01ac015801b0a520134808903b08fa18d4322826d201640640f792b50f9e1f6c3e08509042e4d5c7a2417d805201a408f82152a1e3a44a8e89f304da3a1c3818a5c80bf085408f8069005203f403780c9016e017c0be85291d2105f60148069042a54741358e8304da3a1c0be8e55078217fa0bec9f3053a26ca02fd51100d2046c01f84a5094e543c81d826b2016400451980dd256a1f343e787db00be48dc034806b202207bc15d8245090e14247a2817d1fea01fc07d87b2823f17e408f412780d208346e4411f805203f4196804c80bf09b480c404d80d2259425084a5205900a607e806d024e00a425084a5009a047c223868b0c0a28d40d6805e888f085407e8029094212942538127009a459c03590e500de053c48f8e6e823f085407e8029094212942538127009a459c3b5806f029e196447e88cd0a72241a026c51b019202dc297806f0052053c48980fd094e1284093821500d617c4300804d033e037402f90e7123e187202fc5f100de00a40a780fd094e128407c84eb0a1a16143ff8589126a23144a6851d0b910136035805f212241c484981ad09d609b476a907a8053049c03780f9042a03f4035811f029a111c231845f0a0e185430986010c1a361c75587971d464a0c21e804d093e3a9448d82bb0ef600a473587bc88bf01bc07e8215024e047c0a6846300da01a44dc860508be157e38b87130b05117e07e812700de085408f814d08c626e4302855f0c1e185c07c844708bd157e77f849d1e25117e27581ad0fe625c43bd826d08461f7c22f82bb077e231c1c1807d01b24d52223c76b088e141c28d891b093e3aaa231c11b08c6274c2c64463819202dc3b58529088d047e093821500de118c3b1858d023e157c2e092828ec7046c4e9465d8b7e158a2afc76b0b0e157c49a89470c8e250c23486951e01118e23185891299118e0938f9300de03e407e8585126a1d6c47a88a908c6127426f89210be224e42e88eff035a26a2231c1271f261d6c47d888f096e161449a84651261049e10a806f08ba049c3b1868f0ed6118c0a6894d1122118c06e806f007e05344ff44638ec600ac00d89250cba16140378215024e1d8c49488690ed6118a494c2150ec62494015801b1252161432e4929841a1dac4944925842a1d8c3b5820d124a0cb4494c58d122e54444a44925842a1d8c3b5868f024e01bc015801b10d225344a387350eaa23f4466946f120d248629a8550920f17ec49e4869829e17e47574763824e03f403780c9016e241c3b1814f123621a42c38921124a4314757492580d6146c764865514fe1a8c53c492180da01ac3a6938092373c5428d8eb28ec7246c2c3821512361d8c483812708ba01b403489350b1224f408f85c10b0614cc2a888a9119217ea48dc907024e) (ReplayFast.packedGroup 6 0xcca5fdc3c717f554c61b481130e4d54be05d80b907f954a625184af1dc5547e3a88e7eaa3b04a401c551b861a0c3c01c54f7877e11d4a7b550586265412a8cd4a12419544602a9328aa1f0d34393550d8aea15a4393550b8a8a52825cfcb9f0d79541618a80389dab019476a54f7826653daa51c1d129f93196a5190c4982b31941e78c14a9fb14442fd54f79eea0cd41868038a9b704cc19b50a18ea2152418a872699f72124850438d878e33ec1c64c079d92301c3c14c5f878e0e2255dc3c515751f9e03387e6981f317c1e78c0ea99f0f2c603c3c7180d531e61c8c8322f632ca94dc14928751e1e1e3838925361e1aa61cd070a2234c2a5fc857121952be085810d0e4d52ae0da83fca94706dc0c954a18b7216aaa4dd289078e3afaa4cc3cb1741525684e9292973f189436084fd04562e7a737ce6f2511524e3b5912894bb07cc52e5491878e397a53cc1df01a2025c53c4e598a9a16b25cfc3c10c920ab4355861892372e7c1e78bac80570f04312828b0d7a00ac72c816b0b72246c1d482df0f32070c9cb511f97b214445e54f838796447a015c62505161af436084fd01160f04a47802b0e3e39640b585b912360ea47c291a51416523c36883c10e5605ac2dc891b075246e42e091a526fa5464347845f1f05396614586250d821af427e8e59098d0f761ed83dca09b16f4826402b81160f048dd83a502c605ac1ed80d10056131aa47c3c1012e0bec158548d84da1a229f4c02d27d1522e3a68684a8ef1ccc39b8c56a8d71a4c34e8bf2a8c305ac2d8545d8dfe148aa28c0bb01720ffaa24c24f06d150f62de83b5262d50ce2648a7ea8531a546bc542598a61d52a11c7af28654fee9bb8330a7d70f2c20353e9803a04dc87249498ba225229eecb9704222fda9edc37d08654cde34a9336a7a726143c153c7876a4ec62de8ed8a7531b2c5b7539f8e9a1c9c231c62d08c5409e0b583a68b2f23d447988b5230a409c2cb539b8d8a34da9bbc21d045a00e29b4c3030e76236a9b1c5470c5a40fa948c54728f5447e2e1911f252247a23f0c7e10a3d4d862f5879aa6bb039c37f82bf24294d5e235846919b54d2e181812106414cde83d8d58a66b056c0c9532da8ba1e12995c05726c541ee1c0907aa63f0b9c4565311a8c217da96cc95d23ba3f627f8c68f1fe14b462348920a593479c95ed46b06414abe0108033026d4aae0369336a54705ac87f528b8236155a941c193032a49d60288136a4e704846805261860653ea929c1211fe9244e3118912a4630b64434522d8e8e1e72296c0cd0a5948ae2a38fb4a43f151c393521b825e08e419a50b38a2a42ca909d1e31241483e8b8920780aa065a901c45d124147f61d59451074d47e63578ff0a3ef0b9417187e8a3b70b341d251d7824226fa8e4c5c10f3d470618183429e8b1c7c3ce48ad83a2103a2cac5c31e8a165244dc89b1159463e8e48758a2e3064c0cb80e901354496010803708f5447e29a94daa237348c2328cf4a22f178c4a451158e6e1cd461a499598a626543aa51138e761e0a02fc73b00bd15563e38554a21f0c0c39b8340804b021c01290f2a21b439c1d24c538e661cdc39a8c52a21318a410f864a978f145428b8bc6a20713ec27e8fdaa203071c0cc50ff876a43141d390f7836a064a879c3a70752022487350ed810e02241d450eb8a7a3ed2874c0b5017e07ac82250e7862e0c6401c50e5810e02140cb50e38c520822870c1eb03293d9e7b38582a19f0f7c21950c58326065c07481eaa1871ad439350bf824a487c0eb50bb8f520f7c3cf50b78e560c5c3148726a16714445ad50a784d2192a852c74f04ae188c3558684a12314cc3879090a1430c0418f499993321e0a746c6231d1942468fc8562a10f1ab43b6507b8d5a296283cc1c7032541de18883ed074d41ce18883ed074941c614f8fd89fb71e947ed4fa99f520c92836c14b0b05416618889f2a0a71c8c1d2504b8c52087c324503f8e9a1c9a81ac11b0ac540ce07189baa06316dc29f902b80b6015c2b15027a406056ca14501f8e520c443a287268f8b1f143ab501987fe0e92801c3cb2005405e0908552a02b04844bc501188d21542807c05b08fd3f3e12b8fcea017048467b500984f60aca7ffc7430e4d3fe638987150d053fd6a7b85569fe71d141bb836494f7071c53d4fef878647f27f6cfd9053e101a7f1c3111fbf1d3c1b44f5d9eba460a7eec3790ed93f6e39f879a9fb30c0c18f491f8b720ed448f4fd5875e0c441ec83a69f9f1d3c4834fcb85c20ab267bd04b19ed3f261f6874b0f3d3f1e3a686829f8b4c7c4884fc384560ab272cc44b1cb13d76181928a9d1701f403f8f5f1eaa3a2c50e86510d5e3d727dfc4050efe27b27dac7490e4d3ec63a6868c9f5f0bdc139497992f21d627d5c6f9080d3ea68ff875a9f2f03341ff4f9386ea0d8a7c2c3b912d133fe3d28cfe9f07006c5064a0b8036282a7c0c3cb295d3d9e066814a9ec306ec1fe4f45916a50927a0c035004604da78bc03324193c0e0908ef586060c8a76ec25706c93b6639494989da7151c01c4ed182424822764c73b07961e0a762c0f103293b063d4879a9d7f476c9bd4eb9878e4a4c8e9937a9d6f4754a034eb58e8e1a3222cc4590896191a752c20703f21922751c697214d33de3ac88f5109222a467b4ea1841611743254e918416))))) (q (q (q (ReplayFast.packedGroup 6 0x1cdca0b53258e561cb499256718e561ca43968d409a8f1a5c57d4aa5954a084457e4d419a8235243488d46acdf1cac396966f0d2e1a7469e566f8e561cb4b36cd3f0d263512059c0e7016559ae3a7836cacd353d42c156678c561af2b32c62b0dce1af27e5c3c522f6101c13d8fcaa7a31cb41e093d0a6f30c149bc56638f520ee41f29408a927524c8b356618dce1a0ab2fc0df256922463738890a06b40d4191491392263f6aac8d5910071568628195a0acbb1b9c7ed4fdd8e8a3f72b2dc7490bda1e7ab2cc38304e155760de955cacaf1d1c3738684acab1514aa4565396a22d3472f8b4e83b317cc0ec565180c2037c15c87e8ac9f0ed41d58329063204da926c405057a4932b15d62b256927d62e189f4ac9b011406b808f0d9e0f4a85fc0f9033e42fab25c3cf060e0e22b24c371276509261638248925313b4494564781aa01da8f7d17b078a47bab22c25704e1590e3d4959f0f3d26164c28f4ca7034e0437a5641808201d27fbcff71025210e40c8842ac7f00f4047563d82020502b1dc3bb276158e6080815eac6f0eec0ca5635a9a60a42b19c4fb0b4e5202b18cfeb094a3f92b17c4fb290158b62218593097d58ae95c82e8ac5313c42955627807a01d2b12cb5d0d9234125abc6c90d8a2d5ab11c0b9019a14aab10c3070715587e02d803908ea57eab0ec08100fe3d2ab0dc6432bf502ce15f80b2906b07c414a8834a6473ca479193231e4d586601b803506364c7294bc19f2c2e4a5c09f5617829a3caab0ac64f03de0912b09c6230d521922b08d0c50366064ab07c0112c1b005c482560b8d921b7ab04c4ef09c617d2372c4ef0dc90d1603180650689581e2da85d50b5958162db861c929f253c5b68b6b0d462d4a758c0df1d6201dab01c2dd019158061058f5cabff137429055fb80b608ea4a7c68f129e2c345b58b530d3e1a645b38b690c463a1c324845d0416161c5b092731519253e347894f16da4ed45b395fb16d54ed61bf822f2bfe0cc43b993b50c9157fe3918648abfb0ec419a55fb8d3e2d4a4a7c94f16d21a5c5b5494f8d1e253c5b3869d16d557e631684970d1157de0999474abeb1d243cd85e32be713ec263547b8e5e51eaaf8c6d30d2e42baaf2c3b72bc957be17b806e9ccb189473255ed898a16aaaf5c2d7080157a683d83810d5e292caf3d17904e147ee1b791faabcb0dbc9d955e380b6552aaf0c5e32a154b7639d92dc8f6b0aec3da51d18e7647448f452498362021c0789248a5e3039c978522f836a48ba963c061258d577e339919aabbb022416a80d0abb71394221848a883f107c209877aabb306b40a255d78c4a1af2243c5b7090d57563d495d38776574639693d0ab9f031405b89daab830eecae051c987864722ae6c0df00ed544e3159410881f039c2075023a046544c77452a38b724a8aae5c16b2b930ed41d355c78b7247322a9c10501f2154aae2c7132a4d570e182838aab8316e44b44a058942459a4f7c01b13de1b1c50255bf8a8a178c2c155bd829a1022addc14f029a3acaadcc7230e360da2adbc307078a0d02a06c3b32819073e0e7864aab6b504414590529adf0ee46b74a5b89be296a40ac14d1029433e3d490cea8c316e4a30521b877e486a037c3b300dd011e06c8046aa5716d4a954e598b723962aa7c3b12a9d4dc60329370a483018c9205469877651a2489c7411225495e32d94c924ae0922ad9c4ab008601d2ad8c82d0fa601cc0038244a7e7054452d84a5236223a400a800527e556be03f892eab5b0bec17980d0ab3b1e9c2da959cab570f049d85455877a5152379c7470de61e72ad4c3bd0ef5569e02c847aab4b0c3c19955a381e249faa0bd4170ead16ee3d385baab430b4ca5d559f87d20f9c068559d8baa186a867c3af219d4af695e9542929f188c4a7559b8b8647a2735c0971cd5566602a8059031d565e35e89310d194386043808521c15656043808b0b61564e1b3825d06d95646a82951eab1f1c7438f8118804b0ed40438089017e03049cb8024ab1b189c23a8646aaff16e4abf558b8c9a1924313847a975f0f1c5d755898c52087c12783130411561e391871b06cd561633e8726ab070eec0f393f4954f0f1c553558183860ff2abfd4a10b624fb40de80d0aafb13c4294557b8e9e1a22a67d0e7299d53de23b94f6aaf350840da81bb0329533e2df94cf007155de05d8e68aaeb06c4906557380b204daab8c3152419551eaa38cd4aadf00e40b390f2aadb151c22d556ba41a031401c521f8ea2487a2cbc5c30b2d464e11c9192aacb0efc0cc819502525592a3dc30928f554ae2e894529f4f3e9c753952b1ce155a614a8406aacf11d42a085629cff1d3473f5565810e00e2ab1c1b52a5e07aaab0c08701120eaaaafc77303313c5e78b8290a1c302d405f90e0aa97022caa5555d83860e9a58cc3cb078e2c62aadc3c707155566a8290a2aaaf0f145d54e5982d23962851c54521454c1698285aeaaab0b3416986bcaaa70b34148452d817214b2aa8c05b0c8d26ce02489b2aa9f0c2c199554d83764832aa5c44b007121b6370886f10d9552622b84c6973f18945cf484b90960c7a8c9c3bf232550de39d9436aa8f32541e28c58aa870f1c20455418612428a96ecfd925ba50daa9ec1650b59533e095816721fd464e8c9951b2a793056a678c14aa7f0b3c342553d8252) (ReplayFast.packedGroup 6 0x5c3ab99c2bd05963ca479d80f309ee4b7a123c4a70caa091ab98c4dd087e12f2b97c4f325755cb61368f2aae57114c24d5729895a5c9e24d84491e5d5c9616f832d0a0200c406857239e761bfc27180e70c9e0adc2b98f1d00c606ac1258f2505aa3c9ca6888c30dc61dfcb90c56b1e6d092e0d58063067a549492d92451056004c1255525801a003ca92571f85b65b9c792530b856e0b3c1688f251e5a07cc19e824b0ff64c2a73ac6ff1ce95c76b8b81daae373c741ae8f2cae23394c33f8f310cde3ce40698041094e01dc3e692772e2251e4794571181e63cd4b8884df09c63cc433f8f3aae2303cc79a80410c9e5c4450f8f30ae2303bc79080d300c2020433f8f3b058a48f44678f1d03465c422bdc0f31e6a137c27097111e610806729804101de3c840798f3501a602ec0cf81512e363c94100857b04b20ce403992232d8d08060698e5301e63cd40778f212e363c940a8819f008202ecb8e8f310402096419c950700e55c760778f211ca603cc79a80d327e508060698e5301e63cd40778f212e363c9410082031b422c6a2bdcda109be1384798857b1e6d5c6e0408151033e0b049db923d2a8a0ce427084e31e563cb479b8f3b2e3310544a6571782a24cc60a58f1c84fb0ae414a962b266209f29f7c1ad0352068c78e8f1f27de3c82b8ac2db1b4200cc08a97150e4e547c3a68258ae2b00cc16d86772dde0962b89c8812dde46348bc8f310c9e19bc24884a71e715c462be8f36a7474e8c795570f9e560974791570d80260912b85c4a5048e193c37a5709894a180479a570783420af4467548381020b0c92d52e385760b0479492e31e4d4c7698e9482ae0b3cac1a98f1cae070a547935701a94a394cb7c96ff80825bf2a21c5bf28855bf60708076adf7039c3828524adf3129472956f78d6e3ceab7ac3531e555bce2768490ade306c479056ef869e3caa72dc0811cb55bb679396eba8e63c7ab74c56f1e395b9eb718e52adcb005c01456e381ce0b24252892891bb0a5446e48df8dfa194c15d960b001e237ab05c2bb00ca1fac9c6c8c30dbd26963298e470006003c4d24a0f810613743f148df8dbe23669c682448d4b1bfc15f80e7141e0bac32884df0d4a237cb0546a58dfe0afc0738a0f05d6194425188d90d9a1a92507c2bf141e20f2b6fcf29057e039c25289291e4a5b7cb70c25d1e555b7e79496df1e72129415f80e71e46010403b87cd141f224c50756df857e039c25289291e4a5b761328f2aad770b7c3cc96baadab5b5479081912db7043cb6ccf1f03525b5e2b78f36adab06744a38f1eada700a479856d18d2a1bec37e8f351e520b4447556698cb610f42768492a86350c4ae14395872a0f048e5466b8c0a160a332c66b0cc9551e1e08097033133366668a930d9e2b629d4c6cd2751333636686cb1519323629e966896a32c645a886cd18c3313c66683c519192d463668b2f965e30441e78c60965f0f2c1e38c02963715c42b3872696332b1458d8b2f079e2d42562cb19165a0f145a0457b8aee15ec9054abb954e2aec5624ab1819209e2553caa71561305660a9546ad9f460c627526f81ba49ba554c3b315515b363658b6cad971604393553d8b7254f2b64d5211dc13f9eb648fe709a23cd2b64c4d509923ccab63c15102855b160719262ad873944722865b1c0d5b0602a96bf8e561cb42258480abff1324aff4e4785921f8a700ce010ca619547234e019c12194470056bd8c2a16328ddc05526492aa68dd81bb07492a9e5538aa8ad771c8c35a8446ad7317bc98280d097f70f2c5fd4cb39872320c1e28cb299fb337c3658cfca8b3516449056b7894a127478056b58a7a40fab58c1332d6153be06080b529dd5ace12b8276ad630efc2df90e4ad5f08bc73254df8a2a17ea8e9c08b0112021c1d483ad0ef21c942d84a7da306474c8bd4a75810a0224a6f4a278b7a4c5a4c2c41714f924f64c2895c9273289c49c86cb127a29d2982c0c3017e022c0439304ad5b1dc43b990e0ad570214044877305655aa61d79560a9df09d413b822705fd41fe045808929dd260638f87230d0525ee4c0897a950b2a14362895514e9406e83f815120354af618292bc923b1a3c253891c9e1b1954786503d818202d417f4f89a07a3e2234ac9550d291f0638f87c0ad4f204444c84beacc3022c04486c0a9c3158423f5445810a022449183b929c15026044808714dd4ba61dc940894fb02240438375079a29be1d783a894d3022404383b12889280647c92e913f127f63a3862b2cc11a567a48a010d2a27f43488a088d2b1a5434c8a6e940329a4500869f14f95a9601b8035063505b6312803505160c64a089383237613f40b684c69cc311dc73056a3877a089c15653d3878e4f4caa1546b9b3a51ac72656a189fa4d92b4fd29f11c55a2e25284ab2d155a762528df0ad371cac39482570d615a6634686b0ad175a2c722546b894a39125f5d46b17d61a5c5f6569781f21432b4ac0e101be3862b49d2df0d0907d60f781f5063d499639b92651fb15a460b58fd4ad1f03b4b14568d851642b2b45ce3b00b64c92b44c2c90576387ab43c1ef2d0b0aec12256839b3a5a061358d8eacff59fc68e86c71ac559fe36586c51a3d54d606d95db099a54d2b3ec0ef056959ee07095b2acf307e4af15677899a29fab3ac7190eee0304ab083f6ace7)) (q (ReplayFast.packedGroup 6 0x4b8e1648f3b018a13dc97150c38f2a430a443c2b709c203146d0812706a249ec78f80f7022215242b985751e621c9c252937f1e66164caed8883110e202443e89f90b9e0e143be8400a6ff4dfc79486b31e760b241308f24a6ff0afc15c96f6a4ff06bcb6a83511e59219e32982c9048a20c4452886f2e710f563be8f21033e0ce406980b51e5203140a880f51e560d3c7969733080a0f54433927104ba5d027f3c1ab00c65d4c3e6800d119e0b1c15e973d1e49391e327867f11ca3cc241fc0410fc7096c791476385a649fa0cdcf2701020a5490a40c9a43a1962062ce530336588c79a97532e9a3cc40648f25019a12ac2578f2f1e72466c2b5864f0cda15cc79b8f3b1e3a5d1c06282c9049656bc79681bb1e3d066eb118f350336138479b974d07a315ac798419b9ca65d5c79096231e6a5d4c0648f25033601fc001800d1e3e06e40dd8f1d1e5a05443b193e483375d5c79096231e6a5d4c41f80c91e4a066c7238f3907a21f8c79b82c71e5a5bc403c87d7114a1c0638089649c8f5d5c79096231e6a5d4cba68f3101923c940668e471e7619b48cd8f2f2eb20b1c1608f2d1e4e070cb7886b71e6e56cc7f385f326fd5d66b118f352ea620fc0648f2503361f8a723d6231e6a5d4c41f80c91e4a066c7235757ac463cd4ba9883f01923c940cd81b1036a394c78f8f2d00fe0b1c3f1575381c2394a41fc83f1ca55cd635b8f268207147c081889e907f193cba68f310336033441f849b090611247998f2f01065d4a41fc0c91e4a0b1c1208f2d2de25cd441f57558102020c3de8f26aea7010c963574d81923c94ba68f1d037e3cb416396231e6a06cc79080e51ca6129426f868b0cb63cecb118f352e9a3c740d98f2101ca137c0dc8f1f00fe066c0648f2500ca06fc79682c703823cdc2f98e53094a1fa443e80cd0196193c37a877d0b96163c2c98f33258e52040218f2eaea312749c7574dac463cd4ba68f2101ca137cba7d3f31ca55d36b118f3509be032479281b1036a394c78f8f2d01c22402ba3c4eb2e8e3cc2ba4d1b111d15d1e27784e71e763ccc228832cae774aec7905735a44601e2b78c1b5037e3c840a88f1c934b18ac35b868487a30324792819b0382070c0db8f1d07a23cb23dec6b71e650f463de8f208193066c06483d11e4206c40db81b51ca63c7c79b8f2d018a01fc79d8f2b04ca098412e8f391e523c8c06f82bd0082269479a96f1258e13ac2738f311e6619fc24156f1895a129c7978f310cfe46724d2c4af13490f4672980c90336054406e8f1d1e5606fc0dc81c104ca09741308f2d1e3e3cdc79c8f231e520af403f80410ae63cc425384eb258d0326b9e80c9058b037c72940c9ade2066c795826504ba394c79c8f2300c2032416287d51e6e2114b9a8f2d057a531479983d11e3a06cc79084050e2e1114b7bd6f71e4d0f46795973504ca3ce41628f372de21fd41e88f210362521c2865735ade21fd40cd81bf03763c74a438140ade31f340648e52888b0afcb9a40c981923ce4131825f1e52597c79140c9ae7a5bc406580df00f24ad42538f231e62032433f8f3b0ae6111478e56f1adc23c8cb9e8e5300820ce406f80730f9a1fd441f8f2b04ca0d4c79c8f1d26020f44b788f1e907f06d40df81bb1e4220fc78e5219adde3cb24d2c4e1258d0b160e081c3036e3c741e88f20818b5d2c0628f39058a3c840d981b1036a3c7478f8f2d088a3cac792826d2e8e2402162d74b018a3ce479582c504ca3c92162d74b02a23c7406e819b00c206fc79682cb03723c7c03f87eb1186070479b877f0dca196cba140c58336033405c80c51e4a0b2432982c51e3a054479081b1036a3c7c796807f067a490c0709218858b0b240cd81b31e420374ba489a4818b01840cd8445018a0b1478e8f2d037206cc78f8f2100fe03744678f2b107a5ceaba5c4ed09de5c847985749894e5d0e2b98f30a4334aec79a4445888a06d479092192647054472944459ca6111403f8f1f03623c840a89322888b394c79682cb033611140a88f2b1e420984132825d036e3ca479c8f231e6e037c37e804109de1dfc94292c71186129c25684af0dc63cc47978f350c9e4672222ce531e5a0b2c9918f21036206dc78f8f3709de5d0c0208f2304b61114ba3c0df1e515d0e0db8f3709de0b2c031819b2422037cb9ed73f1e514c8e1e8924fadba3ce290cc1c31e6e13bc0dd8f1f1ca6037406295ae87a35cfc1e8483fa5963c7a1e8d7431e76394c06e8f2d033603340658f29057a1014ba283392432493c3be886b108a0f4441f8385052624c437a8f270cfe0e1c79893231e3e5cf40de8f36ae8b394c7968405057a0374b708f23008258ac14a8f27231a45e4798864f0d6e4bac79957439ca60374796973f1e521bf448488412dc249c4ba0d2b51e455cfe1308f2aa4330374202921907a95cf606e819b094e13ac3f382bd04b63ca2b9dc2611e521014b9ac6fd05d9111603f819b2e6a4ac2162c1b5037e06ec7908f1d1e3e03740a895ae818b033405c80c51ca6028c16282cb057e3c9c7968f29200e06fc0dd8f211e3a521c0a8825b088a3c8ab9cc2c909b613fc27984f90dc63cdc79a8f33095e038450785c70a495c4607092c684030b1479d82b91e525c441005737894e02c405182b708865cdc32780c91e460104a9c8076ae6f028c97597358082) (q (ReplayFast.packedGroup 6 0x577c79c47e98fd201da3fdd5cd0fd3001c12146598ff61962372d73f1e4915f627f84f91e6e164c79944bf901620ac0f983ad867a090a17dc0a301ee3684087811102263c7c03f82fb2db612fc79d82d305be0b6416e8f291e5a3c9c79282c5070e01941d68f310afa3cdca658f3313f2139c91a43ad85f612fc79d82dd1e4a1b9416c8f2703e6028c05d82d31e52091432a8f3905be3cb49728f2b0672043c78f8387058a04441d680c504d63c8c1578295106a2b142018405275607ac79046e585f612fc79d82dd1e4a043c78f82df1e5a0b64793838703e6028c9e644bf85f612fc79482cd059e3c9c79286e510521fa43278a2c8fd31b9441482fb097e3ca41678f25059a3c9c0f996d305f6033c98446e5821e3c7c17d84bf1e520b4479682cd1e4e0e1c1678f2503e6028c9e144bfae8612fc7928e5300c2043c78f82fb05b63cb416a8f27058a03dc2768a60897f0b142b78f3709de5b6c032810f1e3e01fc05192c480531fa4014448d80865c9a17dd743097e3cec0168027018a123406880d305f63c940878f1f00fe028c32d84ed0dca3c840ce940324311fa600b84928dcb034ca52857fadf224a472944bf8dca123437a8da1018a043c08881130afe3cb425f8f330dca193c9eb87e91e6112fe35986b7097e1c9a3f4c02d004e031424680d101a615fc79682fb1e4a043c78f80a301ee1394b6b806500fe06a492187e9067248ec200838513f11b960168027018a123406880d30afe3cb417d8f2500ca043c78f807f022604440518da10efa1e543cc87271e6e06a43598f3309ce164c2c0c7e910fa173a25fc79506c2111a246c48d0afe3cb406297531e6a394c06f80dd1e523c8420d9250891b15fc796848d1e560d44b6a448d89b60bec7928065021e3c7c03f80a30fd6496c3f6921d24b222642c08f3b091a13e42788f311e6a196cb7288e51ca512360878f1f00fe028c26d82fb1e4a01943f688990b023ccc79d84db00fe028c03287ed1132496c92c87eb118650b425f85931e6e13fc27a8f311e6a196c22186df091a144c25e44bf89b600d400f84bf087e11f4797458189b6140428184fd1e623cdcb168f328aff0bec7928065021e3c7c03f80a3034e1b94470857f09b6140428184fd0fda3cc479b8f33113258b22bfc6e5021e3c7c17d8f25022604446d0857f0c9e29742c08f2694bb028c0f993ce8b031ad481f457f8dca1604470810f1e3e0bec792811102264dfc0328da10afe1c9c35a8a5c8b031b94470810f1e3e01fc05181a705f63c94032811102264dfc3f68899237e48ec07b8da11e6e5834799859313f20e1c79386b50e4e12fc22185811e61583678f80650d6e297652e8f26a6ff36849bf8f3709d6139c7988f3329971accb65537f9b4215f479894cb09ca3cca8dfc0350222044c372810f1e3e069c03f80a305f63c9403288e10fd2136c9bf8f37105a36848df8f3109ca3ccca65864f145a5cd2a65c6f50d661e4c39351bf9b4246fa9bfcda109d63cc48dfd3d729e92386013802d018a034cba980d109ee3cd2372c10f1e3e069c17d8f25014603dc013802d018a3cec8df80d32ea6034479a84f309ea3cc479b865b0efe4dfc47086e4a6ff5d4c79a84f51e6e13c479985932476057a8dfcf3b021e3c7c0d382fb1e4a019403f80a3237e4b1692d92590ae63cc432d9219ac1a124a8dfc111021e13bc2768f37237e3cc217dd6f505f51ee62768e532dbe129413187b90ca23ce217dc113022200cc6d0825905f63cc433cc6790d021c9a17dcda10226044401982590cee3cec327810f1e3e028c90c8e5305f613b4ba980df1e6a3ca427884f504c63ccc79b8f390886164c25394cb09190bee17d8e52a433394c0168027018a03440698113022200cc12c810f1e3e028c17d466984be3c8a17dcda10cee3cec276864f00fe1d3439386691e72129cb6a87b8814700cc6d082b705f64b1479d921904b2028c78e8111022619da051c02d056e009c06292c51e7600cc17d921904b21ba4068866f1e72193c9bf8f31016202b407b80a31ca6129c0a0815109223cac790888b04ba1f5cb808f22814700b415b8027018a4b1479d803305f6486412c86e901a219bc79c864f26fe3cc405880a30ffe46c444587d32b0a56ce2518490ab0b52947908e5302a2129c03c521985f65cfc79482bd24314dfe17d8da126fe3cccac292c51e755616019895f0d664282962d2c505f54dfe17d937f24320c546d082cb05863cec79386b52a3d4f961d08f1ea6ff12e417d82b7006609644af93f6a58b0afcb9e529793f23cca408c1452366576a33bc6772b090bee79282c11e4e0b1c79682fb074200d40168027003e439c1648f3b0066368435a88111e6e1524740857f0231204679282c11e4e0b2479d86b71e660b1c79682fb07423c7c1c282bb1e5200b494b802713063c849718f35016202b407b85f30b2627e4962881085f73c9415d8f29018a00b415b9297058e3cb401380d105823c9c1648f3b006636848e586b505f642841fb5297804e3c949718f3505823c9c15d8f29058e3cb41648f3b01460adc07b80c51b42140c79b937f27ca100491783fd06720c547908403082a1ad42f9953106c24a5c78e53e585923cec27e8f330a023cc422185031e6e0b0479382c71e5a02c407b838507423c7c2c996a713f14dfe16486ed1e75) (ReplayFast.packedGroup 6 0x3cec79c975505f63c7405181ad1e5600a478f811501ee0314914924502a20ce419e8f210ed63cb420b838305be0fdc13595fc8233500cb078492805304640148f3b05f63c7403f81411e62028c013802d018a0b4c470844701a203bc0798e531e423cd40a884df125d111e0148f3b05f63c740d2807f02823cc403180a309b613f427b87ed1e663cd44458446823300a479d82fb1e3a069403f81411e62018c0518f29058a1a0c3f6888b023213f427b8f331e6a111e22196f90915046679482c505f63c740d280a300fe018c34187ed118a0464792860b067a3cb419c84bf00523cec0ad958f006a007c013802d018a368436f8f370f7a111c17d8f1d034a00d43be85cf0b1e164c2638f328f7b0bec78e8da1018a056cac780291e763ca425f860b06720464792833d1e5a1b7c79b82c5034a028c03f80630d061fb446287e5101203dc43e877d0b9e164c3de487d818a100435b8385252d1b7e0168027006a007c01987992d763a04200468385f63c7408c8f250c160cf479683391e5212fc0148f3b02b605047988035003e009c01680c509d6139479b8f330f321adc223c40121ce111a305cf29097e046479281411e620bec78e8027005a031430584db09be0344a528e5311ce3c82305cf29058a0bec78e81a500fe028c07b92448a1f4df479b44bf858a00a479d81191e4a0bec78e81a502823cc405180f7018a0b7c16c8f2d1e4e0e1c25f860b02c213ac26f858f1e6e3cd4377860124f900a608c8f2505f63c740d281411e62028c32d84ed0052143c79482c50d060cf490c8f2c8a1f00a40a08f3102323c9432d82fb1e3a0b349858f268053050479881191e4a196c17d8f1d01ee009c01680c50a1e00a40699753058a09540688f351e520cf427a84f11e5a3cac79b8f33082a4d44500402982823cc427681191e4a196c17d8f1d034a01fc03180a30fd61fb490e888b00511a0e0a08f3109da0bec78e81a5014601fc08c8f250cb6490a287c1411e6213b408c8f250cb60bec78e81a500fe028c19c924304ab050479882fb1e3a03dc013802d018a034cba980d11e6a13d42788f37142a3cca08cc1411e620bec78e80f7004e00b401980c5023209540699753058a3cd479482cf25be1d8c97c825909e23cec79b833904c63ccc79c8651142909560ad811904aa0bec78e81a500fe050479880a30a1e3cec79582651e72394c32892be8a1f01fc17d8f1d034a028c0ad811904aa03dc01982dd26aa096212ac1411e620bec01984ed1e760b7412c83150a1d04660ad82fb02820954b6e811884ab1b7c79a815b04aa0b6c34182fb1e3a06940a08f3101ee009c01680c50cde13dcad18f3901a23c84ac287cd1ca61fd496146df82b6095416d86830c9e0bec78e81a500fe050479880630146137c3dc87ed1e76222c33795b31e711a0e0a082fb058a238479482630231095612a924e8c170bec78e807f034a03dc0518063246509560ad81411e620bec78e8027005a0314347811905ba238412a84db09be034479a94a52b0a03cc79087cd1e52394c3fa92cb02a20ce4ba2425585f605040ad868f02320b74470864f05f63c740d2807f02823cc405192bf1ca50466ac789810d061c8408c414185f63c7403180a31b4221f4305864f14ba0504792867f0ce63cec79c91bf1e3e01fc0d282550fd6211446186df1e5a5cfc79486fd088a0f2c37146df85f63c740318a5d1b42182c0a08f25237e3c7c0d280a300fe09543f588c30ce63ce433f8f3b0c9e0314b6886de84ab182c0a08f2504aa009c01680c501a65d4c06884f31e6946fe08a81170cf1050617d8f1d028206b4b904141806a00b4013801f05f63c7443e833d1e5a028c305864f14ba486419c80c51e560504794841507ee439c4758f352ea6396c79394730a1f152408c414185f63c7443e8f2b067a3cb4729860b0c9e028c07b82c50a1e105c79081512b6246c40a0450f8c16143c33a867b0146297432782fb1e3a21f419e8f2d24320ce401a801f004e00b401980c51b4246fa287c0a3058a2974305864f1cb63c9c17d8f1d10fa0cf4796921906723cec46f8f39246a582c287807f08065baa91ac60b0ce2199c79d887d067200d400f8027005a00cc0628da10dfe3cd4740840125ce149a287c2c52c160bb4007850f1081486616882d71e523c9c1628e5a94bb394c305887d06720bec78e8035003e009c0168033018a368452e81512e963cac7908f3b12be19ec33a8f25067a3cb416f8417237f3a041fb4a5d814a02bc305864f05f63c7405180f7028246c4ad88f250cfe5d2c79d49f985f63c74013802d018a27e2305c0350c16126a4fcd39501e63cb496f833d1e4923961d08f269133028c8bc8f2701024b1a305c87d06720bec78e80a301ee00cc06780bd09b613fc27c84f304b23cdc7998f351e4a06b40419753067a3cb479592290c16394c0a88f2090fb0bec78e80a301ee21f426d84ff09f213cc79b8f331e6a06b40419753248921f672988991e5221f479a80350a92126c17d8f1d01ee15ac79b81ad028a46c447281511e42529495d48e5858a193c17d8f1d01463684ad88f250cf219fc08a8f3b1e3e13bcad7489990fa3cd401a849b004e00b406280f30ec62214b33487dae425d4c01a849b0c9e152417d8f1d014603dc6d081ad09c2491403f95251e3e3c9408a8678906b)))) (q (q (ReplayFast.packedGroup 6 0xb1449480771e4a1f340359277018a0afca3c89291e4e5774792433f9e720bec7948f2b04ca3c941358e531e460f5479084f70ed61064213833f1e61167e35b857f81063cca213c66d23360cb435884550c950cfe3b582bb058a009c0628da1084e193c3588625088e3c740a8923d256a003419f4447829615a42ba950e884f07bc15d82c5004e031412292370f9a4ad40a897171e3a0d4479681a102311066ba38f37009a5ba21eac0f109ee4aea1cac44906590beeb968f3884ab394c0a0c0dd1e420b1479497531e6a0314795842724a10326a388395056902960d194c4814303cc3b1404d9e42394c0a880a5015e02c4050806b009a3c947948f2b01923cb4b8c83392449032605280af00d6028eaa28f248143028406280a305a64be2050c027005e0074018808b0d2a3ccc79c84e51e6219b4a7c404d8052054405280af004e0314035806d1e4a3cc44738fbd09ca006c19c8f2d1e6601e44a687990fa6100c05084011032521c78f83852e3a17c402640a39e42394c794802909b6031406880a31e4a0324796825507aa180419c8f21080a394c01480af09b603146d085ef02823c7cb6387fd10d64c6479386b521460d2c79542559e5a10147298151014a02c4ba296e11e723c8c337962b22f25c0a0a0c4db02fa3ccc2728f310cfe1bd2064cf211ca6028c79284db0f321804064817d1e661394798867f26c9032606287990052521c78f804d070a5bbc20040a38052054405280af0162009c06288e71f7a3cac19c8f2d0f322534200840308320e1405194871e3e01342f8971d26fa206432795b0809b02bc330858f009a23a2051cda12b0619842cf90aa8143560c0be402985ba0b7c7928fbd1e59009e6d081411e6200a478f8115022e009c27684eb09ca137c79d8f371e663cd435987270f2618040be402780523c7c17d8f1d014603dc013802d018a095479b80a101923cecbaa850301a2111c79a94a525fe3c847948e5302a2031a223c0a104aa3cdc22381411e620bec78e857f2e9e3c822bfc0a101923cecbaa82551e6e111c2e78f2502823cc417d8f1d00c6028c013802d2b425be47298f2925b615fc444888b243a1f5c3fd813d00f115fe0a08f312df2032479d82551e6e140c0148f1f006a576c79985a7098d032605082551e6e009c0148f1f01923ca497f8f3502823cc42e78f25088e028c2bf40c982823cc42e78f250cb6095479b80a1088e0bec78e80a3004e00b408c819f1e424bdc72996e31e6902862e78f2502823cc417d8f1d0146182c05086831e76196c1258f2d05a20b5c7948f272e3e28b479a883111165324b348f33232a3cba050c0cf0b9e3c9412a8f3702823cc417d8f1d01ee0284ba982c51e6a3ca44fc82d3059a051479d8f270ffa196c06446838b9e3c9417d8f1d014603dc16f82d91e5a3c9c0d5833d25d9182e2e78f2504aa3cdc0148f1f05f63c7405180f70b4e3ccc041860b0d063cec16f8f2d03564b52341c0291e3e095479b85a71e66163c2e78f2502823cc432d94cc8c17033c12a8f3705f63c7407b80a12ea60b1479a8f2913f205143fb88950d05173e2e782d51e4e020405182cf1e520b1417d8f1d00c60b6c79681ab24b61fe407b860b1e4223a4729468380523c7c0a08f310b1e169c4818f328c17394c2e782cf05b60b7479d80bb04aa3cdc0148f1f02823cc406286052dbe05a40f58f3510d2465a2e7c2551e6e00a478f8117022a0bec78e80a301ee00cc6d084470b9e3cec33b975504b20ce492281ab2e2a3cb22e7c5cf1ca60504798973f2dbd173e12a8f37088e0bec78e8027005a3cd497b8f21033e394c0a882551e6e00a478f81411e620bec78e80a301ee48a43f3808309423ccc79785a72329111e013802d018a034cba980d109ea3cd212ac4471e4a0954162973c84ab00a478f85c10c16095419c8033088e3c9416d82591b42045c08a86770cb23c9c0408f3b0c9e0bec78e81ad02823cc403180a301ee009c91487ed0f72222c79a849111f2173c799961724923c8232cd473250e1ea48544255888e3c9430582db05f63c740d681411e6200a478f8117022a028c07b80331b4257643ff888b04aa4914040808300223c9c79984930c9e096435c835f0e4d09560a08f31058a238412a8f290d063cea305c4471e4a05047988027005a0314305865901a65d4c1628f351e521d8c1678f3b04aa1a0e32882631e711966796865902823cc407b82fb1e3a182caec87ff11161fe42238f25035a00a478f811500c6028c019924529060044793849305aa193ca1c82588cb3182c0a08f3101ee0bec78e95d90ffe222c2238f25035a028c13085cf1e52122c16280112489182e2238f2505f63c740d681411e62028c19c973f1e523cac162825d0b9e394c791804100ee1f5c44c92c71116193c8e345cf84ca3ce42538e52888f111c79481411e62173c79d865b0cb20bec78e80c50d06182c12a8339067a4e8c796465985f63c7407b82cd05a23c9c796833d0cb25762341c02902ce3c7a305c1411e62173c79d865b05f63c740d680a30231173e2238f2905f63c740d680291e3e028c07b80c505a62384baa92450b9e0ce419e8f211e5a106c0b383f68b9f111c79482d311c20bec78e81ad014603dc9919228888f111c72944bf8cb60462223c2c505f63c740d681411e62028c08c865b0caa) (q (ReplayFast.packedGroup 6 0x4b1c3e68083001e48dc799824309f20ce4a4487ff1e5905860f98f270112143c79a802904923cc4036814105aa3c9415d8e53058a0184062844902c2496c0418f3309f252240688f2d05b25c8c1248f3101063ccc27c919a82c307cc79380890a1e3cd41248f3100da05040628161093652240688f2d05b25c8a0b0c82b1ca601840a082c500520b5479282bb04923cc427c8f3301061f9440484ff1e6e531441e850f1e6a140479d86ff05da100c06781f31e4e03141408f2d0d061df41ff942106720e141d082431e3e004c2be81608d07050416a8f2505760b1472980610052092479884f91e66020c3f6886f0a1e3cd42808f3b0dfe1b82140c14105aa3c9415d82c51ca6018401482491e6213e479980830fda231427f8f37298a20f42878f350a023cec37f82ed08061dfc48485cd1e4217c4a7441f38a1e3cd401482491e62050416a8f250576394c1628061018a02040f98e5b29a2496c327883b118649c43048f2f089253d424d8f3b019e1bfc05982810dc2100c1e393531e59182602184ab2df9167e0cf8f208a1f0924a588f30891b15cc20cc56b1e3a06b479b402987aa3c7426d82491e6201b40a08e53018a5d2c79d84191e6e13842738f351e66492c014973a883309241e843d5ae8609261ea80af04910f5601380c5091a0ce49988249091a0f547968e5302820b5479282bb08323cd424282c50d1603140d6819f1e6e3c84795970913b512fe19c8027018a04f4998448d88323cd47298141058a0b5479282bb090a222419f8f3b24ae58a479944858cb61232124c24900d212fc27284eb1e66121479b44bf88323cd40a082d51e4a0aec1628119097e123632a833f1e75121620c8f3509ea394c062924b090a5c24294448588323cd40a082d51e4a0aec72982c512523cec19f82d90caa3c9c5168831246e222c3e6848f00125732124c4191e6a050416a8f250576394c1628f1d1e561214327848d1e760cfc34a84a7111213ac79b804d0c12092479695cf2349092619e8249105a48dc8d887cd21ea0014ae6448d82820b5479282bb058a1232242c14105aa3c9415d82c5090a3cec246c4ed097d121678e84191e6a050416a8f251ca60cfc27b8655094e28743da92a11e6e01343048528883312140a082d51e4a0aec72982c5018a5b8c20c84a509be3cec345864f091a3c9c04482d901a201a478e850f0b3e19a2287c1ab0a1e3cb2246c2d51e4a394c0a082bb09be0b14252868b0c9e5b8c79d84850832123479682df0d06143c78e93ad010e5b62287c1ad0a1d1a0e16a8f250102137c72984a502820aec162866980c24b6a246c2d51e4a07cc04084df1ca612940a082bb058a018496d84df1ca612940a082d51e4a0aec1ea8243106248dc3e695cd00124f221eac1ab1e3a0ce4b6a42fbadbe3cc216ac2fb05aa3c9c16e8f3b02820b14b6e8f390dfa5b849318f2285f701ac062848d1e6a492c79983d505f63cc21eac48d1e6a01ac06284f301a200c434a8f390ce64ef217dc48d1e6a01ac06282fb1e6e13d40688695067e3cec79c84f50282394c297970907aa19a217dc48d1e6a05047298027018a0bec2538f39067e3cec34182bf058a394c03094010f9a009c062825f1e464ad49e08f210c165c5a17dc4e50106123479a806b02820b1472982fb1e720cfc79d82bf0ec64b1c02086688d071b7c0d6933085f7050472980c50d2a034427b8f3b0ca20afc95682fb1e551236035814105c2394c06296dd1e721a5425780d1091a1a0c79886a51e761ee428184fd04b23cdc79983390dbe5c1440895db000a222c3eb8254891b3ce424684991e6112360a086a50dd23cea17dd27f035a3c720a0c1411e51095625296fc8283050417d4247ae2e3c820a0c6e502821a5406286530caa3cec79882d325550506729824700d601b40a08f251e62129c79582671e4607bc02080770f9a220491b824501621242123c2471e761a5434780c5091a2264792868710ce22140688f2704aa0b440408a2d1e5a20ac2b5974b146a3cda44cc48d0d2a394c06292df09323cc412d8f2302822262246c48d0dc9226672984a70082136ca4f448d848e3cec72980c50592219c4428f2704aa28b491b87cd091a3cc42768888891b394cb948e53091a01da433c2c90d2a394c06280cf09b609544448f3111d613fc27c8f351e6e3ccc37d84af141e219c0d481af03e63c7c7968f2707420a840f78f229113129c34542478d2a394c06280a105a63cd40689753095e136c28084fd0a063cc47998f37259a020c4449259111648743eb92eb00823c8c12d8f250dda394c01380c5146a091c03c8f2d06725c5c1ff841b1e4121f622484511e5e3ccc25495fe90d70afc92d47ff867a4cc23f5c4e12e411fa626f849d267910667988f250576019cba984db2dce3cec27e85031e663cdc04184432df2106492d92590915106601380c5035a3c7472995db1112222c90e87d708321fa23dec1a31e411ee679d84fd1e66140c79b808300ce5d4c26d81f703fe3c8c79382b90ec61fac41d94788ec71b7c9f746839e521c14162868303ee07fc79192631e4d1a0e27c8f3309fe3cdc2808f3b058a009c12c86df1ca612bc34146df835a06bcb8d468380c2020c15f84db1cea4b1ca59803b089246aa305c1512e09173e9d38f36884f034c03b44198672052a1eac041057e) (ReplayFast.packedGroup 6 0xa40698e5300c2054425f8f21119e105c1d64161800e3c8c0f78e530082004c0048f1d0052034c05e8da100e601dc0a88f2b1e425294077860904aa12bc7948f2f1e623ce424684492336159c32791af2a060e4ca92400780123c7401480b71ca6009c14081511e42529415287cd0c123cbc0038831243a222c0b0808101063c9cb3c8f3282c3394c01480091e3a054479094a501a64a1479b856b1e6212949b58254800f00a40048f1d1ca60a040a88f21294a0a943e686091e5e016c003889d01de3ca479580d3048a090c32784bf04d6058479c8f3111be1c1443e94f51e75001e72986091e5e00a405b80b5004e07b4003803904aa112479842a58026394c0048f1d05023cac0a88f21082e00a406980611b4248dc1d688cf097e06940d692e51e3e3cdc79382a5074205dc3c8952e875b020403f800f1e4e3c7c4128242850300a406980a31e520eb420187d10052034c729807305da000c14043ad81463ca400980091e3a00a405d8e53018a07cc14081a5035a067c78f8f371e42529417687cd246e123479896e31e7625343cc833907fa4b9447242ed8052002478e819f1e4252940d68f3701a6394c03c96f907a10a060518f2900123c7476a8e5283e7002478e802901a6394c040807f014e3c9c78f88252449028e00980091e3a00a40698e5301de3c840cf92251e560ce420a8017010201fcb76401780123c7401480ef1e42067c0698e5300c23b3a009c0091e3a00a40698e531e5a06ac0098f2901de3c840a880a32e7a004e01480d31ca601840048f1d1e5a06ac140925b10561fe400b8f25067a0eb400990f4802f005c0048f1d1e5a06ac72980610052034c14088cf0f9a091c79781f30076010479182c583ee00a405d80b7016a394c01382590c9e00e4aa584491e66097c79892ad1e7107ce00b80091e3a3cb40d58e5300c200a40698281119e1f341238f2f004e031490897171e423caca52825d03e63c8a123ce530086091a140c0171e5a002478e8029016e009c04080830006003c7938f3305023c8c0fc95e31e5e091c3e69237075a5b8479242478052034c7298027018a182403994a5048d0a0600680091e3a3cb41408f25067a142441691b121e90a060148f2d002e0a0479094a51ca6020479380110006034c8bc864f1e56099479c8705095e01dc3e687d51102224c42288c11c8e0bb43538f3b0dc63e044de42819ca6000c0048f1d02a24f9a00bc0091e3a3cb40d5802901a602dc72980270672005c79282810102020c0068f271e6607fc1628f2f2bc63c8c1ea94a51e42054416a43d5804e020479381ff01063ccc01480b72bc63c8c00680030672002478e85072e7e03d40f987cd0fea43d20f9ce530052034c05e80772e0207ca16ac13f24464ad2162c281001a000c19c80091e3a06ac01480d31ca60b1479480f301de3cd479084ab02a2535c03a42c58502020c79980811e4e003419c80091e3a00a472982c5294a3c842029298858b00a406980bd1ca636842558f2b06960d5416287d50fae211445282651e721c14b7d82ed05d617c4201829312624a8c35c95490e4d0b163048e528503002478e81ab0052034c7298061119e1f3440982c50502182479742c580123c740d580291ca63cd4a5280f31e423ca4202926e8503002478e81ab1ca6018401480d3119e1f3405e80b7016a009c6d085072e7e03d4795834b06aa050479180412e024b1c0f9cf31095e20d20a0c1f72639005e0048f1d1e5a06ac01480d31ca65514729802900123c740a88f21047a3cb40d580d3004e03143a8890104960db478f864f0e4a0c4490685b9002e15ac80940179ca600a4a52800901a63cc4a1d84a50cd2169c2bf40098052034c7298061004e031400480f301de3cd4790801711020b140a097170c163cac79283510ae63cb479881a1058e12943f94141858a005c91b8029001203cc79a80d3017a02ec7298da102820ce43a881f31e4a0bf497282811e4e0c4416a82c9058e3cec79686b507da1c9cb8585791e610b560f98f25002e48dc0a0833925ca3c9c014800905fa0a043a882c501de3c840698e5300c24edc1218f23001e099c4678907033a4f92162c0290af60022140c1f31e4a005c91b814106724b9479388bd005200240778f2101e63cd40698e5305423c8c9db85090af602b41648f2d1e7654bc3cc877d1e6e09262f985cc83e75bd40a0c0090dca5d0c00b8881005200240778f2101e63cd40698e53004e129426f89df2bb63cec79986b71e4e0b043f381a30b9d005e00486e50f9a00a400480ef1e4203cc79a8e530ae615bc7988f3709be068c0b082c71e56221c7964009ae863ca40f98f25057600243e68881246e05041248485048a005c247424980121f3444081411e5207cc79282bb005248dc0138f3501ea137c245801704860ce40c8414180121f3479481f31e4a0aec72984a51e6a12142b781411e6d002601380c502963ca40f98f2506725b5c15d8e53005213ac0b081a31e425294b7c82550ff600249e4883082c300a40698e5300c204642428f35094a05820f9c027018a5bd40a54161a5b6000c12a414189d6220401480d31ca601842488493094a0044a5287bd119d00a601482491e620f5420c40298a1e3cd401482491e6201b40a082d51e4a0aec72982c5004e03140f98f2702c23cbc02184ab0c12))) (q (ReplayFast.packedGroup 6 0x15e627e948088170f148bd885d0815004e009860d0af21a8434d8d6c8af318342bc8d728af7175ca9e45798c6a1834a14453985160ecc159450f9fb247747644509877a546c19a44858782064a1eac48507aa4b9a242c3d50e66121425fcd57091f1b146af448d8eb6055440288fc890b1ccc39b8c430e6a42946ad43d58e660f546a987331abe12145f28709091a2bc43ad88f510920c8409085851a71123639986a319d5121639b873318860c243978a530e6a356c52787310dd61ba4315921f2a3e121412b937706ca0da4af291ad2a5e4eb2242c7370e660dc46214419877a50fa20ac3bd044e59221b7c3b7061257941b7928d08610f5639a87370dce1bbc3768d59187e353c2ec87a727563f241fa8a4514861b2453c8b7e87a3022c27d94b6875b40847e8814f1dcd0d7e68c86cb1aa90bb636386c51a2d0a06140943906be0bb2140c2811496022c17d836302120eec152817108661dbc3d4817d0ea250e4a1d920b06221144ab581310b190e4e1d7843286cf2c0c3638ade86bf0a941408a4b019a06c41dd84330ee20beca4085630b190cfe0de920c85db0c44ab8428186c60a04188831505da483217dc71d0e4a0d9a176c1b104c610ba152c7af077650aa140c2a507760a0413e92b304c610c43d78625058b27cc2c642a58e9e3b72140c6b104fb1eb45258ff304c610c2123c631243d09161608e5a84870ef41878129287d080639795a883ff1b44aeb41f3877e50520cdc4c50d750586071921482bf592c940827f101a057a0a1c6c51889050614586c0827f0ed4ae840c98e461c6c1b240c58456399205bc4e1035e233a058c2df297902be071886a81472a9c55d83cb079e2aca026c3bb086900a63b8955e804f03949d74017876e47ea009c539137216a4682400980aa552a003c6f509fa1b02002c0171e4a5cfc0048339002e3c947298013000a00a479480f5057e0ae40038f3b1e4e3cc419f91792e6e1a3c33e95091e65002600b8f2500123c7472980131e420544002802901a6009c06280a31e5203d415f82b9057a001c79d8f271e5a3cc419f81ff094e01e402687cd24723c7a051c0171e4a00140048f1d0052028c79382010fc5028e0518f2d002e3c940048f1d1ca6004c79081510052034c01380c503fe013478f883f2601028e01480f31e6a005c79280091e3a394c0098f2102a2001405880ad01a620fc03987cd1fce3ee2026c3a128e248342dc9546802f3cac00282c71e5a0b2479d8029016e4b8c79a82bb1e52002478e8e5300263c840a880d3002e3c8c95a87d7114a09b479c84af009a5c643808f36809b00140048f1d1ca6004c79081510052034c00b8f23256a1f343fa80ad0672050a00bc0050576099c7944013800a00a40778f29057a3cb415c8f27057e3cec15d8f250162394c00997130f99004e01480ef1e52001c798800505763c94b80970e800f001415e8f2d05723c9c15f8f3b05763c94b77918c800b00a400380171e6200143f594a4800b001c026802901ea004c7998f21002e3cc40048f1d1ca602bc79280050f9a1fd491b84830c9e5c34474401380123c7427484e70025001679080af1e4a002478e8e5302a2013401480f50146001c00b8f3101a601cc12380051e5e467432797492b6102beb8780091e3a394c0a8804d1e52028c01480d30176031495a87cd0faa49dc42280af1e4e1c5c0b08f2c815f1f5442287cd1126013479480a3000e005c798802901a645e48c6864f0ce63cec79c86fd088a24242018f2d28a21df436e404d800e00a4079804d1e69028e003833901463c9402680091e3a00a47298f35294a03cc79088e71e51028e19c80af00123c7401480d31ca65b84791804d294a3c840a895072569013600b87eb1e61005e0048f1d0052137c27684eb1e6a5294009cf3b009a3cda003c0071e4a004c0048f1d0052034c05d8e5300c2031400b81511e563c841a7825d082e52940778f2328a20fdc79480a30192249c1c1813f04ca3f6c7988f392e021c143e69713033504fe0648013000e3c9400b80a30052002478e8e5302a23c840778f291e560d3c20b945104ba3c8ca5280d300c20e0c1328fdb1e724634382819a8193004c0038f25002e00a40048f1d1ca6054479080ef1e560d3c20b94a5129a3cecb6f83d08147394c0048f1d1e560d3c01481511e42105c07794a5035a3cdc4a6848d05f63cea00bc0091e3a04fc2cf813f05da1f34440927700123c740d28f1f0026001c79280a3002e3ca40f9835706be123479881411e4651e479381ff0191050601494a5016e02d472980271b42050479784ab271d07ce014813f05da1f3493b80091e3a069478f8013000e3c9405180171e52034c05d8e53018a07cc79381612e1d07ce0f1947282c307c413e413f8026001c79280a3002e3ca40048f1d0052034c7298061242200ec0028043008249047978f2306720b12051c0091e3a00a406980bb1ca6009c0628da10102020c03f80a7000600347938f331e3e01cc0ff83a10f9a51c490687f50b4204fcaa3841f26e9001e00980091e3a394c0b087d310323cac0038403082e3c840cf926e800f394c06280071e4607bc01480d30176004c0b087cd246e090c19c828124ee028c794827d1e4e09140048f1d03e651cc9b881a51e3d0a060048f1d000e3c8c0f781610f9a48dc1218f2b0026) (q (ReplayFast.packedGroup 6 0x48b294cc72f0ab54a5e09983bf0cba1c9419952958e4a1534946c28f0755481e02c9206a4ff0a2ca1783a90e321c8c18881c30ef64beca0852778e4e0e8cb1a468b875e0f7c876868aa4df2e2c3678d24940b567c36f45ff8bfe3c54502916ea4af097cb4c4da18d761b0416c96348bff17fc6d08f0a967331d43678b3892271b9c48950b78e5642dc740524f8c5207dc3245243899a238a72ec0871cb902ce27180b2a4831dbc3bb8438a47313e4b2a523587820ad2919d51508fd10061fb8ec108013d5e03e80831ead168e2d184fb2a9148c605f8a6907f948be8c08562a44b487cac849f58da627d2911c7270a9b15342a58038a433315466883c51921149627186ff0a494846077841b05fd482e31292059e4620b27eec6af1fb9480e0a084fd282147ee06684c6a3e7326c6828d0717963ae463451e58c660a2435e51dda2f21af28eac6010a4d47461d9828b056126de1de89b6a393053c41451c795be4ff49f04915811224528dfc07f2635427684e8754a30f460c8c38ec886bb0d743c84e7589c639d26bbcd7d1afe1a446bb519787f2439c8fe4b8d97262e5c3488b8ca32b120c3158b1aa1e343c40c7518d831e06642dc954ca1eb00fc06e815300e543c6a7f816ea147052c0d99084a037020415c925a9ef3020403e8f78897712ec97095daa0230a2caeb500586e251d27f9c7250a82150c9bb81f29f8b3f1472f4fe78e3e1c8c3424fc99f92349c3678b8c9f931b34b664fbd8e9617543094fbb845639ca104c63304111bc637884089f734eec4df4f65a3aa166279dc6c51959050e0a18c469e4b1b147924f3997f631b279bc6c5195d3cd63628c369e67232443981d11e66479a3e3c6a10f8e4042799d1c90bed3cc69018e728a63145c35185309e5f13f42634f2d85be0ff2795c409252a4a4a794c6f925393c9e63c86cb19153c963658ca69e471bac9fb4f2180b64c9a421d47d26810ba610d82290071076e07182e91086076a33cd20b0cf2095c18d4f1fa40a26fa5cec3cb078e2e7278ed557176d3b761e296209dab3eecadd90049da71b145ec4ecf8ea61632735c6250d5e395233ec3c5060e19f44ae4e5b95b21b1456e4e538d721c9a161c2c70586432a630d17904b20b74aeb4b2f965e3182723c5eb2951035e0ce80d6910f03c444348e583a223926d0c4a32d6d356e39696b4993f0204b28407981be01e2621c4e325e130fe1dd8e6a8977139425d4b7f895e5bfa56fc4df2ea10f562f883d4957706cc9284ab3817e59d2558c3752cc52a9e315965683fb07f4b0d4a5dacde59c2529c0d52c4d293e01e9646948b0b449174a438e9a57e251ac4f1289d01ae03595dc804b00c40124a2d80fa58720b7c1b902dd285635793b4941f0ed4ab74a0d8a8a55fa505c3152a61280634f933693f3138c9ae49df87ce48c2012c01d0049276e397954092a3254440749b9956209da4d3c4f90906159c33c91af2915267602b91f281af035c0eb494d834a58f2497c2972c7d091e1da83c12aa501a6034808903f2041c02b8039239606fc1ce8247244d24a602a844b08f924261d080b90176553478b81092a8d240e0dd94888f2f1c743cb4901835e1dfc7b248f9934e44ca477c38304dd2396aa1929523e92386357847891bf0dd436f48c587760bf4461c1e308711b7e3d486de9183170c4f248998e82545412e95169127426c3b590849113046c99a488789ee02c243ec3b905ee3f0a437c79122f20e92415d01b1dbd20a603e806101aa54da3e1c82910561f6c42080470d8e1f0a435c5e701a217a4b2145e78bce1bb47604867aafe130c068885d8bca54f241fc6e727ed20f61da85b902d645c241ac111063520b636086bb104b0b6437a48118ac21b72406c05929c12026311903e900b03bc0f547ffad4a114a138c23d05c209c23fdc28f04111fce02c8561238604da3f6c56f19fd1fae3578a4a8fcf41bc80681511d851ef6137879185b609623b1c37327651c063b2877a8dbf1b7c3cf46f1a3ca0d02345c3df0dbe42ea33ed1d112162444424885f10f246f4aa190f12ab5198684e91f481930324342406d84ae19f433b920b0635006e036876f00361bc438087910776066416f81c30f321d8c281866102fa4e4c94383750f791986396872f02121e640e182df0a06174490683a127263d04263406d85be070c3cc87010ec61e44036840102d61a2c33047e3a6ae338c2338d108fa31ebc3bd47bd85fa10e2036c2df03861e6438087630f220eec0cc810907b255342e8801b0de2149c17e80f480371e643c8806d0f7a1a3c1e186d100351ef683d937c80db4df43cc82df0a0601b4035874d2701006e00d8a0b231228323c8d37d05be070c3cc87010ec60ff40b5894d0a060ed40cc83a1062218ac4f987910d811ee626f93f28f6b067c0eb4791aa92131ca3d8f408ec70654b1b899c8e0316e42de86608de31e640e182df0a064694a448087272e58dc4e385b924f91b960a888ee8dc71eb41db93da8dc31bc43cd46df8f5210cc21895a10f391b7602c8f4108fd1a9e197949c8d4b1ab47ee468b8f5e42aa343c7470f3d1a0e99f879e8cd30f141e78c9e8c1b13c426345cd89421732305c25509be54e22ebc19500a2064a2e7c05700a6065a2e6ce932bb516a603082bb242116860868ed28b3f1cbca8d87268aff170c988457d8d82) (ReplayFast.packedGroup 6 0x460248ec6cf1529246648e89191df212a478354f9aa523b9c2539132a9ef1ccc3c15187908e214c8e24161a30623fc43c918709de3e049f581a302c125d639b8974a9c3119469254d7a3b250dc0a68f80a9a30534a6e4975860625d2321c72b0c8652a2a67d5d727061bb4263405780a6015c0cc54cd80724eec90f54cb84f20d3c13945b78bc616dc80945d98bb2186a2a1c68f274115062a0854326dd53263648b1697b31b3c5ec4b698d921b1c5b454c58d922a62a5ecca70d9e2d3a8e6c5bd0f5e4732a59d4b326dd52ee11796489187230c72ac7510e561a543478625281e4e84a5b8e5520964dbc9e1931d089a0c446d0536f8462087c01c52a981764aa2208c41126dd2106288918e8c9b1934347958d0e561a5432387210e362102a5bc72b0c4a4282a59c4490c8d52a62ac87269e5b06ec796464d8d2a1a3c326864908ee4eea694c74b07ea177c3cf4b8f971e1b3c69454a596961b3c652549f823628ba532c6cf1a3928be5328a2ea91718c49125489a9a60ab2a43c5b50ef5520e00f809aa8ff0b7413b547d8a7a160aa3dc5d7013658da42ec54510b951d60ee8432838b05240e254738e5a14fc39343f387e603421adc72506b6160aa1fc3c1056504d609a943ea89f40840a88ee6a85315cc3e052d5a5c606628c7c7330b86463a420c99d0ac50bae42082ea9d7b070c0684a7b8b0a338a461c8c30d423362532ca7b131d230e3a980132852230c532858517da34fc57d81211d7a35d4399920925aa35544a48c8a9d7b4eac5c883ed1d7a322aa1fc12d007133b61ba82fd085d0e4e1ec839281931d3c16882d30191174e2e984c30b55230e6769429118610549374a65877e1a5434790052c92095c5218a649187230c472c7530025230e12b942917da1a5434788c307760dd446f8fcf1aea322c330820b04e9230ea14868f19922bec47288c31ae923960e888e523ea322c47e88ff119a21e4a2391e71aaa0f0c517542b825600e2a14c6a319b13f3e1ec83751f9d33b667686a31ac52dce3648b72a8471b24589541d9ac61b245c2541b954e24c4b32503f876656d22d0c5a1207d4e7e2a3939ea82b026423e540382361972a00c20b2bdd4ffe14583a8a35f175c4f750bf829a42fa7f9d6b11fe53ce61e7918524d247a42e0962102b6121a62dc2f704dd302e3d781e700992feeb4793f48dd31ba437580d08cd32fec3348c0a872f01041cb466997f619a462d4c258dd2539427c93f697f73ce41e28bfb1849114e22991aea7fb0bc417c80d0a7f71d1c37387a2a38f44dc7c79141238e44b29f9c163275d4fbe2f580d08977164c25d53e7a6121b0a7c3d3e727de13342648f86a7df449c26a8f8aa7cf3e3489d84d122511b863a485eb0dc14b969728196a7cb0eec46f53dba41a58da9ebd61908f94f3e0df8582a79b5a949a852f5928e5842864d0c903be034407693f4a1ef06ec87b529585fa4bd24f7c9ef252948be4f7922e922b27bc48a4e5d93de3972502c9ef1409488e4f792228a9b27bc2a6468b93de1a2a912c9ef244942de4f790b6933b27bc4ce4ff393de3fca174c9ef05d1465e4f7919690cf27bc433488793de221a481c9ef120521ae4f7886a8a1327bc28443d193de0f422d0c9ef0b4143264f790c888c727bc231539f93de4e7a2cfc9ef0b3d4f264f79724a49727bc925400993de002298ec9ef26394f0e4f795e2814327bc05040b193de02c29ddc9ef28394ede4f796b89d0327bc74052f593de4bd29dac9ef2c854ece4f7961ea21b27bc88653af93de56b29d6c9ef2b3d49264f79248a74727bcad04a0f93de283a506c9ef14194e5e4f794cea72b27bcaa5537f93de55629bbc9ef2ac9464e4f7919287bb27bc1ee537593de546a9b8c9ef29ed4dae4f7950494f327bc53c535d93de4dda873c9ef21cd43ce4f790f2a00f27bc803488593de22129abc9ef2975260e4f78982a6ab27bc9ff41df93de077a97bc9ef25ed29964f78a64a34b27bc8d240d193de034201cc9ef007146064f79180a6a70fb49d553518c6248aa9a0c46b158d4cfe3638cdca67b4c24a08478f8f1e5042993c6cb264d2d763648b5ca66f506c97d48df8e96237a991d32319b533e6315959696af2d5c36286cd16b52d5e5ab8cf891bf27bc1f288de9187095c55346df93de1b7c1f48a052b5a230a99ad5f30d754cc64fe8611107d4c9e3628cdaa2d31bb47ed516381da14aa831d16922c6164c8314cd9a646336c3628cd8a6471b1c3658cf8a4ff0ecc93f50538516414c0a053118b7227bc1d8816b2622509c0979294a6370ed4a93531993de1534af68038a623249c18583b102d6173ca179170a61f16d42ea87210e3616ac35992faa6171c9c984c9ef261d4c06117940ea5ff1b9ca8952fb8baa51fa97cc9ef27f50fbe1f786ef0f394bc604b91d083ff09ec0ff52ed8e92514c4a39012a5d71b9c85451eba3d617ea143c9ef123e509c143854ca5cb55d40cc42d581be0b52971c9ef025e5472970c1332a9d4b6e2de9422846b08d415a525d8f5e0eec92e52d582423af20f9c13303e61c9432e52cb9d4e3ba42f98ee6a58b1cec1e7932ca58704f40d794dc9b0705440a68d828b771cb42dd52bf82661972517c3b5145d4aee26f848aa55b163c26352ab944e1632951c5d120254a8611381f2881b0f14ab4917a84330864206522d8f4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e546d0446b8a4e0fe4334882b158e2b245658acd08d6452296dc0cb01720bfa937c52711f1499e37687a0a04b1bb4ada4d718e921bb49b04225844a1a5c34e8d709e471c7c39281c3279d2d9eb309224949718c4ad691ab0de9273e3158f232bd91f4626193ec8f7b34bc3658d728dc711ac6a443b7845e08ca1bec771085a58da1bdceeb21120544812423384660dbe36486c70d8a2d9a119d26f0d961b345b541358522573200bc3b70e5e005c2de87d0802f04d43a8837b2bee1cbc00b95e50b1a1eb4525836f04d20df40c2841e826b4b6c4e786e302690886a828221046653fa371c37b076e542411382f7006e536c3de4135826a28541bd81352b0a163209ac3b706f604d419981332aa60edc1bd8135066604bc09486e3124644e41be818512d144e639786b1273e542209ac135061a0c2c371892306f60edca8487bd065616341be81dd03c6569489c8e9512d144e63d691390f5a1c8c38f8725140a440c723845aa27310c4391926728da114489c546d80461c8c38f87252ada160c0be85ef0b7245c23dec7bd0b1904d6186830b0e461c7c392837b076e1cbc94b81351b411b8e49186e328da0dec1349553a5a61632a70d4e11a7d51b61bd83b70b7e04cc94b92e10666556423e844b05ea0bf4187946d141a4b92371c37b278a1c7c1db892329b646b4a82858d061a554c391907b05ea0bf4371849508a2281437a86c2a8cb3e1c68e46e386f64f1438f83b71246536c8d683370b1a0bf483d87ad0e4a1cbc371841b28d11b8e37193390b064df40e185eb28c95866989866aa8cb51941be56179e92582a890c2790ce609ba316c4970c590cf68109121067a4362aefcc232bbe3062a32d4650dc5552e91385828c5b18b46ad830f061a552ab07c4792a75569698995a502954eee3978129025e0ca49dd87268ccf199c58d4f118b263c427d6d09b094a425a76aced502a605447d6560d963617faafcd60d2bf21284255914eac1b452477784a5228d582e3158e7eabff2c6c3444e7f9cfe4e7c01c55fd890653d4a1655bba90220b223fc03508fd4636014918d086933766828cdd0a2a33ca74ac5bf08f12b46add8e9495972b445638515159557e6778849d1de557b6a5686c0826b5564045844b026919be337826eabc71c7c6d055d1aba22bd42898ad6abbf145460f55cfab9e3b0aaeecb030d3e2bf209ad37502695746288851715b944e61ee95d09e1b5c4496380d51f193b3676686530caa44e2766d0d50ca2437a763cf0d1d8e194476647bd8f5a41ec3de55d99ce64e549c153e78a5613dc92580c327cd57468e586c0ab9f435425290d8ab9b001c35e55b589821aeaad9c2d9052156c6ad68619000e18c48d555ad8d7a1afc0459308aa7717fc66c437d876e0df43d68438a20b11e447c4f0d8ca63c3214cd09f1ed60a648654919a20e44142508ed6800b00fc01e80048bff24642ff47bd8f7a10c2a7cd5ad29f212bc2548ee0a9f33bac255912ca66753e4ad848f991f254ec9998ee68afb07bc2be9684ab633bac8a084a5226d18be391845a8c5b1c8c316862f026b04d41994a598d522962ad7c5111a5d54eea9d849d1dc1499e0679266ab5b450477384ad2251421e3a0837f210d3a167428eb2ab5316e4a0c55a3a77635ee9b589f2972b35ec3648b94ab431d2c97d559f85ba1e720e7d59f039d4c5e2da9316ab3f08dc9174ca3995e326c65392cf197532866508921194555fe507957f0071565e3648b0eab23038403a42ef8faa2114177558f8446192aac2d2972d6211d48c9558388ea4dd2abfc16721ee465aab8c0c50456474a562c9d7158955be5d48aaf201630daab5c43d0c1555a628b8b64aacb3e049479436a8571b245bc53ef8a2e34722f6c5ed27dd4dc62508eeaa6230b3c12c52bf9fe64afa884c22b0b7e192c0e791090c4e04c4a1541f3845e07ca8e9c2ad22f209ba538ce4714e1409e8e990268bb31e9c2ec40c9859e03221adc71f06b50a1e4b18286a423258c988452581ce1492497c0d5125d0926270824883b303940ec47b981ba1ee20f9d3712d6207ca829c3b320a53d5e16892109c8f1d247234d298f4e34a24d3c07f1ead1f0e22889a68afb0aec3e143778afa1af213ec37704f916a606f85a89ceb0afc73a48998d522262433c54510cd182e252860a8b9b010c2e642c781c65c1a013c1a3004d09260d1824884970b1c125555f895e5a2a0ecc1a303b14436876910ca327464ca825019876640629b8d6b126e140665549018a2a3454477b84a1229555763a687232aba4dd2240c05909012b4e234846715a5448e5a89122a9b70efca6d522b8c5a48aa918c0c12461557624b868caab70c243a7837104ae0da4397814725224d72aacc22d00b20cdaaabd2571301552e09a935d066d55162f6920c8bd721a42f593acaa83079c2de9583021258da6bac3b5033108e63b982ac844b35d43498d7a83e704cc0f9865d04720892a9bc4ef271151b6154946caa63230c626869318a154a627a84f7080154961818c04aa3f2bfc55683cb158154760e081bf0f3d4cee2f6933aaa371cdc39a8c4aaa1f55748fe5509aa0a08b410e94feaa0f21742a28e5920d9409e1da90e7204d54161df93c5066e04bc9ba54ff877e4b8c9ba8332920313bc48051db85a2476a610c8c318421a5c6114ce399c21a5c6714225844a) (ReplayFast.packedGroup 6 0x1b3c7648c2e994701645948ec90da250b40949394825b01644aa812d272a00e423a844d28c2328a096c11b08ba04b42ab8cae969b1b2400b811f06fe0174b5783b70b4208bc49383b10c4a0c2c2aa940f0d1e2d343638b6c969b2d34650c6c90d8e2dba5a6cc530eae23cc8c28b4d19421b247648ed58d8e2c7a650cc53169a1d5c47f887900b20c2c1d886d1285a4e5408483a707863eaa5a6c75711ea22a402c830b076211744aa8b4d23120f0c1d38109007211d460f86c719412d3636986c9169935de3668cc8998f0f1c1e58c0497f71b146634b5186160ec4534811f002e0cbc097812925c64c242aa462f86160ec40b5950f242116861858017044e0a2c03782f1203115563fd828f049a0c9a1d5c94723fa06fc1d34397898e1b02193c3a507fe0e940dd83aa814742e47799029072e422a02eced50b420efc76a8f97002e047c1bf855519b2004c358872f00ba089c493855b07f217fc31785731aee028a02ec3bf1daa16f47cb90e5002e047c1bf855519b2004c358872f00ba0874116832717f655fc1fc8b511dde4ef43174bfb8c62583477b861517f655b277bc6311ded017666c80130d62249c1fc8b511dde18bc279805c9f2f04cc66c8479025204bc08f8329077e0dfc2aa86b11daa1cbc4378f969fe7120c9a486ba9def120c279882c8c5f3bdc8a584ab22a9181e1de82b48b43161423c45558aaa161476a40a395a2028a2aac4791daa08cc113855519b216841df83350e3e16f43978c250c5e181caa3852a8c5f0efc2de90e50bfe35dc24b93f5013214222d0c233044e15541df83351daa16f48728227023e09b413283bf056a5a8c04c93752aba125c35b862e80bb0efc02e932926064fd202ed16300b915562aa83bf25323b522aac11f06523364315872f2c1a047c194832f02364afc00b837f0e5e09942d08cd907f21a3c315874d0e4e14cc33395f9182a2cbc5ff84690aa91686097862b0e5e29a43fd85a09f2f156cb064ed5823e0dfc00b8f970b7e0efc9ea4ad19daa2b4473e4f97823e0dfc2c64f678cda18449fb4eef9dde4542778d04b22ed3bbe7788eef094e451a778c4ad093e3bc2564cac926822b32741d41d0d9a1b145c3486f8c6621ba67ed55505fd317623b9582981f2cbc2348bfe9497292c1e783cb18b9292e5fe83c7181921be5259308892b125441643378ac239ca08fc3bf023d0cce4b1854d0b59047e199954f025246b41168a692612047c11792e1066e16243588cd9235a08bc23c830b043a21bc13b91db28aa005c39789b905fe03ccb064333823e4ec4607833302524f14116821d066e047c2de8cfd2a1246ac04380852cc20654390871b0936586267ecc0f278a08b419981290062005c117945507f20cdc89c80132245303e39196612a12008c38f8725023e16f467e8c0f023e1c9438f8cfd0b120cdc39196612a120c3c18685bd0e5e45dc3588e7308921decadd86031ecd303e1958227061e4b948b8809b01724832335c7ab210d0cde08f8585002e1cbc19b9455278a0cccb57821d045a04a43358e832a1202d406082ff181e3e5c13b4c0f818202fc05a8089181d3a0e018960a8cd70cdc19993c5045a0874b57874d023e16f433580890062021404580c101864ddc741866d20fd3a0e2c496190e424e4c92b466b8e5e582a19bc11f0e9a0cdc18680171d06542433594ef1f2f257c83f4e83823e0cdc98084970b0a1cbc2ad960e99fb16f4aca93e30ba254242289506866f33f419b907f2a110cde67e811f0b121aac2c287230e4a1d3424b9257066e336423c88f90c02588caa54cfd8d56047c33685850e5e33f2335c30d0e4a16f4a84801d010a5364335937699fb11e466c855b11f1307e0b585b90a9613142d84c1d819e3e5a235c5471ffd047e08f91ad045e0c2ca2a8232823f11ac08f8c1d068e115435d462f8e4a18ba60ec11f0c621aec293844b076e005c1fc946d2bf23362205c1d10815306e3568e82823f047c235d50914ea248a08fc11f08aa0d1c280849710590ede1178e72868f022c2289508823f0d1c50a811f08d6515411383b729b611e2235d3cf068d116e05d80bd0de90ede392872308b65984a844347868e089ca6d858c868f0d1c00b858d03e604cc2df8ff30d620ccc97a871f0b06140ca31947f0de90d1eb578232823f0edc11384fd023e18648e9411f876e022ca8486b70a4e515411390f1002e26dc08d83010896047c94b84b90da21ab43e085ff0566131411e818108d604e41a38cfd0e0e1cec60f95df0b2a30721a3c669068e1e0c67e4347921624344548857068e306c4df8c1ca1e30edc4db8227002e1adc3d8864b8566063410043b78c960edc9e2464b8c96022ca84844b252e13f42c690f10dea032c262927ca1e305f40459509002e421c3b884c518ca49f419592db0cdd192e38f808b2a12112c22b8023006a1acc2c193ed029602e404d90f10656192c1194cb3a856352a4cacc15132a2ffa337c66f04f1303e9f3960e97ff32cc60783c707962ffa8bbc279262209d2525c0890182292a66ed17719b920ae4158e729aef185c3078200844b08946bb4d278d222c0a3dec7bd0d8e1b1469353d58f624f529cfd39f2bb9396e72d86c70d962beaa36cb2f0d8a1b2c6178d31079e31e29f6c1b32b494f3e50a8232a73f1a8c3508afaa6c31b2c3628c2e9057)) (q (ReplayFast.packedGroup 6 0x1cbc0f9812914d20c2c8d69509043a08b4097948b023d04be0f98129061629a4a84872f26a104a61df81f300a2005c39781cd0402047c18490052c921d44121812f0252087412f8b6726125ab43b68938840307341df81f3002e08bc20a822728aa26dca6d872314ea54248128369142a1e942f4852723a6080432582e105464ff40c2827b26761adc23c8e5b076e1b141cb43b79f0e519463a8c2d081632921b4c1f329b607342c6422f83e608cc1178369076d07361df81f300a216240e6811f082a1962371c51327dd1966a5d8fc88c5b04d406795ba8c0f093c12981348bd34ce43f645df8dc634ba2d0c4fd0f351426390863108fa158a20cc6c10d761bbca5643bda99e112c9c143978fc65b221c5c56f0d050dfe519952283e70e2c11381f306fe0144a0787bc84b309643c8959e87170dfc0288fc903e64c021a3c5df07ed0cc69d3833083e70dfc1df81f306e201741bf85a083e707cc35843358046008437786ed05220e5a198d27b0f3d0ca68e582d707ee00dc8fd40958d9e1b2469740518716025420a805d0f0620fc028834713f901461c58095077a105402e87830c561b9c53a875300a2098c75a862d083101461c58227082a1e0c7328a7500ba33641de8095066226dc41f82b52d1e24a4028937508a223e204ac38b082a01743c1883f0dce599c3a38a75044e23ec55389fd184a4cc4228806b80d60984303406b8dce479431587470e5e01ac1948051244501ae3739667077a0cd42848725012a01ac2f493fb215219643b885ac91f720fc31586e704ca3ad424b8611247257d42f1877127f619642d647838716089c3c1830b124e50bc0bc85388f071e0c1c5841500ba1cbc1de8a271d9d20ae2f4953c8f070e2c20a805d0e5e005c1de8a27044e4a8409992bf1eea16fc38f87231fe64bd4a3e85b72a8a3192398c9211a21168639792aa8aab5744565438b846608bc1c58371096f0c249e24255808209521c5c2330c4a0edc4aa805d0ea61cbc1c583bf25551066973858c87171cbc62e90ea87130e24363891c87132b743648a8c86d318944aa872f23264f14225844d2bc50c3e3c99334861b131cb179266848708b410e8309002e1cbc3a88b6706d20d94318814724624d72120d3a9171d066ead680892612066c01c40a3933e028a11ac5031059073639783bf144d0726626869718950636135825d154d057e0af86c91aed057e5a786c5169504ee754814f1ff504b6b188e7c81474c24a39405f83a247aa02ec05d045e005c08f837f2d5e0edca07826d025a0fe402f80a31af22c0c5418cd118aa35fc60a8a8119221ce418383bf03e6352409d8b97046a5a8ca26827b285a317c36888651222530209dc0b303a207240e6845d027609ec52a944d270504ee1838c5f23de218443282e3115624444908c072a6e47a2059d54327a621cc368885f1432575a051c05f002e04b41fc805d045e503c34796af18a61d5c47a88ff10be21e40518b051926334c62b83c52ce645ec1838407039a537493181511d75028e00b811f00ba5abc629822f281e1a3c02f812d07f20edc3128ff304da11744aa80a3198e4624368942d08960efc0f9944d0c0e3cac0e3912508f604d496a921b2b32032c2dc948481471d5c4798853230a23ec4478c9b199e304c63189e7158627a485783cf23d20c1c96183410cb612c4059910a80bf005c096805d2d5e0edc08f822f281e09b4347845d06fe0c3460a805f1a1232546be8b0719aa3164183873d0d922e6cb51827b0712218442f8857111a21cc1a1840902a212dc2898d3280bf005c08f837f025a0c3402e96af076e08bca07826d03e611741c58c1507f218947f9940f0d1e25541df805f046a090ca26809908f650b4416844d0da2033427b850302960c3c1df872f023606040c693bb0ef61cc43d887830be2242c05188a90aae33942898d1280bf1b2459f8b93152e2cac5bb83070e72397c7e2805f0482242c48681c9047e217c454885712420d0c09d815e87171b1c654430d802e04b402e96af076e18947f9811f045e503c136868f08ba0dfc629875711ea217c45485550b420efc0f9830d046a090cb51944d013209ec23d942d105a531c22680cd0a06052c945830fa05e1062186c3bf18a6503c347875711fe21e422e86250e5e0e2c08d83350e4a1c7c186830f105604d402a80cf2b7616e40cc81c7158a10221c5cc530eae23fc43c838b05ce2654203438b8eae23d442f8b4115322cb45bc8b19060e0e2c647920902b62e24a958b828b43155400b811f00ba5abc629822f281e1a3c3ab88f3230a23d442f812d04da0edc1df81f30d92168411a944d285a1b448c486c71495168658c85a10c5f07fc8c445a19632397c59d917b164d15562aa80170d8e32aa2aac017023e0174b578c53045e503c347875711e6461409683b70c4a3fcc1368555077e07cc19a87250e3e0c3c2d08235289a50b441680cd0a0641b22aac017023e0dfc02e96af045e503c347812d076e046c02c81f3025244942aa45a18d922c64b29455588ba4e54a1686d1132a4622096c11f06fe16845a6812d172e1b3c697412d969a017411789270236005cb578c53025a18bc0f98d5f2412352a096c01700ba0edc1178927076218941858555169a5abc629940f0d1e1d5c47a88a9025a23cc8c285a119462d44225942d0da2) (q (ReplayFast.packedGroup 6 0x17a42b08e6108ea00e49e88753281e080439581ff0f621aac7f982438b7e1d2487592f528fa045463241ff86d639cc0948625078215ec2b0837704f619dc39b93d10eae23d442f85bf0056080402e872b2372031417b824d03fe090c183838f02b610740c942438eae23cc8c286c718fa31cc63b89f518e107fe39b875711fa233447a885f04861c840ff940b1a0e35ac698815b20f253f2390cc9318f2321c6348841191115ee094836b0ea608042bd84119ce64f44312940f0f621aac208457b8252255442e436b8ea608042c6413fa24a470c1b541299ce604fc2bd812908ee11d43f641299ce615ec33b845d0e6e04a22bdc13f1ce6189473284119fe6178c3a4950686d70c6c0e6413f882239cc31282010e6e19dc39587530f621d5c39087fb0b7e04fc3bd857b06d63994126811b2b761ff431680cf017a033487194d51e2e53b40c747fb8cee1cdc3ab8e7308ba399442147218cee08043a984110f621cac98d8e650af61cdc3ab88f3230a23d44248fd90e420d1c39b875711fe21e447a885f14d110464aa872b077610443d495270ef6574c19a839b07be078c0ee8177072e3d144a144119ce6189420887fb1cca0934add87fd0c5a033c05e80cd21c6449478b94d50b7e574cb1b837d08391fee20886770e6e08043ab83bb1ce6117431289551cca56ec06795cd051e1fec421c8f3230a23d445488fb14321b3c39847fb8b7e11dc23a80390ac21bce0b3920e882319dc02e83bb1ce61caca9384111cca093437985b90e6e1d5c4db836b0236483c0ad87fb0e6e1d5c65088f510be4a041a347fb8e6e1d5c42188f28de739941dd86251ce6470c89281350176033c17a920b29aa112cad3918d083b10ac13744118e560eeca9385b91ce625540b58c1f240e439c81387fb2c2e104420e8c6104dd15ee33b87370eae23cc8c288f510be0174732824313de07fca64424397f207fc5da42018af6080439583c1144e19dc2de8e730c4a00ac1bb91cd282609ec1218e652b760334244811b0c2e16f4242920d0b0a470a2bdc20107821cac51386f300562e7c13d8243050a56a4b5586770e6e1d5447a884923b2046c1dec6170b7a551c43342438cee1cdc3aa88ff10f223cc8c288f510be01741218e6513de3f2c5e295f11781090e5e18a7d176908062de805d0e561d4c4aa8e730c4a4734121857b0f4e289c1de83b512620cd423a8383040250b437686ef03be25ecb1180a104dd15ee39591cd0cee1cdc3aa88f3230a16f402e857b11de29d439b875511fe21e4479885311ea217c42489b7150229a47ec48ef9ce611dc23a8955076a439c3fd85612afd1fee31287fb1cca09322bdc72b239a090c739845d0cee1cdc3aa88f3230a23d44548a751239090e73988ef0e5647344aa857b048523be33b87370eaa23d4424872b239a2554739857b146623fc43c88f3230a217c4778a751fb2214c5408f3914a92a061818c631926559455c48ef8ea6017439589551ce615ec8e686251cca093489281352aaa23ba53ace650e4129a60ff8a5599a610345cc41ffa15e07fcb254a3380ba26da4f7cbb7176648fc5d6457ba39a16f41da816b183e4c5c90390f313de15ec8cb4a19970e2dac5c090b3231e2e62398c7311a31217642e8c3f0b720f043e88867275e285614282ac936f26dc4f3cbd91629277e3648ed4936f1b1c3648b0c934b1b1c5ea499f8d8e2ad2126c62522f2318412695cc932b33d42898d2291f71b1c3648b6916c62d944fa8b6e8fdb14f431289550e561d2487590b70fd904a63aa88f511520da409488fa87370f7c1d787a90c4a433c1cd843492f7186c2ac830f2c692546145837692735a7c9ce41db857a10140ed42c185824b5a493c74d1d0124761b488fb92421e0a094c3690d9224840944843868e08bc79c8d310d9e2e623fed5bb0c5a033c10295cc8fdb1cac392871f0c4a3684a6784c7019e58d23c1cd190d9e2e023b1c7270a6615441b443359ce6189489291c30cb21bbc19a82912bb11c863638b690d922dbc5a2923f163d1bce3d794868d7f4d6c3fe46778d1e503a335c1ad12a11966aeb942d0522033ca404347868e2ccc3638b3c8c97025c76245e985120dda2b2c79d0f3e159433b45cf8dce575a20ac955072d102e1fa83f2876f120ca7a86be8763173c8b843978dde1bb406843718f1a066a1b4c3691a221b3c5ba43698d921b1c5b043478d9e1b2463c43298f520f9c379430d8d8e1b14652422f96521b3c617422d89f620fa113cd3b0d8e342a100c3290619025604a8b6d0d8e2e5a0c6c6cf0d922b72094cb81023f1b1c5b1406b93be52b202ec11f00a229a41d8805d2ab6592202ec05d00d6014418583b10e5e047c915874714d218ac37394af25f22c6c75a82651f8d01ae028892700ba553c0c6811e80a3047c00b8051210e19ac3b987a500ba1d8cb56955a80a3047c03583090e5e0dc494896af082a01444bd950880d708b4035858d002e047c10e805c80d704cc0358201136e04a2035c22f044e01aa121d3ab0f4e54ac0dd8842845f017408f941b11f65992116c05104023f2210ec7a70dce599c975922d050a0d1a100d6af023d01ae08f837100ba1d1c3738f492cce07cc9fb88fb134a130c262806a83e71b9c99888fb2ccd07362a28fb4838b03442f683f5038904be89b9371225904a60288fc8823f) (ReplayFast.packedGroup 6 0x15bc1c58cfe98ef3b9477485931d2d2fd65fa849f095a3ab211dc1f900ba08ea398c3df0e6131d6a178723028131c69c1894329591fa626a919f0fd10e2e0df838a81b3036480d4c5d89ba132492a4c5b873e0c6a62cc39f2909303602180752cf6037483a4c07836a06dc67f46f5a9d2116c73486f497fb0a141594bf5a11a129c75547af83321ebc0cb447f803e11fa5ecd26d098d2f5ea74930697ab3edc757814f20012ede27784ed22692ece0d592c68e031ca43804b87976614442898b86976755a45b54b4b89ee1bd2552cb4b23be2e1254bc22b18b523ae5528a968d1b23ac3464bad8a064bf25cdc37524b92e6686a84eb21b5183e3d6860e972f1aa43b646298c52563a4dfc5c323c626fa2e9c5d3288d2e4e421858c971f08ac17b887d2bd2163411588428f5f06c440245d3a3c226fa1c9c4f7105906360c694bc86d71ebc0f388c5049e0e4c2e9836a9713071ca7e474f88ba4e82355c73926590ef63558623214a095cabd8501077a0f8c94a43bd84ae188c3a7872b0d56282cabd94b307791e062fa945b0f012a7e5df81d1153d2dde3a286a91d0e5454311872904ae545c505844926dd2dbe323864900b648925b4d5552b610f8e1f1814906c51d8e2b4938687d70c44a068b2d285e0fac5b1876305f24bc25b1c63102ce4c2417480990a71183ea2b860f1f09182e221860a85f705240db82fb28752d46505803884fb0c441ec83af04f92d362df8131240e19725a0c2f71f91174e3d7925d049e174c94a424f87760f8ca3a42098626093c8d494d304112cfe2348bd08d232fdc3488bf4967b0c44a064b3b88b64e92599ccdd1ad256bc6824b2d86220fb4a0645d38b7a15142e94b2b84ae3f7a594d5ad0d8213f40584b19851221aa58ac03d1d612c1e1ec89069607514480348899092217c4444ae5847607e49ac4235846a1aea564d1a90071285694f8a4e8dd70174375486b8b72396419a47d18776021c1be94f08dd72b2437545a187a21682398c7d123a10f76a4783dc8dd71bacaea86eb08220bdc31786cb26c21d6c47a88a90d8a4994105863b10d61cc247dc397207d21ae1dd8a1510d522268de88892b851bae47d929311ea0eec20882f710be18d49b0862f24ca082c03786eb05592b660b585b9235e509a565cacb141d2b4e4a3814b06325722093d2a5024e064a208c63504650dae208836b24192b367b8865b1f312b2e147910c95931a849934ac59fb22c2a42dc6c50d9a2c52375c27b10b50c9e14595130dd60c9a2eec3052a490fce3d38d290e960e5c3cd93910bba0fca55ad40d1fde01ba554c58f0c21087697f821c9533215442486391fb12a2e3648b109503038c85f41c99186072253ac05d143318bc50c4a6995b22b942328acc94ab2b4c5644a1997da1b1c5eb485b90b623ea4fac2fd05ea5114068446b8e5211aa4f7c72d21d519e6318902480a3014433c46df87721b7a036c05d00d9277e02e965892f701749a64901859624022dbc7490b6d0cd619a93189287033c905486b8b7230fc8dc94e70e2621aa48ec71d294123ee36586c51a6123be8058d0c90bb050490184c690b74d84362964b1e4d1f46145905314de40fc27e93f28ec70a2ca088aa90dd25732317c6cb1da518b658986cf17ad185e15f945c889b5a949364335810e022c2d74243878256a2094ce65005300a4421812880531d4c2c681290e562554739862500521d2c51383b50782216c3a586250e560cd47de8545270e0932014c129108600a20c6c6c90d8e2d12014c029031a16f430b9412831b090c33b805d0eb623d43b1818c805301740948e730ec61894a5b9573089a16f4892862d026a1f449f185d1017614aca268029208d063642f8369136e0d1c8058305031a2a643178a8a8ec719dc739812900560c443ad88f511521174312872b0ea21d8a226d1c3078218942de93f503260264a26847b285a20b422680cd0a06546242dc47708ea4daca54484392aa39cca5b857a90831b245af47fd8d9e2d6a3fdcd4b0fdb1b1c68a462f98be0f1c317472184ea0b3c8d045e9819e216a2bdc47708ea568a20ec5bf003e04c4972436ba9060daa208c1e70b7a0eeca3d43bd8d5659121bbce7f00721c9424b858286d7079c2de954127b509362da92a2848704a44aa8e730c4a090c23b84751af5090e3a982018b1a07fe39591cc827f0f0417b9570825304fc2df81290e561d4ca0789551ce6189423a847703fe08bc1e082012372104435585e91fe600e42b08242840304fc09481ff045e4f444aa87530f62080412686c71856306428b918f10ba30a2100cc2f188e315c6118511231e217462041ff8b0a04fe33b81291ce6117409f82010eb623d445486c703fd080661b851d188107fe6138921185104fe0ff86251ce6017439587530b7208041b58377282604fc3d84377825208ba1b5c12912aa2174117c9df045d09363638c30840316e473983b5005605ac60f95a7241d07fe3128e730252017433b872b239a07fc100956f049a0f041bb8a2704f61b1c6068ba117fa3ae4618424d840207fc73986251cca0cd4892862c840304a40ff872b1ce6117433b83b50056289c7328c530eae23d445489df123907fe39585bd1ce6255402e81ff0782504c5138b9f050a470cab983bc83ff017409489df2add04a61b58e730252255431283c10af6)))) (q (q (ReplayFast.packedGroup 6 0xcac27481d521ae029451c41d581e603c4837814721be0cac2748451065a09da052c0f120de0cac0698ec3040e1f4c40c87cd00c202940ea80f3219a081c76180ed1ed60b8c26989388f331f3c3ed964c89d343543e988190f9a1fd4103814721be3b0c03080f120de03b47b580f3219a034c27484e51732435c300856f201a2534824817d0f324bbc86844e98f9a220493880d92196576c213c6b721ad081e761806101da3dac01e807d01e241bc07990cd017202d46fe87e702a6271c7e081070ae615bc86a8b9921b6068c27484270f9a49c444082c701b24e3c24590d12196434c21d8763040e016401c44e99d8603c483787e702a63f042b981071e7e158402e9572828f3b0c0768f6b007a03c40698147145e436c5038f3f09d201d453dc56f0fcd13a650390d509da28bc86d80f3219a0afc761806101da3dac03e80f120de034c3e684e9119e06748244a398ad6436a517c14701e6433415f86d11d8601840768f6b007a01f4078906f01a613bc0d18a3924b249c41408f3f256203c4497c5730fcd0a067618a530fce15cc14090d489d31f3c3ed87cd028e434c07990cd057e3b0c03080ed1ed600f403e80f120de034c27482c7119e43440cf900d0122134486b85a702de24bc1d090ca89d313b427490d5236e435a504d4af133920be417909e828f03c483781470657068c0cf90db0ade40320a3ca0721aa13b407990cd057e3b0c03080ed1ed600f403e80f120de034c05c80b51bfa28e43f292710fb64ac487a87e7138e20bc7e085690aea051c84f856123524c741959572940f03cc86682bf1d8603b47b5803d00fa03c483780d30ad615cc86d87e709de068c9584a039d864364ae784ab2336434a4e3d06f1d861f9c0a992271f8126666de877a8e7b1cf41e586d3133114160b5828b0a09247e02e8bde91d7301c0f5421b843621aa436c3c1056a0ab404c8b188d23082c33b45cd84160b9c8014547a6d64aca282d27f123d13d63b883c1012e59f4aa3448da8b2566a21bcd2d0d8e35e21f1d2b927f10f8606e936687b33d2437442dd85ba45e4ae643d78c8a11e21e8c5a72be50ef627a8ebc875f1584ab9436b8ed640da1abc69117dd0b165e08aa103a22f9a12dcc9504b6129c2518eae84b742542578eac80374694042801a826b04d412d8b8e826b1fac31289550e56096c0148751296e0b145c9936f0a8e04d46d042c586ea2554a5b87510e56008401b82090ad20b1209ac9550fd6096c1ba83bd09062e4c9b793c30982116412f895506ea0ef4395813507c64a541b1837504b61fac02e8b930416149c72a86250e5604e49c3858d11f210bc21b81c70ac6046cb12848d1f522a6a162c03926d6512209ac3e107ca18941ba8029006e487c09a8357152d0a069c78491225e196c869425b86ea271c5cd82f706d500a61ec8375054a0ebc18896a906ea3f3c856828f2d1a0f641628433085e1dbc12d82330c4a00a41348b6e84b709f418883af07b242b47ea968d2d520a3c1468fcf11be0dd41408167058a33b421784330ede1dc41eb825b285a2d2c59983d12281096e13e8311075e0f648568fd52d1a5aa41478fcf06ea059c1628ced08661dbc3b883d707b20ebc1ba84330ede10bc140805d06225aa4b46827d2872280c131825b1dd644f484490b501ba23ac0a98fd32a1a15cc984913700b2173489643d78d1e0f5c9d0801287af53540cc805926122d9a162d0ad051a0c44b5483af11be0a047e7968d058a2d2ca168232858b0c441ba83d9287242b41468fd503c63974140827d07ae1ad416243d78ade15cc28243d184c6280a140d0ad1faa5a441e8876f0d720dd418883d92a1a0a021e8d0ad075e1adc1ba828d1faa0f64219843124920bf41e883af06ea0f6421884331faa0e1419c8177140642ac1318e2d1c52389c7108e2b0df60b2c27783d70efe21b211ac2350b55280e3a88b0685ab03e416a47fd8e923b022cbc5bd03ce302ca38963684e3082c13841f983f22d6c02e8bcb0d1e34144618cd9281e082c7ae8c2283f32d6c682805d179607e463483051d222d6c5018cd883f333645ad8d050252165c6838b5b00ba2f2c682820b24ca308c1da907303f241dc0b3831119b22824118872b2999165e66c8cdb0b2e326c00b8bcb16b6341494988f51092281c105928918d200ac3fe4a0796b6280e0948d048b2f2d6c6828cd90b2e04a41e183c718d20ed41e58c2306220e940fc8a0904621cac31292248b2f33642cb85f108062d6c682929311fe21e4399877d140e282450191890bfa3cac20386d1057e13bc2e081c70346038c9b395d700ba09ec5e591f3076a2b646748ed114f5165e5ad8cf11a0a4a4c47f887911ea212466c805d179634ec6bb831f064a4a243878301023631a41da8a2f0b2e33a26bbcb5b1a16341269dcb5b1a0a308c698cfd91a17082c0944d099d7e46f22a0c5410e4d2d6e5ad932299eb1d045cb4ce58e760d04a5f91e899bb0c0c1e592c896b733747358b5a99bb1b3c66d4cd58416503a669c1211e66329642488a91949331e1158128994b0c84387901699471e947ee4c6d979e4a246364bb98eae4a4c5dc4c6b9a1232741e38c6a97731cd46814baf975e2ee2650c237044600e264acfad1d6520d69bf814a80e707ec41a4005800a01ca647c727235204549e144b7896e55ca1c5c73f0f4a) (q (ReplayFast.packedGroup 6 0x229423886c50a41011e866909f00f24a7c023427f83da3b0c7b582e30802000c0f680a521b202d405e80bb01b24354034906f26ae433417188a104fe0b1e28a81f884ff07b47b580a521b2000c26690d70b46036486a84df05c602ec6fe96fb0a4a437486f86b30d6e19943938793000d01a67b58ec3007a01a43ee827e85034124b1990d684ff029486c84d701a60242103c6c90a4107b600182e301d23b0c8378a7b256e1f340f68206849315bc3dc900c840f0b8c0fc41ed9102000c06c80e914f607b4869906f01d6433476180a521b2435426f806705c637f437f870521be437410390d126fa193c33292cd0ab2513486b420787861014163842f13a907b676190d505c6034c02180750f9a029486c888115bd03662b58003814a436405e80b9017637f486d84e1000617cc837935501de3b0c7b590cd0022435406c81470ae2159c229414785c6029486c80d321ba293c38292c081b3000c00890d5017202ec05e80a521b2436c2f9906f26aa3dac6fe84cd232a435a008c0b9017602f405290d921b617cc83793551ed63b0c01e80ef219a0b8c00890d703da145406c90df057e3ac486c84d521a64334149829d052e427c865805b028d07b600890d7017202ec05e80a521b217cc83793551ed601f4761806101de433427082e303da0a5c86586b721be0afc37f8e7513f6171c9ad88a283db02e405d80bd014a43642f9906f26aa3dac76182e3142a238a008c0a521b217cc83780b9017602f49aa8f6b1d86138422180a521b2133417184bd0802225a001d0db000643540088f6b040e41bc01383e121ad009e761803d004e029486c84e105c629fc06cc0ef219a3b0c03e8067014a436427082e301a602f405c80b51bfa135435b86b321a6432c22594810572036441b925f107649c43f2928500f206a4806805b2092043c41a40d9852e0ae4033827f28f207b484f93c3080203640d481ad2092043c80642079d86040e05290d909c20b8c06980691142135c28f4069838e0b8c05290d9017202d46fe925924e2294c3f38153138e3f0408387510ad22b7c95d90d3087615844ce84b6804f029486c84e105c6034c01390d7088613340814027a1be01a486680ef20de019c17180a521b2009c14089651142227410388bd0db60922140c069219a03bc83781a3014a436427082e301a602f436a86d70fd2434c10388bf0b9609562c79480840f0b8c92c96f2804f3b0c83781a300fa029486c84e105c6034c013925b0f9a496452981531f820a0402c8561289501a603e8067014a436427082e301a602f405c8dfd057e1494450889f113a49c43ed88cf016e46fc03c81ad21a2412476183e1201a00f486b810f012213540a590d306c259548d493c28023000c86a90db0022435c76180a521b2436c171820700d2434a103c4e1008650ca034c2e300d24e0c66c406980aa435c07580a521b201a403c82a7028f4d1c11d40799d86095484f40698886029486c84e105c654e2008c0e920de068c07590cd00ce029486c84e105c6034c03496fb0a4a437486f86b721960ae480d801124b201e2008c0eb219a019c0698011087a1f94869925f00aa081a03cc2e3014a4364270848a80d303a48378067014a436427082e31142227492c81470fbe009a001d0db000601a486b80791ed6051e075814680f3436c00180791d85051e86682bf0572051c86f407980d2435c05290d909c2132486680ef00f1132617184e9114210069388a4e80f301a486b80ad014a436427080790f9a22f4269407985c601e2034c0a521b213841718401114249c403490cd01d603bc7b58ec300f324bc529406985c60af415f82b921a201a47b58a4f1d8501a686582e3014a43646fe80e91d8641bc26490dd00f22dfc87a87e7213e3f0415380688993437c05290d9072a1824869440185c6029486c80d30a3e13342648f6b21a603ac86682bf0801000e05290d921b61384171832b1ed603ac0748ec3219a000c29296fb09d2437c86e90d7072a317486940039d8641bc05290d905c6034c4978061114222749388027000601d2274c61105c6029486c8dfd0a4a5bec86f90dd0cda1acc0e6845a8657029486c90db09c20b8c069807d0ae6403403181ad0655134e308858f0b911006b7d90df072a43721f0cec3007a029486c84e105c659da195c8cf271222742c7851f099a0caa171c0a521b20b8c86e84af1d850cae30890d685c70b8c05280bd065619b4501432b85c6029486c80d3017a37f486f84e30656436c26990d32336112432786670ce215cc8068063035a3b0c27490cd01d603bc7b5906f0fce01f42f988231f82016420090d105960f82200c0b9017602d4873936b080113a603190db21be029486c80d3017202ec05a82e10dfe13a47b5805501d2439c9b5906f080210bc86894051f7e2402274c0a521b2437c37f82bf21b6138c069807d271a4a12269c0a521b213462558ec2865715ac171c0a52b9d081e22586b708fa432c3229479213d051e35b90ca814b03b47b58ec3040e4e740a390df1d8603c483780ed1ed603cc86680b51bfa1f343e7887b0fb602943cc8fc123aa436c171832b21a612b486e866d065a120c21d90d709a2139c25e432b8ac24674224839500b219ec33a92330ace2822171cec321aa3cfc253856121ba0f5c41741d58d8e07e2052c0f120de) (ReplayFast.packedGroup 6 0x37f420f842521a2433415e971080930044023906f030e062403440278022011c837802703023f02013c0491d8500466fe801121a6009c8068079017e0334761814f1f8201642b08091089212048da849b0ace188c2cf94af075d024600890d3004e3b0c806814f1f821584023906f00f206c482481b721b63dac28390d52b9e024486b844b2b4d024626684ba80f301e4013900d008e41bc6fe8ec3029e3f0404893df1009024603c804720de10b4013900d1bfa004486980911d86053c7e0946905a2106c97983ff287a2012048d00d1bfa56e402e80910e96282c1d783091d8502461b1804720de106c52283b5100a16f4034cdfd2685009e2b98f6b008e41bc0d98091244e3f040228079029600b403480db0a0e43540338027014a435a013c04720de06cc9138fc1008a251c824814b01ee00cc00180ad21a2069c53090cb059a2b4c01340ad8366052c01682d10836260c19d8c1d0e921e9c2d04091815a3dac03c80911f820114023906f0ae6437434a800321aa128ca9a90d71d86287c76682d309fa49e2056cf6b0022434c03c80911f82011406d807d0a0e011c8378dfd1d8601842b985690ade4354ae790db173254d486b808b089602b406990d10a8e06bc161805b119e0a643ec40d386764e1c2c2863f08f102b67b58fc1008a1d44023906f0366000c6fe82cd110a534c27e80ad01a6106c19d83a125ce52aa069d0d1120e06bc01340ad848e0b347b58fc1008a011c8379049032e06a42de833b21a2241c013403d9d8600f4283844b0892435c86a80a5ab9e54d2048c01121a60174047c107075d01e600890d304ee09bc322805b1d8601e47b5808f099a07b423e408f807a5bf43e787db01b6024203cc50704ee3b0cae7826f1e4215847e08049829e051a008c4d11ed6135402480790022023c04590d7087e11bc02e854f005a00744c6813702423f02047cec309aa036c023906f00d218243e787d70fb6229410388e280233b0c7b5887f002101e676190cd1ed6100426a87dd112e22844718c43052e437c86586b72e62435a034c4e309c2437c9d190da808f3b0c0e387e70ae6071c53d8b9921aa054c7e087e7020e037402e83af21a63cfc0218e93271d009e03e82910d6e0a4c86f808f0596209a008c7d7149d000e0138f6b01d64334761806921b6004483781a3014a43642f984e105c6034c02388171036206493888a5193e5bec86590dd00063034b20807521a6427c01d8645054e08ea001c003004e3dac76180eb219a029486c806921b61384008906f0346011c40c8c9f2196081405c80bb138e0c4404b8290808f009c7b5807901d6433403490db002241bc0d180a521b217cc00180d3017207640eb840521a20d644e3402780d2436c008906f014a43642f984e105c6034c023851f113e1f6c048803d1d85004603490db000602f405c80bb26aa03bc7b590cd02063f04008880b004e0a4c14b80d9219641240d48205052203ec9a7402780221f7405c80bb017a4d547b58ec3015a029486c93e12486434ca4090d68023040c7e080b9017602f49aa8f6b1d8601a486d82e324b249c4529814f201a15cc86a80112bb6009a081c06921b605c482481a90006040c0fd80b9017602f49aa8f6b00fa3b0c01e80ef219a029486c806921b613841718a4f1e1a1f3c15e82bf05721f6c86890df21960e7414886b70526490c86b4103817202ec05e93551ed601f4761803d01de433405290d900d2436c27082e3213e293c786829d0f9e0afc15c87db21be432c9218426815b163c03482e304fe3dac081906f1d8602b400890d5049215cc806832b2c720c2c824432b8802202a185c0ef219a3b0c17180d902e223c4184c14f1f810926034801121aa436c0d681478ae64032056c10320de09fc7b5806921b6051c056832b07c24354013c02721ad051e05290d905c601a486d84e104fe3dac76185c9080222fa081c27f1ed6029486c806921b6138400182e301a602e42f981a302064344124900d0612434c2e488bf0ff220540a3430989aa1f844d9410380d2436c0d180a521b217cc0e3827f1ed6034c18481d71d861f9c2b9810321a90c2603490db0346029486c85f300fa138417180d31026206c45e88a50b96147c3bf84cd21be435c35b82c30656233c03390d484ff029486c806921b6138400180b901d603a4866906f0be6068c03c824921a210140ec8813117a1722124c11106b2052a03cc0a521b201a486d80e920de17cc069900d0fce1ed440b927100f107b622590d681b3000c391871f0e4a02ec6fe8293052e0362034c06921a6029486c8ec30ad64354021956a80d3029486c806909be15ac86a40d9a4ee432a03ccec305c64ada034c003014a436405c80790ad615bc86a900d01b23b0c0348a5b20de46c4302894d20920e7c62c81e30bc6558a06cc003017202ec7618a7b029e3f0408580590ac204dc0f1830b06120fda03cd0d1016a02f405d80d920de4d5c86682bd00f23dac761803d00fa0b8c069856f1766403206cc0d91d85051e7e0805d02160eba06cc0a500d2436203cc0a521b203a4761906f00d315ac12490d4808f029426b90d8800707b47b580a521b2036486a84df00060b8c05e80bb016a3b0c034906f26ae433413f8147008e01e4869864519b101e605290d909be0b8c069843d149e00f43e787d7103e))) (q (ReplayFast.packedGroup 6 0x6d417d432b810a1f42194c3c10c950ade06682b6861f0694b1c430b81a62fda184c1bb18b10b8e3a6837685bf1d1c2b242d380824ac2028c68100a10b36312850885971c6c18740b38e7602ca163c3bb23190b0e3d486de856f033ca9442998c5621ba0e7c629039d09360ea8cd9049a0a64a5b89550c4a0c44395921f26de00ac0fc812916b90a6612683110e561abc7ee8773209655843128b6e849b0934148c6af20960de43a2872b0c4a2554735940f274203ec5bb860718e2112c5a8428191861d6a126c1f9026a09fc4618cc7050209341058e65177223cc8c286c916be2d0ca488b5885031b24598427fa67e07e2126d4951081092608d883c83ab075460c42478d922c7211dc8c32525081e3d586a4840b0bdc43e822b2bd107b64d28be883d70c0439340a586f22dda013c6e70e8e009c05241e5819e131a0efc7490e5a4f3464641b98c2a2f5a0c7cc890d8e31ca0bdcd7f078e334201ec7a70baa4bac01e404581da063a01ec1df008a5674694892b0e9600f49878fbd0baa1e9c0dc817b049a43243bb876283bf17542da92ec83af2b347d241b98baa16d427884f7266d05ee2da85d50a8a16acb03817b090613145138ed90b761cac00986b12b4e33640d7cd9d02eb39142508e3a8163230c03c80b1086e048402340b191863502022c0b10e96568449586ed008902c69d581e5036a06bc49585d502ea02c416f84fd124a0fda0bad2fb0e3a581c0ba87a72b8a4bea0d8c6970d3607e20d7c5d5208617542da90f925d906a684b909309423aca0d3c3972679067602e8186831749940c3ca9d0d8e2a8a0b6c0290dd5057629f9434828f051c75680e31db5051e06f80dd20f9040e756814d1d1d03eeaa8864881d71cac40440db8ef61c641d240d98dd2544a06bc1d3081e17ea052c7a90e561b9c19492eb0e8e029206ac6250282088c11b816d098a00e2069c9b70c5e331c5f640b790b62fb2052c5cf19f215dcb1a409394ea023636386c511de396a03ccbeb06ad01a63a08e872c262e5c44c805b26d901262dc8504808b077c01ec5d525f60b7c30940278f52231a00ac5eb0ff9004605d82d32d25000e01e8fc11d8600fc0018011004e4364070856b21b64c840344003800641bc9e090d5002a435c01e8fc100224364ae795db11161f5c761803f2b21009e0138003809240340018573008a4354ae7801521ae110c92c804525764362001c045000643642f980e5034600441e44049807a3f0440a8ec323621f4c02440459d86037401e8fc121ea1f4c40c80790a4d000e86d856b008a573c86d800326bd011686d856b21aa005486b803d1f8215bcaed8045201900560468014808b46cc40a4015a1b200548698011008a1f340694045802a434c44087f515be43542b5806921b5005602280151ed501d628882c680d300f47e080110ae65a5c806404580aa112c008946f2d1e01a200ac03d1f82004400a80d50ad615cc86d900d035a203c8d887d314a63b0a00ac015011a436200acec301b6035c86a84df007a3f04022844b0022296c03a87f124761f34440848b002a0364806856f21b6029483780b7209206a4049946711e205742a7858f05260e1489284790af21962052c5f3014902de22590d501ae036c008803d1f82011403a84df0f9a2204245801501b240340dc856f21b615a4033807d0116000c4a380eb09fa034405882b7016e4342075d0d509be004401e8fc1008a036c03a87cd11021244033807d21be3b3486e80eb21a20b2c05b40eb9bfa4e1c31f8cd881b3004452d91b1129a143482483d121b5035e28395ce81ab15ac86d80d509f2000c308858f01ae58a486c40d7807a3f0400884e10ae6403433585190be6144406b906f02e63daa06bc07d007a3f04008800301f206b4914880f056e1fdc72e87db07a641ba06ac56b0906112c00186112a56121c8cc847b08f2436402d961302522cca046c4f1000614aa03cc0110be218040eb81a321b5012601e90f51f8100f603c85f1002200f47b5818102f241bc824819d0092434c04690d901ca075c40b927101a759ec761408d807a3dac0c580d8809300f47b5818b00f2035c01e8f6b030241bc0bc9049033a01e42f8801121b203940eb881724e2012476195cf256d0126761803d1ed6060483781792092067403c85f10022436407281d7102e49c495b803d1ed6060483781792092067403c85f10022436407281d7103212bc86e85611e42012201ec0790be2034c8698ec3007a41bc0469049010e042407590d9014a573c224880d23260eba052c0d50022294c05287d321b6206432f40eb811a41240bd80d980f2035e6fe855a811b00f406990d3011a01e42de815b032a0efc3f9403d81a6434c02c80790c2a436401e946e81a7034c06a8ec281a701e406b900d08ba17c400880031d8625c486c861520de034c3da40d788ba01e42f88011000615bc86d8ec312e2436430a906f0346075c069c81724e2294ca588f3e815b140c06840a581ca004452987cf0fa61f6c40c94a701ae0a02048c303230e476203cc0110a4e01a62aa90d880931f4c06e8011256a427a023c0471a8e2bf2023c6931a4d004600890d9008e009e9e0906e8023009c86a84df0022141c023906f000606040b981891f82412476195cf029e00fc80681b3009207ac03481a90ade436a034cec300fe) (q (ReplayFast.packedGroup 6 0x1e096812b010e04c4984872d078216fc3bd81790036251c0ef853d0f62096c15886c1287e56b4179817d000e1d348d482e284b7077c39683c10b7e1dec3d8812d02e2006c9438dca825b14f432e8313089e112423a8023006a0df400b85850036251c0ef872d083a04b43a6947d037a356c9eb839f02d60e8c2f7927d087e260417b826504724ba2096c41d0b0a0c4c29e865d089211d41be85870036251c358801319b204b40b982f7055e45e47d7412d8a4e04b4201825b15a215548638f152076012c372441d8a7a1974189844f089211d4225802306fa005c2c385850036251c0ef82f7083a251c396874d28fa06f46ad93d702d649f4aab441d8a4e1ac40098cd9025a10743759425266623f412e88cd085e15543718ad11ac62e24692442fa2e645bc78a9119207643bc04184e5007e037c0a785a908c22bfc0d685fc883b149c5998f152076053c1b3431386fa14f432e85870b0a006c17b831308fa08ac2938947246a04a40b98b3306ce103e1bf8bd486271074015831286fb16fc2c3858503be0f04396930c862714f432e85bf08fa04e420e902b0a71077e00d83c10e5a161418983230b7e57541be81df128e103c3d7841d05460b34b3285b70975103e0ef83c10b0a16fcaea90e10e5a006c18983230e92017429e8131025605e4248899d051250fa0efc3c10b0a5754396801b06260c8c02e853d169a58140ef812b038a12420efc5bf0b0a1d2402e81de86fb0f042c285bf2baa4384396801b06260c8c3a4805d0a7a0df45a69605055200e409581dfa5ea431463290f727f6077c3d1437dabaa1cb400d83130646161402e83c10a7a103c1be865c881f04c4095817905f612421bec3c10b0a16fcaea90e10e5a006c18983230e92017420e82cd27ae27bc08a831b19420a24156435b9ae2126a191c05d27990c4eaea828b07824f44189942f07521c8c3c74313a22e0aa42c285270b0e4bfc01580130d62006c1c183c10b7e438402e829302c60c4c391833b10ba050447d844b0c22025c8e34313878216142df90e10a7a1cb45b18fb485f74a9c15a42a9806e07163198289097504e6a0a865c811309b41b2401b8ea214f402e848b06220c4c18a835b02361324044808b272a00e42c284510982161c0e2820b0036071c98381390b061704154845304d654ea154c5bf11f233640fc864d081e4cfa09cc30102720d3447c83d102aa2004403884911fe0c8c1408bcc80370714264848b06260c54044808b007211442c393d10b7e14f426284c70b0a1c8c1e0872d032a0a9c15480970d7a006c17d85c125360df4860401b8ea24e1c00d858285f7122c39181c50a7a02242648313062a022c01c8451098a131c1e085bf032a0a9c35e80970552161c9e8858505f605241bec34d072e10bc3d842fb89161c8c0e2853d011213241898315011600e422884c5098e01741ad83c10b7e065415386bd0da24e542c284c1012e14a4154820b27a2161c08d831106021d442c1878d06fa0d2c21788f908be0bec1e8437d86c6082c7c9826b0bfe0f4417d88c306f90bee64e8c6b179a33cc0e8884a838b14f4264848b062a0d6c1898089272a022c01c84510b0e4f442df84c5098e13042c287230ea20f0442184970d7a0a1417d834d0b0607141519357032907161e082b50302025c0e283750f610df63ad91ff06422f3c5d787ca85f70f0417d82b5012e14a447c8cd885f70f04151819506fa0bec402449781160f0435b82ad287e55540c08097038a0bdc3d8408986b61584044445f9186117a044c4c909160c4c18a87230d82022401c956d092e01741ad811b0602161c7dd80130f7a1d6c47a884906422862264c13106b512ee35e8f2f0d810d6e1ad848b0622107600e83c127a2026420e903109ea2ff4433435b8b0a122c18a831306221c8c1e0853d097653ac01c89d3272a112435d86c1050a16fc9e884f5141a4b9415184c7090a1324056842b06b609ba264cc6525364312263c31506220cfc94d920c8977122c3918313062a12ec1e0853d0b7e19740cb9395054e1b0225dc48b062a0c4c29e8087007212ec0de929b0892197225dc48b06260c542c283110e460f0490685bf27a221ac2c3819b0b4e178c36082a7122a06640f187b088bf1d6c22f88f5109231b2245c5bf0976122c4f9853d0ac6016c16644bb891627cc3188625097611f44e944bb891627cc29e865d078253ac396855d00aa1dec29c8bfd287e1ae41e084f5141a107225bc2f729e20ba2245c9f300ba1d44095848b0b0a0bdc3188633078204c4248d0e90071122e1e0853d0e5a53c4098930a88f7189cab64427abc25532207c75b11ea23f442488cd0bee109c0f64015881e1d249da80150dde17b2056c1b7015911c636386cb18990f3687683cc88df1b2c68a446b8d9634fa231c05d0615114e739826b27410726a98869d0391011e0238b010b4a2be221fc0c308c62eb221ecc0724a110ee723972a885b3ff4755814f1f65109e944818e883f1b1465b441b8d922d52207c0bd01861bb400a438380ba0e0a200c70907ef230c3ab43e1933e2ae21e9d1cf11ee3f64348875687a307e43638ac68793235466c43bf8b9a503a1d0c3cf22250e76312846b2bf90dde00b818683532fd40d44361876a16fc29f942702d649fc90743599f7247621abc73723810cee08a8c5a85f7) (ReplayFast.packedGroup 6 0x6f40db81c1134e3d1c79e86111eaa55f472b87b91eb10886065874304360024394807f00fa020411084fb2be617bc01a926d06460cfc7a58f4f0d6e0d2449a42218e861ca44d394850a361c9c11085ef0b0e01743d282870c4a295c4f189971462334c4a2422180fa020c28184ff0c563e8c7ca8a1d27e219447b78fa104ca3e2a10dc009043601ec145920316c628b210dc07b23a20a2c516816327f9032e02483c10e52032c3d29526819716e400483c100fe01f4040806d01963d2cabc8f5104361b1c154421b950e0f1c4e640cb8436032a036c06d13d1086e2d380090b721ca48c8808300fa1da47c540cb82d2161c2dc800900f6542c262821b10ce0a14065421baa1613142dc80090e5246440b4858700f6032c144821b02e20be402b421b85d213d2065c3c105660ac43d7949d065e0882004c3c10e52032c3d295270012032c3d2805d04364f44143c299050e1b2c509428780fe020c143940685331b2c5084287850e1b2c4c542879176219448b86cb1385086e00480cb0f4a017403f80831cd6272c5208997122e218c9e888b9280e28c2004c0cb0012025c04c83c100f605f6a17828b06320ea41f881a6828301fc041808113c228fc0c782271d6e5102065c009019605f41ec821b050e01fc04180810d8e05044ec421b87820024065817d012e026410d82878d8e285a10dc07b00fe0204a178c7505161c8c18c8a352b5a413c1d48b29234a41042f9905082fb01fc0418a5f13d22a1c523817d0b32170c45c890f12ba26f4188942e819700242dc80cb04360a644f48a21150e07e4288828707860f2c1e389bd2a022732143c5b90436025c04c807f01060204833904f20ba0a9c15182d707ba0a1c27d81c3276d0a6603f8081009201b414c837d209e417415382a305ae0f76ac0886c86fb145c28a89f085330a6428a82a994520f1c4e1429987821ca403f80830102419c82782a30d6e549c82a906b0dfa416c3b39068843728d441c406d8d8e2762004c37d0f4a0024036816502d2025c04c82990d761b04144891510d501b61be87a500fe020c040806d019605f436389d9145205064e18141142505f603f8083010227a454389cd148e05067b294408197285c3638a5e80db00241be87a50132059c14c8140801301b41be87a502fa026410d80cb06fa1e9403682a7173e002415443d9950e1b1c51442a98f4a05f40e2c16f0c221ca43a190c10b062f64066820c80130aa40bc817f012e026403d816302ce036499e80092d4248bc59e81c513c61b2c4ec41c5838a0e8e54386c514ed07160e282398d961b1451041c580fe26d45188f831481032e1be87a500da0a9c5cf967e80db0df43d2807b00da01be04b80990092058c0b3828b00de0364154829916d101b61be87a50132071401a8631098a130422b8451241a01b415186b71836032c3ae87450745032e262816f08a2115c0be858280db032c3d287292b5a57343a0806d0d5a4e020e2c07b06fa1e940be817302fe02641e083dd0472071443580390c2205bc25d918b248d071604b81c523ca059426183d90c310f760b9817f01320f04394828905461ae401c918b022a1c9c3ae87450e820e8e3af95e686fb05fc394919086c33b744be432b92e61b2453642cd859a254a157c2af2c760abc0ff832a855f0e8c1be831300ba0d841ee8587055d0f761ee898b010601fc4538465130d0f76041807f280e22dc45591d712661b1c4a54361932624ec2c38a2b13ee0484509808300fa0d821d1c37d14c628fc00b858703da089c49f812123d90df6ae0831286c314442328557113613620ebca1d00fa02040eb837d1ed23db435b86511ee5075e50e836100fa02047be86b703ad0df603e86530caa3e6c35b8f7886c3020c03e93731edd0cae53986c515050c4e54186c714490bce1dd87a92b510b36364899a855f28443638a3684b70744a2341938d961b34375819316a62d1458f8b65129e1cdc3ab88fd119a2a345c3941e8327001c09cc6cb0c6a336409f81390dd61b3435087c708d21d6c385853511ea23fc36288d310be21e431e820b185e34645b5804907823f2c63c413f8d961b1468841398dd63c9202bc3c10b7221b402b886a82670d84a21412d8e5a1632003c37d0036064c09f80070b7e0f04096801702661d340cb853d169a197400d872d027224a4227814127ad064e00385bf078204b40c9842b27a104ce2df83c10b0a161c0ef872d0ef61ec409685bf0782001c396877b0326006c212842b23a604b400385bf0782065c0c9872d0ef610ac29e865d169a0b3400d82a70d8204fc494412d825a161409585870a7a0f040038b4d0b7e077c396877b0532050414592030f62022c1ee8a6e825b0df400385bf0ac216141e0853d169a04cc095858703be006c396877b05320cac29382f319b2096c157812d0bfe15cc2b8856b0ffe404c0e2803884b716fc2b0872d07821dec195842104b50bce099812b0b0e14f41e08007169a006c39686290c8e00e418d936302590abe00d83c10a7a1cb43a68d5b063607eca44425b8b0a161c00385bf0a4e23e4a7c856b025a514c7b340078b0e001a096d1090d61001e096817102f204ac09880870b7e077c1e0872d0ef64c242c287b1000e10a415882b523a235bc25b828504ba09ac66c852701ea290c433920d019a20b4add84510bfd))))) (q (q (q (ReplayFast.packedGroup 6 0x9c20180db0d96262c1108a12813b017405380090416027433b806d0eb5029e07480a70d921b3453640e980da212400481290416017405386c922fe266a053c06d109200244a98fd9063e10044ab4029814e3b7448b8028814f25fc7ec89a28137217c424807f01021c241c7831f12fd01f60048193053101b602e806d00fa0b32036c00700d901f603e885f122e002418e89c30d9e256c3658cc7051101f603688b5109201fc04181eb00fa026c1058325063e046c3879443014e1b3c2cd8a12814f01fc0418238813701f40f5800900da22d442481290b7e4244074809b014d03a61da807b288605ac60f81310256439c946803880fb07ac004806d00fa04a404ec32b01371b34365896080fb117418e884900f6082c0fe805b064a0c7c7ec811b06020a1c1958475013a01f404d80e90b7e0ed441e920f1596242425d407d8012230c322872d010601f40b68fa11f1e1f0c2fc81d706aa190a143c00910920c7c3868fd911a61b3431e88c312ad08e62cd896a83d7009c2018049004e01b447f8879109207ac1058ab50e4a0c04391832112a2500a0f5c849005622d418f870f0472029e03f80830b362902036c06d142201b40f580a68443245c02489c283d7020c03f88b5280e217c0138403142601244e1891700ba262a053c9610d922882036c8ff10f20024365806d014e07ac09486cf12e507ae041807f116a501c42f8849004e082c367896b00ba254c7ec8917064a255ca4f895a814f020c03f88b500da501c42f80db0416029a06dc027080600240948a410092017414440a790be2124053805d01b63f6448b89b50056268a06dc8b510be009c03d8081132e25f40bf917b01aa25fa053c0a700ba22d442f802700f601fc040899702fe1cac3128237044600ac2a6897f288226841c7874b03d5029e036808300fe22d4a03885f004e100c18e89170d8e029c52080490511029e01589cc80db217c51886cf12ce01744c8891700562712013c0270012036c03680a714da1bac11d8a8700f64f92053c02701b600243ad86770456029c4bb40278012036c3ac800900da1cdc3998735143a009c014805d11222682014c05d12f9009e0048735143a1ccc39b806d004e00a44e089a307be1b9c4344029804e01b40048735143a1ccc014889113a1009e03f8081122e218c45c82871cce082c11086c500121ccc383802700da01fc0418a771482410c2e0859c8443002439a8220850f245c43188b900121cdc3838027038b01fc041859b1361009e0048287004e26f439b80db0eb1009e00480db05520024013806d050e1bac06d807b0a8a1d340e28e650c4608c460f90b6838b071400442a99d462872013c00900da0a1c375805d0ea6009c4cb830b198e1b244a94027801201b414386eb01b6009c0e2d1831369009e143800900da1bac06d81c5198e027439b8027139a245c1e98860804f036c03680090eae1a5c0138a1c85471b244ab41c58012071450e8c5303621d5a0e2c00923ea01fc0408a7713a2071473242878012036c140416d810601f40408fa10d6e3df206dc06d11ea217c06d828702d90a664da8fd9132d0a264968996841b22d442f807f010605fc144891704190a2645a885f138a245c0bf416d80121d4c536816d139a245c231428780ba23d442481350012266c69889bc8443399450e420da80e27220bfc07f01060a1a06dc8f5116a217c036800900fe020c11086eb05120a6402e87a901b600ac10695d50486245c14340db8f5201741dc807b132e245c4e583df0e620a2c537817f01b50a6600486eb05321b1c50d4299851223cc8c2805d05321b44151897d13420e84015897e85470a2447a885f122e00ac10642998c4a0a2447a885f054623d442f891705310a8e02e807f010225f44d09011072225fa14cd41104190a2636486c712c10a1e4c894071325088603686c511ea04d442f805d132e245c01489ca843701744d0420d8d8e270a0e2c20b1ccd002618982af0b1200220dbc2e70e79027604e89568283048466e40cb8242089a004c00901962584363897681971b24053c6cf1441027636489bc801b4e1432988d880131ca4041807d01020024065821b036e07147bd89a7001a33fc7ed954d0612045c861400d841a00240e289a700fa020c0408f7b043600347c8952f1205003604181c500fa002404e8fa30196086c4d3816f1e8606dc7cf800d0156029c054877f13da274451483c5028a1b1c35f409d841a032c10d8009038a269c0b781b7010601f47cf8f2d1f221d0c2c3809d0b06152490695750a5a3d8c7ce85f30282299a04ec08300fa269c0b78f4301023dec412809d0156020c03e864f0cfe092c7b7420d8196086c00481c5036e45a403e808301023dec06789a7019a483408b94850e523d847c8820d0d6a3ffa106c08300fa3e7c7d1942d0efe0e8a0e2c1b70436032c10680cf019a440c27e83fd038a0a1a106c1b70436032c004820d038a28b2106c743036e086c06586b71fb61ca41109421050e52141068e52850f06dc7ed821b0196002403f808300fa3d6c7af8f510efe161c4f689d114a228ec1e29407138222ec4328f4f122e0dcc4d042218d6e06dc10d80cb0e525524308948117b207140db8fdb0436002403f807d1d163d4c03f807d0b0e3c8c94d8f51181e19a20dbc0cb001201fc03e82210172) (q (ReplayFast.packedGroup 6 0x533c09a844c815b00d43a487a907be502485d879d07de0e6c0f180ac817b429c9d04035806a1ea41f4965a809b078c00a403584660eec05c87a900ba02f402695d307ce0f7c07a871b1cda1e5435d94e30c1a492c27893af006a078c04b8f41058d03d614387a92ba6017405e804d07be0adc1f386eb0172539c16180d1187e07cc105951b0eb203d447a88492512286205ec0bd009b02e43d482d3054a01349d786ed0cf21e7416587a085a70a1c1dd81e305a60f341cb886885a71ea497440bd850e0f7c05e81e325e653cc00a40f598062ec46428c7f156e1cdc76840bd854a03d405e8015054b0eec043808529c6065207ad3af275a025c07a4287850223f446690430b820f941dd87a915620dd446f8433054a517c14340b98bc60bcc16982d90466078c05c896307764ebc04b82fb00ad0b6616989630f524eb49da87a10e3a20ac1cb42d3898624742f3429788e230b20e6c297136d01ce3a4872b00ba113435986b70dce07341db80732b7d003e763800e859b3b244ae84ef07960c0c43c88510f92101c2048fd9238a038c0d181fc854732bc79d8caf05460ac47358cb085630aa479b8cc719590abe1da8aca855332bc151c6c9168d0a662068fd8852f4a241a342898e4a0c0481a428792b225ba121c7150e565a62004c0090f7508f600486168477002416941618012058211cc009206508de00485a8815f0024057422380124ac2110c0092711086e00492c6842300244fc420d801247da0fec0091375031e00480c683d7002429141d780124a120e2c0092a0506f600487b2837700249144019801200620cdc009119d065e004890483230024922417f801248520b6c0092479055600492168227116c5a584f72c524812087cbc7223d03de25c93b881d3119c59f40db8dd20364af5966681af1e9439f8729087502a63be80a881ab06ec0de8cfe81571624016805d15de2f8c3d2873f1aa202ac65d8cd31a6e4f443c140ab8152355446a802c81531b14016805d17c601242c38d3708d202a4577927324a608441828b81165a321a054c6c500ba2f8c62083030092161c69b846924a62bba024c04903f1029e5c086cd1aa9027605d80bd14f1026e3628b7c81071b24591407fa5124994600407d8d8a1b245be40538e9e335468040498d8e335a016cceb005a35842478d57198e357c3648b82805b2bc425f80090e8601745f28a4d23f2162465e8d5303a2161c69c81210052200443988c902aa22b48f380d7283e47c40d682bd0a161602014c1211949007e27384eb09b60a4c01685730d6e007c7068e1700fa0a540248df0803f13ac26d84e7005a15cc029801f069a1acca86401f89d6136c273802d0ae6014c35b86b30aea007c93d814b032202e403f8773010600a41c14083a4f60644026407f80fe02063b78777086a4d1200fc293003e044408993290e4e01f66d48e0d052e385a029c6b7220e0a4c87d8f89052a0124858402d805a15cc898402d8ae64444029802d003e03dc0888113021e41942ba8e3f05261c9c35a90fd052e0a547ca90bd01da54444bd931522b219048a6939922d6202c93893f880a715cc888807d0ae6444471f82930ad215d404090fd052e0a547ca90bd010a014c56440818aea15a42b98e3f0d6a0b64b1a84472a1a0e6403fc55b0a5901f601b85731c7e0a4c2b4857500fa43f435a95b3088e543405c83990f6d01f60118e3f05260a5c14a8f95217a544423d897a80f719b4358406d8d4e0cbc995404980a64ca2014c5890a5d009e1a681110321003e7658f0b0cb63c6a006c109075d0026004802911ea0a0401488f50012460c013800d001e26d401582a2804f26f401488f523060022006c00d004e2734004800d004e268c01488f50e6e1d5c34789d10d3a1a5c4e58a1d018a506a013c02911ea2154004802700921cdcadb8757047a1a3c036821b00ba2a9c4cd8697143901b60408009004e012403f8e67041600a447a87370eae1a3c8f782e110aa56dc11e84030ea6277a024c02911ea00243ad805d12fa020403f8e67041619dc4da800f8d9626aa006c02911ea00240249293001a01fc040802700121ccc1c6802910e64a7437e89bc801b01fc040802700121ccc1c6802911ea215400780ab015256dc8f7800d2525012601488f50012009c4d1929312163b2443993eb0dfa2732014c05d013a01b400480290416029c03d8049165a08ec188848b1475012604e807b00da002401384030092020c3ac407b90be009c03f807b00fa0d844bf407d80f601b442f8009122e460c4d1407b8052082c053809d00da217c004823b00f6245c4e881df138901ee00d8990805301b40048029109201ec03e809b000e027204dc9911fb226ba041c8b500121c1c39b81c480fb0274036884900122cb411d83f722fa2682014c09b10be2124013807f005101ee03d80db010601fc45a94070a9e0274424820d02fe2cb47ec89b080f7036c053809d00f61cac312823704460f0412185b910d61e343c595d7285a066c15385a7295e065a03dc07b01b600f40368849001201f404dc09b07ed01ee06d803d014e0274424807b165a035403e40db813a009c20180db0092217c07482890d96262c48b89c281d3029c115809c81b7020c03f88b5280e153c0368849001205fc5288fd9047626c2053c08300fe22d4a03809d10be) (ReplayFast.packedGroup 6 0x193c3ba87291c4e04b46c7800301c212940778e251c4219b42b98e2d1b8e138c12540f58182029c07a801101ae4d140a4ce2b1c4e12bc6c740f5a5b640f438a871301e60284a9f82fe81df4b6c1688f5727960ffc07985d88183004405387750ede1ca40608ab301de06d40e18089025903be17893fd0dc20ffa060c0c100224d12060c2f105f2029c3b780c10d0e17b434a80f504d238aa060c0a70022388438c87770e5203bc06041398e5204b2077ce210e561c64396940d02722cba060c327182900460088149019a02fc05387750e321dbc394872d04ae59ac4c181c30b1a0226b11861a8023029c38a87130e3203bc06080cf05a20b3c044801081df029c3ba87150e261ddc396872f03aa03bc12b80d7048e4fa4068849903631a2413681b083ab029c3948257048e04b43ba876f03aa186a123c0f3043a030c295421d8e2a1c4c050868c83ab029c12b87150e261c642b7856b291a2caa053c0a703931ca439586b0814f1cac39481c916821c54053822903aa36740209555043a18645a5850109fa3934722860b1c91087638a81c9045238ac1308e070e5210dc728821d0d7508b66c781511bb508a6394872b002507e6241882c814f07e4395872904524eac9738013014e0fd405081cc84531ca439681c90e561c4c3b7872f045a02e45f78d650452332a116c7290e5a0724389876f0e5e1b146a4830b1ad23344114ccd306cd07260e48229045a1b2c695422d8d8a08a60e4872d0e56024c6b641c984521a5c397872b0e5a1ca40e4966d17d625d402342298e2a1cb402695552b9a08b435b8e5104520984715422d8e5a013438a9555105a392435d84db169614047268e45088608b44418895099612f2116ce4528d6576a114ce07043b196c2418e4483f31c54b3041d59bee099c71541cd9c9a367406b946b269212ac71d41b19b1e069e71384a51c49058e6c28d831b0d03d63bb94eb2079035e06b858901e9035e0e68cd9034e058c02e80d701ea07e40d88cef1792338467383d123ae04844548f1f0d9223246338b59165a09f4681825b193106c607a81630362017419c80f5014a09344c441b18c461aa43a287290f4a29ac0d895ff069e0b7a0d8c6a914d61d141a4834b19fe15aca8b41a782c6069c66c8ca301e9069e0b180f506f203d466c8163034e33d43b893050149069e0b1805d0672035c1268bc882c703d40d3907b02c607e43638c9682c707e40d881630d8e337a0d8c1d5034e03d40d881f916ae1b24b09820b03e6017458541f38a1e1be480141a799b2035c07a81f90d9239ac5ac416381ae03d402e873f0f4a069c0b18bc9193233bc1e88cd30b0e33820b1c0f51226336206bc1b103f21b245ab81f901ae058c5af86d316be03d402e86af1616093466a850e81af035c07a8cd90e8647e206bc0d71685058e07a8cd90f4a3f740b181cd8b0e03d20b1c1f90362091c0d880f519b207e435783d102c6073420d416383f201740b141cd860604843a78ff4836303d47358cd8834f0f2407a417d821e07b207accd901ae03d419c862512aa05f4126827f050223d4424872b009a1d2c094820b063e0c042a0417d84fe01746638b0a82cf48fc16641638d922c2a07ac1f90d9209fc0ea87370eb201740ea88f5109203d4105822b158903d6094827e817334fc3638d0c812f08c4094408b983e439c911404d809a3b3a043c28b076a021415991d105f208a40438c75011605f2043c28b076a0214159822923a20be404380b8810b0ed40428097013205f405cc16702c6069a04ec09d16ea1b3469f409d8d8a2dca041d00b1cb501fe20f8cba809b017402683c1010601fc02685bd0f4e504c01a8753043a464404e86b1014f0e0c715409d8f4e16f401a821d28262392041c5bd27d101fe5968d29007a02741f9404d807a073402680b9014e020c07a81b100fe01f20d8c03d0247017454540f5807a01340f980a6810700f4041407f807a0a1c01a83d50eae23d4424807f0c6a23fc43c88f310a6217c24481230d922cdc07a8b48814f073402680b9006a017401e83d501a631040538cbb170249948c18635050e083c47a88f311fe321c42f885310f203d205cc03d00921a3c35181b10d4235546ac82872835013602e90f9054a0134351869718422b3c5e489750171013602e89b70eb623d4454822d0a6a405c15286c90a6a07346668a890c4a0132116c2a527560f0c0e690f9006a0ac488a94170eae23d4479822d0d9221244298b21151e47640a68356854b4eac1e181cd21f200d402e8b9101a60a941588c371a8a0c0c0d8920115ce5344a0b42a580ba034c5c882a5050e3b4466642a5806a01740698b910eb2177447a88ff1092217c0148879063e0f845578a95081a2b0a143c72b287907369a9823300ba0a0447a88490252082c0e6422d80ba565a0f9c6c916e107a602e862c81eb29f420682c12b6d035e36481f88173338c0d886a31a8902b63648b2080d716f48c8404d909222a42a88ea11fb1005600a87470f521b9c3ce84170826078c3a387a90dce41fc975822d1409005600a89850099005600a806b002a1ea439f868b19b202b429385871ae211e447c805d01ae15ac24d90432d4902b639f81e90c1e18144919169276901ae01a87bc802b078c4aa8014806b00d466380b9006a04a4056806b0e921cac02e86250832))) (q (ReplayFast.packedGroup 6 0x1b6027801f0022387470c8d8d0ce6385c02dc4a501ad013e027801f0e561cb406b80cd095e11e471b404f803e1cac39680d7019a11e46c940438e2a1cb402688c305ba477200fc01f0d1e010c008872b0e521cb406b801304f209cc12b8251014203bc279867f0b1a4d1429580110e2a03b461f85970d79007e02780d7003e010c008872b0e521cb402d86b1299609cc3c88037224a4ef40a4405b80b6033c04085c1003e013c03680430022193c03d80af248209bc6f58ddb1c264484716969b05b6010406e81a3057e2edc07e8089044502be036801101ea09942b980af1bd2376470f8dfb1b8a13bcb44816c815f018406f80bb1baa37e46f38dc1034613bc05781c502a24cba05dc0bb09de139c7048e4b0afa5a3c6d740bb81be02ec6eb8dbf035a07f205dc0df034607f47048dc3057e05b203dc0111c3a37dc6f28ff91ca215cc15f84ef02da374202dc0cf003e013c021801109ee4d94337805b299602ea02dc06d0eea1ddc03d812700b5033e04085c1003e010c008872b0e261dbc394879b019e532c358807b0cde0d4402d40cf81021704389876f0f36013c021872b0e5202ec37386b0817713dc06b80110e561cb413980bb08f2052205dc67f12be00dc24d4081803e013c02180f1017602048ea80ce81eb1c4c39482650485033e06b872b0e261dbc3968e4f0f3601ec72184a108f238e205dc01f0086004439587290176033c16b82db0a5e09cc30086b11bea386c7028e0f0c9e2372078c06d00860044394872d0672532cb4d826f06a216343008e1b1bc638144738dce810301b4008872b0e5202040788e4f1bea386c6f186b104ca193c7029687246e1f34b2f90f502a236ec9528dce81e31ca439686010b19020600892411c52070c1ff404f80da36746c381390c02366c04081a30e561ca46ce86b10c9e010c6c480111b1a362c2be82391b02139cb478d96803f1ca439696bd003e010c6c48d9100223634027864f1b0e06840538d8b0afa08e46c084db01da5a3c2978d970c02139c6cd40a79b3a02061328d8e80db1ca439696bc803f007c027804300221ca4396827904e6095cb5e80110101007e02780430022007c03680f12346185429784f30abd01b6389871900b619cc890836d0101016e394872d0b1a18042af401f8e561ca406b806d009e193c00887750eee1cb4397858d0c2a15cc00f8811020e49d40ca89472d36029c250805b1c29029e0088e171c62377c9268da8803f1ca439685730b1a185430085f101ae01b40088713014e128470b8e311c4a051c6ef8db71c860af413281a102a6076c121801f0475029e394872d0ae6163430a8601009e193c00880a704ca028471a8e2f1c2a377471c8dff057a037c0d084eb0231029e71180a18e561cb423c406d809e010c395872d1bee37b406b806d1be2128423c8dee80db00446f480df0e521cb43398de70ae6370423081512d7a375202dcdff0afa369a027c04f0a4e07247198e4f002238746ce80431bee0af430a8de500b6120c2b98e491ba2139c0b6405b9bca36740218df70082391402d80a0809f468c0e48d9d008637dc719806d009e37942b580a18342004470e82bd01be39140a4807704361f5427684e5108a394472487170d6e3842027c12d1b26013c6c4406d8e561ca48ce86b1008637dc7198e452346016e6ce80410022387415e8de50342016c2728e492d8249346d6405b9b3a004470e80df014e088a021c0110e561c54389876f0e521cbc021806d00b64c94b5f826b04ba1a24050843701ea13dcb308ae50d8220b41498285045239147248d9d1c3a381c03384e501be0aec0c5879f1c664bdc6f281a1080a05520c5c04300da09ac12e87130e2a016c992868901421ca421b80f50e5e1cacb3096bf15ca1b041148d9d054e36b470380111c3a0aec7228e4909ca4df44438e4f1bca068c053882881eb3804b6140a1808601b412e871304d61c5402d93250d125afc396804d0e2a0e4c35d406d8086035c13580f5008609ac0368d9d04d6082c12e8e0700223874394872d0e5e15cc6e8858d0c2a37940a888e703160d9a036c4f30ae6035c02187750e561ca4396939f0b1a185405086a700da0424194852a8087010c6c78e2300b606bc12f8e2b264a38940d8c4a701ad06be0218e2300221cb41eb82768087363c0218e2b02c712b406b40439b1e010c0b181af0e561ca412f8003036213cc358864f1b1e004470980df1c5a1c4c38c876f0ad615cc3cd8e291656371c27781ad049608dc1228e2101122c0c70541af82c600443bb876f080610e40788e131b1e38b40d78e2b2e5e06c639587150e261ca492b41af81be0f8c222416382c6363c71281758942035a0b1c0110e561ca403d82770cfe004c715407b8e561ca403d414981de05d2096c043008237ba07ac1af01df03bc1558d9481df127c2538d92819b12b42548d98818311e471d40a78eea1ddc3b7872f1b3a37940a981511332023c6e84089845a371a008c011014e0bf4044826104c638ac34a80c125be588c0a480d681831c4c612408980220bd405387150e26035c04480c3019a126410e81b0811300444fa87290e5a163400887750ede07842ed8088814302842568162814310b46c981531b6900460538715018240f496d80f504c6004405089a91f61004605380f501ae098c13680c10022) (q (ReplayFast.packedGroup 6 0x2a404880ab01c62df403593d10172334c6a640e381560244024802d0f4a1cfc2c4858701de2dec6698b708123029c56a408186060f2c04880e315c6020442a8873121650dc8e284070812257415d85c5018e154c07c8e6281030f2c424885f1fb24764040820b023a03d420382e1053e2a441e082ad1f960a2c1f040f583a6072c181887510e221dc42b9185119a50dc8e28ec92c120b240dd4081a3b204747ec804b041624dc1e5873b0606012449e86f10812171c0fa887510ae50dc004853726d218dc310808081c70f2c66e91e7024221c48c28ec900be1bdc69b4091879628f41138ae9269604844238849012246144398ec912ba101c20482c9034613bc0718220815702ac02440f196462dc4548814116f502be0788d5501e201240578e6b170103c605782ed023e03be7358048815f1b240248d550d5e355406f80af080601247ee877120960a440028d55149201243a283110c4a4e84a07901f263a045c08690fe81bf162402440af80921df4055c6c9015502869448305015d0126050804906bd02861768049814204a4050804901be310414088f51092331c02e8be3012e25541059289064a321c08d80ed1a6e048457740ed876a087c2df9567245e1bcc9b740df800a01240508625012e255466380df01da082c10f80ef009a46043648b2305021d2c47a8cfb0e4d03be076821f0416028402480df005a1b2400280a10c4a025c4aa8cc71646230ca4a8b3706224892076c1290141037e663812280930284663805d009204a410580df0d461b249328b1081bf02845f18d0b1eb9033e31284bb295a079463840cd8536592a060c51301ad01f603e8b80817711a406b40b191e623fc8c288791f5653da057c8ff10f223d442f9543253a5b1462f40a78d8e2bba050cd1b0d8e3572044c0e302fd0206575961315d901ee3648b4880f31b1c5e9407780522322036c6c9023d018635180d6809f580433b404780ba2efa021c05d17e1010602e8ba4803f038c0d1817e802300440ac40138386240c8cb401180522002002c0d7000a004c00f80110e561ca40208d991b16010c6c9804704e6362435881ef0c9e5a142be88311b02222c8dd96c11b2a365c26f84430925011e395872d0082010c6c9801f1b32403c2248d9509465a0a021c01f008236642548d9d2d02007c0208d99093a36542548d9d0e561ca4358866d1b3e138c327800501ce004c6c580110e5a09bc6c4857303fa36140d6819f1b36361c30291a680830014009801f00221cac39496950082380c0508e37094203347208e4d0d62193c713826b0ae637cc6e696870afa48dc6d587cd256a053c0a8804f1b710106009872b0e5a12ac02084791bfd010625284ab0082557c1358e230e5a3c847124041800a0aec2558013003e004439587290e5a09cc3588041014e37bc22491bb072a15ac2b984811b4637e46fa8dc11b62138c0d691c88083193c15d84a509560044b4a9687243a028473d866d0ae638f42b58dc909c6075c71c40058026007c008872b0e521cb470c8d8d1bf65a5400287cd246e035c25584a5095e385470b8e1d1e420e543588de92d125852002c0110e561cb439786091c2a001403b803f0dba36ca002c0110c123854395872d094a385c22491bb090236cc0028573029e3712009c01f00821cac3948043008e004c726404f83023782023c2651c4d010e008808100821dd438c87770ede013c036826500c20a4c03c917912620ce41ba94cb06a60e9c0218e1d1bee38cc6e8829d035636b40bc817313322b4416a404380221cac394872d0e5e010c058804700f637146d9815102e2376203dc72b0e521cbc3828d7319a24f746f68db1080a05c46ea407985260994395872900f2010c7e44079802238746fb82951c2101860368265009e004400f80812d2a01043bb806108060dd48bc82ad00f238746fb8e1103e220ca030c06d04ca013c008808100821cac3bb87290e5a1cbc03d917929960d4c030804300f202c402382b5015e1c140448cd11b6237b420281811ba902be0088db31b8a06040a88dd881131cac39487050c7235ca030c011003e018470e8e331ba206ac10881cd1ca101ee0368265009e004400f80812d2a01043bb82ad00f238746fb8e11039a525c72840798e561ca40218b8c80db013c00880410e561ca43588278809f0204020801f002209740278e1304ba097c715804304a6557c0fb80112d2a1c14044829300f22ac4036807b054e38846d282bd162901e6149872f0e561ca403c820b0e2a0894ae6828b04f60a9c6488da529360bbc52740898e521cac6b9872d0e5e57ec2ef8e2280f709ec39787290e5601e410583c300f60fb49bc8c9080f709ec3948cd10e5635cc397807904160894a4d8c91051652e2036c25d04be38ac382872900862974397872b00f2094c0fb820b0e2a382c15c806d07860d746e395cd0e520ce43ba877720e63244944926b108e056c0d281011166064430e84dd09c24ee4024406d9c161c5438987190eee1dbc39483a52b263884648838702f6374c3cf816f0b4e1b02027c0410e2a45e4b0186bc808301b4027801f010201ec339867f1c9a39440208df704ba38aa020c72b0e5a010425580c08083010437f82bf053e3ac203dc01f0102013c03d82650111029eb4e8df28113069c06b4081809e029a03dd46b01ad) (ReplayFast.packedGroup 6 0x1d44051412388ca035a08fc98f002d02160428538823b44ac893859320ad04663128046822712041d78625014d043674c85931df503f609089be807b00f400b4005800a1ffa07cc005232103d6002820881e30014ae340ef800a5432076c00524ed03a6002922481c700149c34051800a014206fc0052639033e0028b1a8163001474040af800a4282055c005277d029e00294ae811700148dc4073800a46a2036c0050ef5011e0028726808300d40268043041601743a980d700821a8c023830a808300d4021804101ae01cc0364047a8ee011a039c04d041601cca3b8755213a08c411588f51152022c05380a99eba30da053c465259e54b42ab801704920f82045cd11202a2b72039c04d04161d6c47a88490d8e01cc399808b202a3d74613408b84163d745554073986234547818ae080db010c020822b1465015e22e851c808f3d744bc8c3702422aba01ac041008601740238057006a0eec0368645209611dc23a89550b7e4ecc09580ed076205a4067406d800a010402b81ff0a4e00d431289550b7e010c02e80d72742055c1358131025623e42b985670ad62c6c2b881fb0636022c4ce82e30c22125202bc005008e010431285bf0086082c02e875301ae0e0c2c2852700ae150c3ad88f511f2212458d8289136d015e322904b0c8a11dc23a83830c4a25542df93972302015c9c195d7097601b40398079167609da02bc2a1126209da023ccc70081010e094804180ba01040c980d70d4201fc3a9804308f2029c94988f51152011c23486cb25a2015c00b40478082010c79a875301ae010435080a7252623cc42988f51092010c23c807f0706013402381930be20f2c05480e917a2447460e945101a614ac289912881530f2c3998fd923b2084ca1b87c51502505a053c0430082013406b86a10eb623d423788490d9630c4570934b17b9011e02081930b0a035c020807f054611a40c98047007a1d4c23c86cb1956015e01e838312920fe4525911c808f035c02086a100fe005c021804d05464b4445788fd252652d460b4043808216140c9404180fe0104021800702bd010e14b8047008601fc02080d7000e2e145c58aa50a61011e1498ccd0e6e010c3ac80d714ca23fc43c88fd119a528c98f8d2480871614020c04d00fe02a4021807f0152010403f80a9009a1d4c05388ff10f2015c02393eb00ba2c4c173830a808f01fc054804680af01fc054804700fe035c054804d014e23fc43c88f3230a23d445493eb1d923e044ae83cb05c21b440e385c123ca015c00b891f124202c4a7040a9809a029c479885311ea212405480af0526037c0558c3329ae0a8a06fc0a711fe21e44798853230a2ab44a0951f158225740b3910f27d60aec0b040af809a02a405388f5109223fc43c80af155a547c5498fed158102be02680a711fe21e4479885311ea212405582a9186650dc7a6814d23b102ae02680a7005223d2054c04d189e2bfc4ba8d4280ff01fc11940a7a3ea5b3a052c005239901fe03d8753000e163203dc005209901e69278c608093005c024904b02ba01e403d87710c4a03ec9d09395046901ee3b8862501f601ec1b8833480f70014a078ea523521e24aeb40799cb2180c31293a11fe601ae06b85272665012600b80c50c4a0124ac680fb02ba1dc49d0940f209601ac4e7806d800a035c3a68c8f066615ac8ea933280d700144aa8625124d012600287710c4a05747bb883f12864e0c2d585b10ada49da016c0d70a4e4db49994017809201ac06b801700da32ec06f8cb50a2e01e465c869900f61e943b48765005a1b4c8a091450c4a044a03dc06d00921abc03d9533009101ee0358017157a0124036858705461dac02e8bbd00a704840294079802e01ac0368cbb018a01ea036c01700d601fa00bc0df00da012406b8587002e144429380790c6a119c5008479292501e602485870e8601b406b807908ca47e469a40798092161c3a180a6802f037c0248587014a01b400b807901ae30ec0f68227060604842328ff4814f0e048fc847901be01b406b8527225214442898d50814b029c036408191f2035a036c0491a321b1468b820500d901e602480790fd60d7c03c80490fd60bb203cc0d700d601241bc8cbb0b1232d428b807919721a6402e8bbd0b0e2af415181210d8a32dc3578fd3228202040dc808f06f5020602e80d71fa645047a093bd025d01e603589dd009201e40528cb680f301ac65d806b009201e41038cb480f3035c28b85f10d3e01241bc86ad0a4e4502035c05d00d601e45f1407d88ea11dc9b5406b80d61b3403e85f1015201240558587010102ae05780aa81231a6406b407d80d601f4057809101de01ac054804901c6162c6a781b71aa1038e054806b01de01f402480e31a9a1aa41df8d50815702ac62040ef81be01f405780a9010230ea055c6c900d502463648c4080fb1b34035c0a9015601ac03e8007010203bc0488d5100d601f400380ab0152020436280ef815e30f2048c07d000e4e6c04881d1015201ac03e80070102100c18e83c121d2048495e86c5190e0fac620409b86060f2c425407d815601f2035c06b170201ac055809a80d7001402487ab00d502ae02485890155038e2c58048815718d405780a9009202ac2c380f0815718d405480ab000e0202055c0af18821b1c61440a9800a012401687a50e7e)))) (q (q (ReplayFast.packedGroup 6 0x4022094c09703b6025407a812d023604a404cc3c1013104a608d80ad0d8e01740ae81c7007a013401ac121006900f604b80ad0d8e0e140ed803d01ea189404a812d0082398409481ce81331214aa381990272059420a8099285a47940c88038815b02b40ed803d20bd076e10386c703b602b600380ac83b7017404a815d042201fc18281da840f01740ae821b00fe0c14003804d03b753ec01a41298146024c07a8625025a11d409480a901a647aa099c1e9023a071463b412f825e06c40e58ee6825f076c77541279d66424c0ba909682331c8c38f86850a021f02077c3ab0222052a074c16b002d006e181873b0de1001e2c3800701d1003e83491750b2645ca003c1330b0a149c2c38129006a001c00d80ef040e0e0a003c0ef000e161c09985850252149c00d853d0aea15bc2b9800f1cf23fac0d88fe0801f251c1c18403006a003c8348f1522de25b40ba909b22ce108c215855d2831003e0938119036a06c477e8e9d08ea03dc95694e509fa01e4007812e82333c1c0a99095004e0462077c587006a001c09985850252149c8a083ad1dce06c42b99132800f161c09985850252149c00d853d0b7e158c31f8035000e0e0c07740078b0e04cc2df80350a7a158c31f85850252149c00d80070776483c4a380ef040f103c21595d281df3f441d68ee701de054c08890a28267161c04a822b066d03de78785931e25006e2c3801a817b44a477381752265006e00d809481531d2c9b58046812f025c051c0a10d8e02f204bc0a300ba05742df87490b7a1dc404b82290099025e05187710b7e1d242de805d02ba1b1c0568225012d01fe103807e8147017405480f50c4a1b1c051821b0b7e05bc0ae8095011a013405e807d173e0f1c182827b26f61e1c43186d1117203dc35d40a98146086c03f805d02ba0c1404180a1078e03d404a809d173e09ec9bd878710be04ca051c5bd02de028c10f85c30127025c3638092814717040b7821b0b7e1de43b8805d0e921e7c1e1822d014601fc056809d0d9202a407a8235239e22ac944820b1e6108d6050886110ea4dec203827b05c23f0a116c7710b7e1d2402e85bd0d8e057402680bd0453024c112ccd30069087e04186c7011908760b781d682f705ec0c881a084370254108c02b01e9062e0b38017030306040c593b683d307a489d42098ad2005a103c6c700f9081602e815c83fb048c2ab416182c229a20fdc167025507de78c8f111d3d07d60fa9095213606c475741f583ea016c0e58eb283eb3ab40dc9096820706e40e5810283e33a546ba41e9a27e164c82d40e9800e03a20f2c05d178107869b0829683bf1b2459341db80b645020ebc1670292005a06bc4b301ad075625880d683a712d406b41cd893a035a0e5c4a301ad072628c80d6838b12ac06b407180e2035a0dcc4af01ad06de25480d6836b127c06b41af8a2e035a0d5c58f0bdd06a62c7920c802f16b400b41a78b5e005a0d0c5b1002d06562d980168327130c00b416582ca005a0c8c4c5002d062e2f080168303179400b417f8ba2005a0b5c16b002d05ee2a5801682df16e400b416d8b6a005a0b3c545002d039e073816681b33d2406c41698b1223aa004c0630011059e271823c82c318d452a40c5a92203120aec30b0d8e028a0abc76b210505560d480d6800b0014a7a41498bc6005a0a3d10501ad04fe2e192c4827305a400b40c5818a04ba099c8731e5100d601a8366826300d40bd412f806a10da096c035150904a601a8b32812b00d404a40f5806a1ef2074c0351f91034e01a9218817b00d466840ad806a344a054c03516d9028e01a8bda814300d4654409d806a34ba04bc0351a41024e01a8d68811b00d46bf4083806a34ca03fc03518f501f601a8c9080af00d462a404d806a3522021ce59002d010629f8016806b010c01a828111ea212406b804100ba01343a58057198e04a44aa8625012e082c10f9181009e011c20c830100fa4dac18f80bd08a2034c22986c712322c341738bba80c303e41194057808601340ef8232809b010c01a828100ae001c0268043000e015c01a80d702522554a5b857b18e24dbc229858508a249ba026c36f01060104026813f04820284a524057808614f4020802500ae005c021803507d60ed414088fd119a16fc3a8905901ea18943188585272e04c42b18e8304820154880944680af010c01a80410145013e1888046809b020c0f4404180fe04d40204043809a331c021404d810601340498afa809b04bc805812f0106023469f4043809a013c94988f51092010c04e812f00c2005c05480571ce502a60208625012e2554105821f063e0c040744061813a01842e0812c80c30134027929311ea212404e8043025e17f4094820b292a0c7c192830102420f0cae583e0809f02740268043025e0184027867704161ccc80a88c3155d0136026812f0086402ca628b0480870134659809d1a16010c8fa88f510920274312809712aa04bc330831f060202b40548c80815b0274312809712aa1b2459a80a9826603a2021c12f0086082c7ae80ad0151027604e8139025e0484666413f81062ce2050c8f51092028209cccf7025d04ce1479588825f29d46638a32825b025c435821f0251020e04180070821020e09f805d0c6a020c31740f181e2005a095c5ab002d049e243801681470c44099812b0262) (q (ReplayFast.packedGroup 6 0xc01d81e7010601bc13e80a300ba089c0508921004622c42aa80c110a21b240498c2b1dea50045b240a18056000c0f38083044e1eb4a9980bb02461abc68e40238006079c04a80a10006079c011805d01060342062c0950006079c011805d01060314113911b15ee2654068c09322521fcc7e840c5800600ec041806f012a071c05181af0bf6232445487ed23ae00f457040b38b82170c056c16f01d102560158083012a352c01d827d186e1cec00187ad03ce34441138023077654cc03a806f0b86230489f83c30ade10c4131833c80df078c0f3806e812b000c01d802b03ce09f40f181c7014601bc056809518ae498458240ad8106028c02e8c471a3e2bd418180d08153024c7fa40958146511c2e988c9024222a401e8adc80df0eec0b7816b03160f6c14683a88077000c0e3806f0076025405480b3015a1b1c01580830d8a1fac68640ad8006071c04180b31a2204d423540a9807601bc00181e7038e02b456e808315ce155409185fb119222a405440ad8056000c0f386c71cb602b452c85c30aaa1e0456d406f818a00ec0418003038e028c0378c83192600a446494df18f901be04187fb00de00aa01dc00303ce063c00181e70076000c0f38af501431b1c56b403b80561eb401d4095812a1b1c050800303ce071c01587ad01ca063c01d8ad681cb00ac3d680f101660f840728aaa81e300ac04187ad18de309c072c13f01e102ce01580a30f5a04842e980f0812b025436880a10106028c0598add18f2344461780290e760f3c1fd40b381461774041800303ce0174059822715ea034604981231fe902ce04a86d10142000c0e3808300ea17ec46480ad115215fc01e873b186d01be05187ad024201ba01dc03b01e1028606280a30166020c05694fb0ff502560508095018b2c143638ae0812b028404180950ff6028c059812101763fd2059c3050606302204ac02b01420254357802b0106028c3d68c4f0172498407840a180560254011800303ce071c04180a1014a41ec05980c5044e34f469f86d3035e450a062c0a300522324b3f85f70b8602b2059c0a10106000c0f381c701461b1405685dd016600eca7d813f186d02ce3658c78814b1abc01540a1805602543578e5a812b4b4c015403b8146017404180931e3e089a011c00303ce149a00ec1f7003a072c04a401d818a3c22001c02b07761eb421c82f70056000c05285270f5a231483d83bb086610e4168805d01064114a9986af08f2034409b81091efe05bc04080b3090604ca001c02b014a149c3d688c520f60eec219843905a2020c2018021003a008c01d95330d1e1abc131847901a203d499c80f72d92028404080b3000607141968483204601947538eed1dca068c0ec80e51fed03de0418479014a149c201855502c23bf484786e5205903d601580830d5e11e41dd87ad0872098c0528527118a41ec219827d049e02048e593c9090615ccadc86c281a3149c0688fa701a715cc04040d18a4e020c2aa80cb82c244a2062cf050b263a6a059c56b077a0202056c02b0f5a03c2051c02b00ba16240f6810f014502a601587ad124203c2051c02b0b121d0c051857323f20e0401583bb12d23a5429380bc814700ac3a18ff100560ddc2c480a30a4e0282051c02b070241ec3a191f900ba0ddc05183ad02e2061440880bd0ace15ac24181e90255028e01585890a4d02860158893289e1dac78a8151207502762e18166813306bc3c0409780561d0c2e085c30b0605bc241812a8127032c0f6408d82c606d47834085810a06e40db81cb1df102160428f01039a3c2a045d16f02ea3c52007c00f011602340498163012b03dc74e4093a2c2164c830408d837206dc086408b811606e40db8efe81173c4c0b19164801f07dc83181c5001d02160e2805b22bd020e236802a80ff01fc77f8f13039a3c2203fc07f038a016c8ae407fa2ca05d48b6407d825e3b8c026c12f009a44da037cf1f01e101b60b595c880af0ed48768085051614e4af7806f075100460908010809b06e48994041805611740b181c502ea45bc1b5815117ae049a01ac6ad0057001c04a803500560104026808d01ea01f410880a300fe0f1c03680570e7602cc18381c7010617c40b6805d02ba19f41e08b9f111209ec42a890b1a120d0c764812109de19aa036c02b00fa084403f8041011a028c1e380f50c4a04b401a83c102ce52dc4ed815d010605b40bf806d002e04ac0ad81650322064c5cf943119420a1408d84f501a101f610080f4806b081401a821100fe010404e80f50056023402681ff0126170c03e813500ae0f3c246407d88ba133c73993b9041639ba01ac041042201f401a8041009900d6102802b008204c407a8b9f04f600d46844083878200ac3d8809700d901ee0e181aa808301042f8858c8083025410d80f50d8e00ac049808300fe01ec0508b9f078e09ec020937b0409010605088651222031201ec123124100ae07a8095007a00ac03f403d83b6025401e816f011500f605686c700ba057418281290642213c457803d03fa013201ec0ad0d8e0e1402e815d060a04a4190884910e6028c04c81c70812034c04b81db01ea189404a812d0082398401e80a902e205ea04cc05d02ba0c140948321108e49a404b81db01ea02540968099078218943a480a702ce05240eb812b02b605e40c8940b1942) (ReplayFast.packedGroup 6 0xfc002808d0e760f2c04e807b83a2025c996403f80de01ec002808d012e00fc03ac0f7020100fe04c803e800b001c0868133025603f4037805d000a04540aa855502fa028403a8cd31a21055602e81af03da089c362814315e6024c1ac412982660d6a002c10d011a04cc095805d02ce052409f81510b06120c53880cf000a065418b833a814301740f68c471ac60c0c0508af4824b149c0a341178fde0492086c06f0153025429380a9001903f6037810d01fa04040d781158a4e0032086c6c501ef1b2c08640db86060f2c96c89ad04e23392046c09d025a00d406587730ee201bc09c8527022a003403a81af011a34940868a23185e0f2c181800708f21f8c688911d1fea008c0aa811b21ee036a079c0f301ed045602e8527021e003204ec06f2cfd01de03b91f0812f027404b40e981d206bc09440d1824601d4113407b80f61b1407e40bd83da06bc5f9404782aa034201bc117022a011a017c0bd1e3a03aa010c037005e00841574033806600bc0109309051e1af2015c68f0356016c015408d81520252045c157011a022a0abcefd22ce06c48ad402b82ae00aa0d5ce850055000e00181e4834f4f1c01540d581aa00aa0d2c0030bd1067600195768333000c21e802a83270e74015406980d200aa0b4c02b000605a20c8c02b00060e2a0c7c00317ad063600182c48317000c0c6418980061bd20c2cc070055060e0018a9e82ff000c402417b80060c320afc00302bd05e60018cfc82eb000c8d04173aa6600aa0b8ce6b005505b6001868282cb000c55d416380062ffa0b0d65d00550576ad5802a82b7000cb084159800654ba0aac00328a1054e0018c6482a33f6c0154145a03e00aa09fccff005504e6535802a826f000ca74413580064e92099c7a5005504c63a2802a825f1d0c015412d8e8200aa095c73f005504a60018cc0824f000c1514113800627aa086c003194d042e00183fc8213000c1fc41018006332207ec003197d03de00182fe81eb000c56140f180062afa077c003178503ae0018bc481d3000c66740e58006304206ec003182503663b5802a81971db4015408f80062d3a03dc003198501660018c16809b000c66240418ed200aa013c00318c500963638c26803b00ac00683790027004c02e80cb003a02e405e8025119222a402083cb000617c41da8ba1007a059c0134041817a000c2f88bbb007a059c00183b5004f05bc0b58c65002d0096065805d0026007405e85fb0bea071c2e1811e803b0074012801300ba3f5c8148187029e3bca00ec02500ba00740d98ad3017a15cc026914e803b00ac012801300ba032c0068027008202e405e811f0a6a061c4a38ad301b216540e084b92132054c3b58573003901062b79152804f00342e1816f011d0096001800d004a1df41a881bf07f20ed40774025819601740098027000617c43be8187008253a4ab1802502d501062078186804f000c015801300ba032c2f8877d001a061c013802502de059c00b8c65076a0de41fc40258be21df42e1807b0049009e001802b001a0de460e40259fd240e40a78f12802700ac00180270236017406585f10efa00347a0837901b20fe4a288c1d02de05ac1da802501a2175c941964f0026010a013c02b001a0de402e819d0236032c00680d902de009c05e808f205201040b8908b02a23bca020c05d004e02f400680cb023603640b7808f205241740d28101061e202c3fc81450e7627942e08167002d009e001805d033a032c08d80d902de00349578f410be21df41da8025141e01640b595c90bae1c940e38027002e17ec46488cb1152200c0ac80dd0172155c0158003008103760158003001a4524020c76b0ad6010206cc9bf174602e439d88c081a70ed40b583a881a3000c9ec40cb80ba01bc0f640bd80062e7448d40b980060a8c1e58ba2811f00ac1bc89470ade0822026c02b001a1dac8aa81b11de500fe0018bfa801b00ac006803f0d5e00340478007019500fe894914102c63b9a006c00d000e00ac4708ee7011e01342b58449007e3e34a26818902e602e201fc003042a0a4c9c5872104f100368428ee701ba00347e8803f017a023c068804d0ae627fc81040d180561abc060c00708f102f6842800d1fa23b9c05e85730f7e4082006c00700560304047805d001a159c06891291d0e0582068c3af1022042c075400d805603448a080c100ba15ac24187430eda3b9c3b8816303f644a400681e881a300ac02e80a72252023c357800702c1031624d80071e81030602e913301820204053c3af014e2042060c05d228206d43f99128814f00ac3b0863f014d02e60f481a6811f00ac047908501720eb40c281830e0200ac05c83ad00ba001c7a087431dce45040b18113225102e60038573017a11e401585731dce1abc026408f80ba3b9c0a9944f1fa2023c06940a9835e530a051c02b02aa1a3c3b581571d0a05d484040a1844e02ec11380a903d902566b586c71a45020e0d7805e80df1624015403b86f200aa001c02b0702000a011d3a10465005636280b88023071400840038006005401580830006078c0ee81c7014600ec04a806f018a008c0d794470b86232404c88a90d92030405080fd007a058452c8ada8143000c0ee81e3010600ec04a806f018a008c2e180990d920282060c083124202863638b6101b2343a011c02b012a))) (q (ReplayFast.packedGroup 6 0x24000802d02e208ba004c001005a1b4c0158c4c8003017400480010da603ba004c00100ba061c1e5806f03da043c02f40018016006432d865300ca002400086d90da61b6c39c83cb003e50dc0228043035a21cc43a8849111a3f648ec82130c76075406b80e1029e088a00cc00900020c0c36c86d30db6002c8e28a990035002e00086d301ed002636680018da6000408080a500021b4c36895d704f6002442392692c96009c0198625285a044c22c80fb025e02c2004cfd904160294a074001800202940048303108e473c429804d2389002666a8fd88003000418187390016012c0328657047e194c32d8049286e01348e7888d11b63f648ec820f009e26b400c81ad020a203c00487f70a6e045a00cc9ad0b823f6410781050a6647649a5814f015a14ec00c86cf10fe11cc06b404f8002012c02691cf20e1013639c86db0db200040328657009250dc32d865307960c0c3698875121a1024203895d03460b9410691b10d9e0a7c18f884d108e223c3888105037623a48f381eb03a501261e5804880970f2c18191c50093215442b884910ea3fb2005c00106061b4c02491c50016322a024c3cb06061b6436d87390cae012c430885f239e215c439943708124a3c024404b8e721b6c36c800100ca195c02586d3019a322a025c303063e026c96e92d92006211c0d182e524d21c4408281bb03a208842c885352502001c63f404987960c0c430885f239e236c43991d901fe102406384068017215442b884910be21d414c40018da600040808171011d000618186d30db61ce41e5804900c60004005809f068a4b7442b821710ea2084175840680931b4c1e583030db21b6c39c801f238a50dc32b823f0ca6196c02281ad008621cc43a884911da22341908fd901fe012c10b881d0fea066c0de880f00e2110406b40438812010c2034045927a26b4021c19f0111007e3e48857122221d43c28409003e101a00dc61f06060f2c39c801b068233940d1885910ae235c43a8663080e019c04440418606242c48689111092215c43c83212b7a50da002c331000900e606c8004806b00d401c403b8076072c0dc8e76807739f402d8fe4807301bc9e08039000e11e40068005007e4f04315819d0076017401c8041025a159c2b580cf008a01240b7804301f20c6c028817500e609ca024c00708f22aa411980f902ee003a022c0050076011c1da806102ee4ffc119403f93fa15ac0b04039800a0104003806880632ea407783cb17f100b601d80048057001431a803b03c1003600280d9010a022a002c02b02720294060800700de00fc016811b005604cc002813114e2391c2b3856b0072013c057813f006211442058427032a047463b81c5001a0664022402d80de00b47388fcd038a0452016c02b027201747a08039014a00b201cc02b027204a4336856b02a100b60378124805701bc015800504ae00d4b598275019200b41b18b2b1fc60c547f387c10232056408582a1026a4e4c05f845105d100b6002802b04ae00b401a80390c56038a01cc00502620d8ca148364805b00142b48796805700ac035802b000e0294092402b805a11549de800d000a15ccac3849b034a04dc06194f52b72080c391856b0056001c7448ee925963bb403181ad03260124770847f00ba00e41d7805503e1012606881b701ce3bac1318ed6805b159c002814503f215ac2798501026e06940158ee925963bb476f877f012900ae293802b0ae6017400681c5005a40742aa9521029e04dc0628fcc805b00340dc802b0ae6466c09b855500ba3e9c053837a805700b4293802a807f149c040402d8a4e001c0a3402b814a01f2002c005005a00ac099812b2a3a251c0c8814b022250ba016c06f000e00144a3856f005a00ac02e8573078200fc913810726262044296928302de01fc05485c32cfd00fe01583c1000a15cc4a3856f005a056c0b78e95015259fc29385c300fd00b6015822b1cca01ea015c06f005a00142b9802b014a057c6668e8303a202040c780a2805700142b98007005a00fc0af8ccd1d0611fc0e8814b0a5a06cc015800c807f0294016c389000a15cc01f8049005a062a024c0050ad215bc4a3800702e61dc400b805d03da089c0498359045d00b60e8802c807f059403e402da112420c0d88ea6800b00140168e65011900b600280a500de08ac016803f001a4aa407989b8807f00b400280a5009204e403780e9012200fc03c81af009900fe00280a5009204bc0658007024e017406e803f01dd00b60028231014a01bc016409181e206bc07a402d9d1a001c0164049800e001402480a50c46191c07d806f00590126002806f00ba0124003808d041608ac04880bd160235146288bf30282359a05ec09100de077c02e83cb03e607b40c680bd23d5024600280a502722e52024c0490121036e01488730143232404ec8ad0e06507a048c005014a04e4086408d800a01ee0528ef080931ce40248079800a029409c86d30122451422d81710c4a01e40bc827680930174002800700de01245578c371752311c0148097119247c2024c3cb009201740f6807b030d0126052812f0196001c06d8097044e2bd401fc12106b20122002ce5b00de02740a1809d007e0014003808d00ba074404b85f7119222a407e8099186a312c0508ba681fb017461b8ba9189a028605d952c813b) (q (ReplayFast.packedGroup 5 0x49c0028163079630dc0d380070242049c008809280070014005802d0062001c001806f03da0014005802d035e17ec46488d110f2007445483c3005e008400c80eb13ae2c5c006803d001d000e03781ed000a002c0168019001200bc08d81c703a2047c07581ed0b8603bc0d780992426000c22e80bb1d1a060a005c06f00360ce400281ed002e071c01a80470312063c0058bf901de2fcc39d80010d564f4c04b8bb503662b4a005c007035e004c8ab9155001603aa00bc00703da006c19c8005002e0744077801f01d5005e0f6801b000a002400b800503da06bc01191eb01d5008e00381ed035e0ce400e40178672046c5fc873b265a17042e1816f02ce047c00b8109128e04ea00dc005003600b45d48bab000e07b400fc1af003b149c009401b82ba00b458486c91751006600380b917c1003ea4c8bdc801b001c1d9816f00da034c0b5872506320a0c05681a1250606040a991a309f6488401a8f4109360032005c6fd0df6002a004c00900ba003c0b88a18801f002400c805d001e02da00cc00f00ba00243629422801f0174004800f003201bc00381ed035e0744a0f88c911a222a443c89d7161e1d3c2ab4019800e0024002800f01d601bc0f681af0a4e0072007c05d13ce0026003800f024e0024016802b00a60392007c007001e006c0e892bd003200240168c37180a01dc2e981670165006e00c806f001200b4623401980de006400486c90d8a00b46228171164900660048011800e00b4008887300520092008c0070d8e00b461380290141003e0038009000a01bc007802d1872315c06d8c48801f0024002802d00b100260038009024e0c0c7fa845d00463eec0bd80748013001c004800f19ba01bc113400f800e001400491d9109221cc42788cd1a9601bc04e822680134764427884910e62334423918506063fd4181800500de002400880951d920f2c7d5800e80230744008941e801f050468f4005800e00142b7856b001e006c10e801f2b3211e402e91d50fe6562c115801907110016003800f0036087400f9599005a04ac09991c301564db400290c0803f001c0b480b5001e04cc01a806f030a05fc22e802d00ba04ac23c91c3224a0964139820b0456037c180801f124222c4428831f136d007e00383688037006c06a802d026604ac0a4816b02d9006e00380d5001e04cc0958d71003606a423c825507de021c9c18625286a03b200dc007025611fc3128036801f01bc2938133001a159c2b58a71019e006c007803f0905003e0078194803704fc016813302560e7c06a816c8033006401d840e803307d41bf810315a1002e0e88219283d002609192528003) (ReplayFast.packedGroup 3 0x72000c0008388800705c472d800180ba00b400380090006048400280011872352c093806f0126002c1e18163001a3f644278849119a21cc04e400d800e0024090812703a200146a5820b035e17ec468887900ae275c5bc400b800e00240018121024e01bc04981d1000a000461c83031a96212c105940f00290006003800300120484093800b001a30dc18180411d921cec8f4800109de003ca1b8341029a04f4164809b00de07bc0498197039247aa007c0070012000c090812710ae21d48f3806f01250036003800b00060024090812700de001c04180928017001c00180090242)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40014 : (runProg 6 (evenMask 217) (s40014,get4 s40014 0) p40014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h68 h76 h78 h84 h100 h102 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40014 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3433,Z7197,(R u1 Z3 1)⟩,⟨(R u65 Z851 65),(R Z4496 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1605,Z5423,Z1605,Z1605⟩,⟨(R u108 Z2485 108),Z6422,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3642,(R Z7445 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u53 53),(R Z4721 u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1763 u102 102),(R Z5548 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2659,(R Z6749 u68 68),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z398 1),Z3866,Z7671,(R u1 Z398 1)⟩,⟨Z1235,(R (R Z4895 u76 76) u120 120),Z1235,Z1235⟩,⟨(R u71 Z2022 71),(R Z5700 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u54 Z2890 54),(R Z6861 u68 68),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u78 Z689 78),Z4260,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u84 Z1438 84),(R Z5289 u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2235 107),(R Z5954 u68 68),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6982 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3491,(R Z7252 u28 28),(R u65 Z22 65)⟩,⟨Z895,(R (R Z4543 u102 102) u120 120),Z895,Z895⟩,⟨Z1643,(R Z5449 u100 100),Z1643,Z1643⟩,⟨(R u57 Z2521 57),(R Z6534 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3691,Z7494,(R u7 Z304 7)⟩,⟨Z1103,(R Z4794 u76 76),Z1103,Z1103⟩,⟨Z1822,(R Z5598 u102 102),Z1822,Z1822⟩,⟨Z2680,(R Z6779 u68 68),Z2680,Z2680⟩⟩,⟨⟨Z456,(R Z3982 u76 76),(R Z7736 u28 28),Z456⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5212,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2053,(R Z5736 u102 102),Z2053,Z2053⟩,⟨(R u121 Z2961 121),Z6886,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4311,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1487,(R Z5316 u102 102),Z1487,Z1487⟩,⟨Z2330,Z6030,Z2330,Z2330⟩,⟨(R Z3261 u125 125),Z7025,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,Z7295,(R u1 Z38 1)⟩,⟨Z935,Z4627,Z935,Z935⟩,⟨(R u1 Z1668 1),(R Z5485 u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2590,Z6634,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z325 71),Z3754,Z7549,(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R Z4832 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u117 Z1909 117),Z5633,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6801 u68 68),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4025 u76 76),(R Z7761 u28 28),(R Z515 u43 43)⟩,⟨(R Z1363 u28 28),Z5234,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2117 121),Z5777,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),Z6910,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4367,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5347,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2401,Z6178,Z2401,Z2401⟩,⟨Z3327,(R Z7097 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3593,Z7372,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1001 84),Z4666,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1714,Z5515,Z1714,Z1714⟩,⟨Z2635,(R Z6723 u68 68),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z341 7),Z3822,Z7598,(R u7 Z341 7)⟩,⟨Z1182,(R (R Z4858 u76 76) u102 102),Z1182,Z1182⟩,⟨(R u7 Z1986 7),(R Z5667 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2849 u53 53),(R (R Z6840 u28 28) u68 68),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z625,(R Z4211 u102 102),Z7803,Z625⟩,⟨Z1386,(R Z5258 u102 102),Z1386,Z1386⟩,⟨(R u108 Z2177 108),Z5837,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3105 108),Z6939,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z794,Z4443,Z794,Z794⟩,⟨Z1584,Z5381,Z1584,Z1584⟩,⟨(R u107 Z2438 107),Z6330,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3380,Z7153,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3443,Z7208,(R u1 Z7 1)⟩,⟨Z859,(R (R Z4504 u100 100) u120 120),Z859,Z859⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5430,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z6446,Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3649,(R Z7451 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1056 117),(R Z4769 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1771,(R Z5569 u120 120),Z1771,Z1771⟩,⟨Z2663,(R (R Z6754 u28 28) u68 68),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z418 65),Z3881,(R Z7692 u28 28),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),Z5193,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2031,(R Z5707 u100 100),Z2031,Z2031⟩,⟨(R u57 Z2941 57),(R Z6866 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4268 u100 100),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5297,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5974 u68 68),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3242,(R Z6994 u28 28),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3500,Z7260,(R u65 Z26 65)⟩,⟨(R u84 Z902 84),(R Z4551 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1650,(R Z5456 u102 102),Z1650,Z1650⟩,⟨(R u121 Z2542 121),(R Z6558 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3708,Z7506,(R u7 Z309 7)⟩,⟨Z1114,(R Z4800 u76 76),Z1114,Z1114⟩,⟨Z1830,(R Z5606 u102 102),Z1830,Z1830⟩,⟨Z2694,(R Z6784 u68 68),Z2694,Z2694⟩⟩,⟨⟨(R u78 Z472 78),(R Z3994 u76 76),(R Z7743 u28 28),(R u78 Z472 78)⟩,⟨Z1317,(R Z5219 u120 120),Z1317,Z1317⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5742 u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6890,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4322 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1497 u125 125),(R Z5324 u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2339,Z6074,Z2339,Z2339⟩,⟨(R u126 Z3294 126),Z7046,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,(R Z7322 u28 28),(R u1 Z42 1)⟩,⟨(R Z942 u20 20),(R Z4640 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1689 65),Z5493,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2608 u118 118),Z6666,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u71 Z329 71),Z3759,Z7567,(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R (R Z4839 u76 76) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1925,(R Z5640 u120 120),Z1925,Z1925⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z6813 u68 68),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4038 u76 76) u120 120),Z7771,(R u107 Z538 107)⟩,⟨Z1368,Z5239,Z1368,Z1368⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5786 u120 120),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6918,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z764,Z4391,Z764,Z764⟩,⟨Z1559,(R Z5358 u100 100),Z1559,Z1559⟩,⟨(R Z2423 u43 43),Z6202,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3339,Z7121,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3610,Z7390,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1009 84),Z4676,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1726,(R (R Z5529 u100 100) u120 120),Z1726,Z1726⟩,⟨Z2643,(R Z6733 u68 68),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z362 71),Z3830,Z7613,(R u71 Z362 71)⟩,⟨(R Z1203 u20 20),(R Z4876 u76 76),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1993 7),(R (R Z5684 u100 100) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2863 117),(R (R Z6845 u28 28) u68 68),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u78 Z632 78),Z4216,Z7815,(R u78 Z632 78)⟩,⟨Z1391,(R Z5263 u102 102),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5850 u120 120),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u108 Z3116 108),Z6959,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z804,(R Z4459 u120 120),Z804,Z804⟩,⟨Z1589,(R Z5400 u120 120),Z1589,Z1589⟩,⟨Z2443,Z6358,Z2443,Z2443⟩,⟨Z3386,Z7164,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3449,Z7222,(R u1 Z14 1)⟩,⟨Z882,(R Z4515 u102 102),Z882,Z882⟩,⟨Z1633,Z5437,Z1633,Z1633⟩,⟨Z2495,Z6486,Z2495,Z2495⟩⟩,⟨⟨(R Z269 u14 14),Z3658,Z7465,(R Z269 u14 14)⟩,⟨Z1070,(R Z4776 u76 76),Z1070,Z1070⟩,⟨(R Z1790 u43 43),(R Z5584 u120 120),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2667,(R Z6759 u68 68),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z427 65),Z3886,Z7712,(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),Z5200,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2041,(R (R Z5714 u102 102) u120 120),Z2041,Z2041⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6872 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z700 78),Z4275,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1473 u61 61),(R Z5304 u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2308,(R Z5994 u68 68),Z2308,Z2308⟩,⟨Z3247,Z7003,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,Z7272,(R u65 Z30 65)⟩,⟨(R u84 Z906 84),Z4567,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1654,(R Z5463 u102 102),Z1654,Z1654⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6574,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3715,(R Z7524 u28 28),(R u7 Z316 7)⟩,⟨(R Z1126 u118 118),(R Z4812 u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1839 u44 44),Z5615,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6790 u68 68),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4006 u76 76) u102 102),(R Z7748 u28 28),(R u78 Z484 78)⟩,⟨Z1336,(R Z5223 u100 100),Z1336,Z1336⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R Z5751 u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨Z3018,Z6894,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z733 71),Z4339,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1533 126),Z5334,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2346 u125 125),Z6114,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R Z3315 u120 120),(R Z7072 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3570,Z7340,(R u65 Z66 65)⟩,⟨(R u84 Z947 84),Z4647,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1698 65),(R Z5500 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,Z6710,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z333 71),Z3764,(R Z7588 u28 28),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z4846 u76 76) u100 100) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1931,(R Z5650 u120 120),Z1931,Z1931⟩,⟨Z2825,(R Z6821 u68 68),Z2825,Z2825⟩⟩,⟨⟨Z551,(R Z4046 u76 76),Z7780,Z551⟩,⟨Z1373,Z5246,Z1373,Z1373⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5820 u120 120),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6923,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z777,Z4419,Z777,Z777⟩,⟨Z1574,(R Z5363 u102 102),Z1574,Z1574⟩,⟨(R u107 Z2428 107),Z6226,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3353,(R Z7132 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z159,Z3614,Z7415,Z159⟩,⟨(R u84 Z1018 84),Z4686,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1735,(R Z5534 u102 102),Z1735,Z1735⟩,⟨Z2647,(R (R Z6738 u28 28) u68 68),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z369 71),Z3854,Z7634,(R u71 Z369 71)⟩,⟨(R u84 Z1209 84),(R Z4882 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2007 71),(R (R Z5690 u100 100) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2868,(R Z6849 u68 68),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z679 78),Z4230,Z7830,(R u78 Z679 78)⟩,⟨(R u84 Z1422 84),Z5269,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5856,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3202 126),Z6969,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4471 u100 100) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1595,Z5407,Z1595,Z1595⟩,⟨Z2454,Z6374,Z2454,Z2454⟩,⟨Z3417,Z7176,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3472,Z7243,(R u1 Z18 1)⟩,⟨(R Z888 u20 20),(R Z4530 u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1639,(R (R Z5443 u100 100) u102 102),Z1639,Z1639⟩,⟨Z2500,Z6514,Z2500,Z2500⟩⟩,⟨⟨(R u78 Z290 78),Z3670,Z7480,(R u78 Z290 78)⟩,⟨Z1082,(R Z4783 u76 76),Z1082,Z1082⟩,⟨(R u107 Z1808 107),(R Z5593 u100 100),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2672,(R Z6771 u68 68),Z2672,Z2672⟩⟩,⟨⟨Z436,(R Z3927 u100 100),Z7725,Z436⟩,⟨(R u121 Z1280 121),Z5208,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2048,(R (R Z5729 u102 102) u120 120),Z2048,Z2048⟩,⟨(R u121 Z2953 121),(R Z6881 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z704 78),Z4294,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1478,(R Z5311 u120 120),Z1478,Z1478⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6010 u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3257,Z7020,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3522,Z7284,(R u65 Z34 65)⟩,⟨Z910,Z4584,Z910,Z910⟩,⟨Z1658,Z5472,Z1658,Z1658⟩,⟨(R u54 Z2573 54),Z6618,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 Z320 71),Z3739,Z7534,(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R (R Z4823 u76 76) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1871,Z5627,Z1871,Z1871⟩,⟨(R u117 Z2764 117),(R (R Z6796 u28 28) u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z493,(R Z4018 u76 76),(R Z7753 u28 28),Z493⟩,⟨Z1341,Z5229,Z1341,Z1341⟩,⟨(R u57 Z2093 57),Z5767,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3029 57),Z6899,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4350,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1541 126),(R Z5340 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6150,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3322,Z7079,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3577,(R Z7355 u28 28),(R u65 Z70 65)⟩,⟨Z969,Z4652,Z969,Z969⟩,⟨(R u65 Z1704 65),Z5508,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,(R Z6716 u68 68),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z337 7),Z3795,(R Z7592 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R (R Z4853 u76 76) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1946 u46 46),(R (R Z5657 u100 100) u102 102),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2842,(R Z6831 u68 68),Z2842,Z2842⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4196,Z7797,(R (R Z572 u28 28) u44 44)⟩,⟨Z1379,(R Z5253 u100 100),Z1379,Z1379⟩,⟨(R u108 Z2164 108),(R Z5829 u120 120),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6927,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z782 u14 14),(R Z4427 u102 102),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1580,(R (R Z5370 u102 102) u120 120),Z1580,Z1580⟩,⟨(R u107 Z2433 107),Z6306,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3372,Z7145,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3619,(R Z7434 u28 28),(R Z166 u20 20)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z4698 u120 120),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5539 u102 102) u120 120),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2655,(R Z6743 u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z389 1),Z3861,Z7642,(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),(R Z4889 u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2016 71),(R (R Z5695 u100 100) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u54 Z2882 54),(R Z6856 u68 68),(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u78 Z683 78),Z4246,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u84 Z1429 84),Z5276,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2230 107),(R Z5866 u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3209 126),Z6975,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4486 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1601,(R Z5416 u120 120),Z1601,Z1601⟩,⟨(R (R Z2479 u44 44) u64 64),Z6398,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3425,(R Z7192 u28 28),Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3434,Z7199,(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R (R Z4501 u100 100) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1606,Z5425,Z1606,Z1606⟩,⟨(R u108 Z2486 108),Z6430,(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3644,(R Z7446 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,(R Z4723 u120 120),Z1051,Z1051⟩,⟨(R (R Z1764 u100 100) u102 102),Z5550,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2660,(R Z6750 u68 68),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z401 1),Z3868,Z7687,(R u1 Z401 1)⟩,⟨(R u57 Z1239 57),(R (R Z4901 u76 76) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2023 71),(R Z5701 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u54 Z2894 54),(R Z6862 u68 68),(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u78 Z690 78),Z4262,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1443 u76 76),Z5291,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u107 Z2241 107),(R Z5958 u68 68),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6983,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3493,(R Z7254 u28 28),(R u65 Z23 65)⟩,⟨Z897,(R (R Z4544 u102 102) u120 120),Z897,Z897⟩,⟨Z1644,(R (R Z5451 u100 100) u120 120),Z1644,Z1644⟩,⟨(R u121 Z2535 121),(R Z6538 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3694,Z7501,(R u7 Z305 7)⟩,⟨Z1105,(R (R Z4796 u76 76) u120 120),Z1105,Z1105⟩,⟨Z1824,(R Z5600 u102 102),Z1824,Z1824⟩,⟨Z2683,(R Z6780 u68 68),Z2683,Z2683⟩⟩,⟨⟨Z460,(R Z3984 u76 76),(R Z7739 u28 28),Z460⟩,⟨(R (R Z1312 u28 28) u58 58),Z5214,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2054,(R Z5737 u102 102),Z2054,Z2054⟩,⟨(R u121 Z2962 121),Z6887,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4315,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1490,Z5317,Z1490,Z1490⟩,⟨Z2332,Z6046,Z2332,Z2332⟩,⟨(R Z3263 u125 125),Z7026,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3548,Z7308,(R u1 Z39 1)⟩,⟨(R Z938 u20 20),Z4630,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1672 1),Z5487,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,Z6642,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z326 71),Z3756,Z7550,(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R (R Z4835 u76 76) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u117 Z1911 117),(R Z5635 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6808 u28 28) u68 68),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4026 u76 76),(R Z7762 u28 28),(R Z518 u43 43)⟩,⟨(R Z1364 u28 28),(R Z5235 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2119 121),Z5778,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6911,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4379 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1553,(R Z5349 u120 120),Z1553,Z1553⟩,⟨Z2404,Z6182,Z2404,Z2404⟩,⟨Z3328,Z7100,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3595,Z7375,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1003 84),Z4667,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1720,(R Z5518 u120 120),Z1720,Z1720⟩,⟨Z2637,(R Z6724 u68 68),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z342 7),Z3823,Z7605,(R u7 Z342 7)⟩,⟨Z1184,(R Z4860 u76 76),Z1184,Z1184⟩,⟨(R u7 Z1987 7),(R (R Z5669 u100 100) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2850,(R (R Z6841 u28 28) u68 68),Z2850,Z2850⟩⟩,⟨⟨(R u78 Z628 78),(R Z4212 u102 102),Z7806,(R u78 Z628 78)⟩,⟨Z1388,(R Z5260 u102 102),Z1388,Z1388⟩,⟨Z2187,(R Z5840 u120 120),Z2187,Z2187⟩,⟨(R u108 Z3107 108),Z6940,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u78 Z798 78),Z4447,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1585,(R Z5394 u120 120),Z1585,Z1585⟩,⟨(R u107 Z2439 107),Z6338,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3382,Z7155,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3445,Z7210,(R u1 Z10 1)⟩,⟨Z864,(R Z4506 u100 100),Z864,Z864⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5431 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2490,(R Z6454 u28 28),Z2490,Z2490⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3651,Z7456,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1058 117),(R Z4771 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1787 u43 43),(R Z5574 u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2664,(R Z6755 u68 68),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z421 65),Z3882,Z7698,(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),(R Z5196 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2035,(R Z5710 u102 102),Z2035,Z2035⟩,⟨(R u57 Z2945 57),(R Z6867 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4271 u102 102),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5300 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2280 108),(R Z5978 u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3243,(R Z6995 u28 28),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3501,Z7265,(R u65 Z27 65)⟩,⟨(R u84 Z903 84),Z4559,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1651,(R Z5457 u102 102),Z1651,Z1651⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6562 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z310 7),Z3710,Z7510,(R u7 Z310 7)⟩,⟨Z1116,(R (R Z4802 u76 76) u102 102),Z1116,Z1116⟩,⟨Z1831,(R Z5607 u102 102),Z1831,Z1831⟩,⟨(R u84 Z2696 84),(R Z6785 u68 68),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u78 Z473 78),(R Z3996 u76 76),(R Z7745 u28 28),(R u78 Z473 78)⟩,⟨Z1322,Z5220,Z1322,Z1322⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R Z5744 u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4327 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1498 u125 125),Z5326,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2342 u125 125),Z6082,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3302 126),Z7048,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,Z7332,(R u1 Z43 1)⟩,⟨Z943,Z4644,Z943,Z943⟩,⟨(R u65 Z1692 65),Z5494,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2611 u118 118),Z6670,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z330 71),Z3760,(R Z7568 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R (R Z4842 u76 76) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u54 Z1927 54),Z5641,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6816 u68 68),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4039 u76 76) u120 120),Z7774,(R Z540 u76 76)⟩,⟨Z1369,Z5241,Z1369,Z1369⟩,⟨(R u121 Z2126 121),(R Z5787 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3057 121),Z6920,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z768,Z4399,Z768,Z768⟩,⟨Z1560,(R (R Z5360 u100 100) u120 120),Z1560,Z1560⟩,⟨Z2425,Z6206,Z2425,Z2425⟩,⟨Z3341,Z7123,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3611,Z7391,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1011 84),(R Z4682 u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1729,(R Z5530 u100 100),Z1729,Z1729⟩,⟨Z2644,(R Z6734 u68 68),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z363 71),Z3833,Z7615,(R u71 Z363 71)⟩,⟨(R Z1205 u20 20),(R Z4877 u76 76),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1995 7),(R Z5686 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2864 117),(R (R Z6846 u28 28) u68 68),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u78 Z635 78),Z4223,Z7821,(R u78 Z635 78)⟩,⟨Z1392,(R (R Z5265 u102 102) u120 120),Z1392,Z1392⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5851 u120 120),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u108 Z3117 108),(R Z6961 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z809 u76 76),(R Z4460 u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1590,Z5403,Z1590,Z1590⟩,⟨(R u107 Z2444 107),(R Z6362 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3388,Z7165,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,Z7227,(R u1 Z15 1)⟩,⟨Z884,(R Z4523 u102 102),Z884,Z884⟩,⟨Z1635,(R Z5440 u120 120),Z1635,Z1635⟩,⟨(R u108 Z2497 108),(R Z6494 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨Z270,Z3661,Z7466,Z270⟩,⟨Z1076,(R Z4778 u76 76),Z1076,Z1076⟩,⟨(R Z1791 u43 43),(R Z5585 u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2668,(R Z6761 u68 68),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z428 65),(R Z3895 u76 76),Z7713,(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),Z5202,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2042,(R Z5715 u102 102),Z2042,Z2042⟩,⟨(R u121 Z2949 121),(R Z6875 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 Z701 78),Z4283,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1474,Z5305,Z1474,Z1474⟩,⟨Z2310,(R Z5998 u68 68),Z2310,Z2310⟩,⟨Z3254,Z7011,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,Z7273,(R u65 Z31 65)⟩,⟨Z907,Z4570,Z907,Z907⟩,⟨Z1655,Z5467,Z1655,Z1655⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6594,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3733,(R Z7526 u28 28),(R u7 Z317 7)⟩,⟨(R Z1127 u118 118),(R Z4813 u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1842 u44 44),Z5616,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u117 Z2757 117),(R Z6791 u68 68),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4007 u76 76) u102 102),(R Z7749 u28 28),(R u78 Z485 78)⟩,⟨Z1337,(R Z5224 u102 102),Z1337,Z1337⟩,⟨Z2083,(R Z5752 u102 102),Z2083,Z2083⟩,⟨(R u57 Z3019 57),Z6895,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4342,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1535 126),Z5335,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2347 u125 125),Z6126,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3317,Z7074,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,Z7346,(R u65 Z67 65)⟩,⟨(R u84 Z948 84),Z4648,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1700 65),Z5502,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,(R Z6713 u68 68),Z2620,Z2620⟩⟩,⟨⟨Z334,Z3776,(R Z7589 u28 28),Z334⟩,⟨(R u71 Z1165 71),(R (R Z4849 u76 76) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u54 Z1934 54),(R Z5651 u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2830,(R Z6822 u68 68),Z2830,Z2830⟩⟩,⟨⟨Z557,Z4191,Z7788,Z557⟩,⟨Z1375,(R (R Z5247 u100 100) u102 102),Z1375,Z1375⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5822,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3071,Z6924,Z3071,Z3071⟩⟩,⟨⟨Z778,(R Z4422 u100 100),Z778,Z778⟩,⟨Z1577,(R Z5365 u102 102),Z1577,Z1577⟩,⟨Z2429,(R Z6254 u28 28),Z2429,Z2429⟩,⟨Z3355,(R Z7135 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3615,Z7416,(R Z162 u20 20)⟩,⟨(R u84 (R Z1019 u68 68) 84),Z4687,(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1737,(R Z5535 u102 102),Z1737,Z1737⟩,⟨Z2649,(R Z6739 u68 68),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z370 71),Z3858,Z7636,(R u71 Z370 71)⟩,⟨Z1210,(R Z4883 u76 76),Z1210,Z1210⟩,⟨(R u71 Z2010 71),(R Z5691 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2869,(R Z6851 u68 68),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z680 78),Z4231,Z7835,(R u78 Z680 78)⟩,⟨Z1424,Z5271,Z1424,Z1424⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5860 u120 120),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3203 126),Z6970,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4474 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1597,(R Z5409 u120 120),Z1597,Z1597⟩,⟨Z2463,Z6382,Z2463,Z2463⟩,⟨Z3418,Z7181,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3475,(R Z7248 u28 28),(R u65 Z19 65)⟩,⟨(R u84 Z891 84),(R Z4531 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1640,(R Z5444 u100 100),Z1640,Z1640⟩,⟨Z2504,Z6522,Z2504,Z2504⟩⟩,⟨⟨(R Z296 u102 102),Z3675,Z7481,(R Z296 u102 102)⟩,⟨(R u54 Z1083 54),(R (R Z4787 u76 76) u100 100),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z1814 u100 100),(R (R Z5595 u100 100) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2674,(R Z6772 u68 68),Z2674,Z2674⟩⟩,⟨⟨Z440,(R Z3931 u102 102),Z7732,Z440⟩,⟨Z1282,Z5209,Z1282,Z1282⟩,⟨Z2049,(R Z5730 u102 102),Z2049,Z2049⟩,⟨(R u121 Z2955 121),(R Z6883 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z705,(R Z4303 u120 120),Z705,Z705⟩,⟨Z1481,Z5312,Z1481,Z1481⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6018 u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R Z3258 u125 125),Z7021,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨Z35,Z3524,Z7285,Z35⟩,⟨Z915,Z4587,Z915,Z915⟩,⟨Z1659,Z5481,Z1659,Z1659⟩,⟨(R u54 Z2579 54),Z6622,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u71 Z321 71),Z3741,Z7541,(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R Z4825 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1893,(R Z5629 u120 120),Z1893,Z1893⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6797 u68 68),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z496,(R Z4019 u76 76),(R Z7754 u28 28),Z496⟩,⟨Z1355,Z5230,Z1355,Z1355⟩,⟨(R u57 Z2100 57),(R Z5771 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3031 57),Z6900,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4358 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5341 u102 102),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u126 Z2386 126),Z6158,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3323,Z7080,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3579,(R Z7357 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),Z4654,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1706,(R Z5509 u100 100),Z1706,Z1706⟩,⟨Z2632,(R Z6717 u68 68),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z338 7),Z3799,(R Z7594 u28 28),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R (R Z4854 u76 76) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,(R (R (R Z5660 u100 100) u102 102) u120 120),Z1977,Z1977⟩,⟨Z2843,(R Z6832 u68 68),Z2843,Z2843⟩⟩,⟨⟨Z599,Z4199,Z7798,Z599⟩,⟨Z1381,(R (R Z5255 u100 100) u120 120),Z1381,Z1381⟩,⟨(R u108 Z2166 108),Z5831,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6929,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z783,Z4430,Z783,Z783⟩,⟨Z1581,(R Z5371 u102 102),Z1581,Z1581⟩,⟨(R u107 Z2434 107),(R Z6310 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3373,Z7147,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z194,Z3620,Z7436,Z194⟩,⟨Z1023,(R Z4699 u120 120),Z1023,Z1023⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5540 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2656,(R Z6745 u68 68),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z392 1),Z3862,(R Z7645 u28 28),(R u1 Z392 1)⟩,⟨Z1222,(R (R Z4891 u76 76) u120 120),Z1222,Z1222⟩,⟨(R u71 Z2018 71),(R Z5696 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2884,(R Z6857 u68 68),Z2884,Z2884⟩⟩,⟨⟨(R u78 Z684 78),Z4248,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u84 Z1431 84),Z5285,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u107 Z2232 107),(R Z5867 u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6976,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4490 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1602,(R Z5419 u100 100),Z1602,Z1602⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6406,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3427,Z7193,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,Z7200,(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R Z4502 u100 100) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1614,(R Z5428 u120 120),Z1614,Z1614⟩,⟨(R u108 Z2487 108),Z6438,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3645,(R Z7448 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1053 117),(R Z4724 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1765,Z5560,Z1765,Z1765⟩,⟨Z2661,(R Z6751 u68 68),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z402 1),Z3875,(R Z7689 u28 28),(R u1 Z402 1)⟩,⟨(R u57 Z1242 57),(R (R Z4902 u76 76) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2024,(R (R Z5705 u100 100) u120 120),Z2024,Z2024⟩,⟨Z2897,(R Z6863 u68 68),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z691 78),(R Z4266 u100 100),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1447,Z5292,Z1447,Z1447⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5962 u68 68),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6987,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3495,(R Z7255 u28 28),(R u65 Z24 65)⟩,⟨Z899,(R Z4547 u102 102),Z899,Z899⟩,⟨Z1646,(R Z5453 u100 100),Z1646,Z1646⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6542 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3696,Z7503,(R u7 Z306 7)⟩,⟨Z1107,(R Z4797 u76 76),Z1107,Z1107⟩,⟨Z1825,(R Z5602 u102 102),Z1825,Z1825⟩,⟨(R Z2689 u20 20),(R Z6782 u68 68),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R Z462 u14 14),(R Z3986 u76 76),(R Z7741 u28 28),(R Z462 u14 14)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5215,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2055,(R (R Z5740 u102 102) u120 120),Z2055,Z2055⟩,⟨(R u121 Z2963 121),Z6888,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4316,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1495 u125 125),Z5321,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2334,(R Z6062 u28 28),Z2334,Z2334⟩,⟨(R u126 Z3291 126),Z7036,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3550,Z7309,(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z4632,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u1 Z1674 1),Z5488,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2602,Z6646,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z327 71),Z3757,Z7558,(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R Z4837 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u117 Z1914 117),Z5637,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z6810 u68 68),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4027 u76 76),(R Z7768 u28 28),(R Z519 u43 43)⟩,⟨(R Z1365 u28 28),(R Z5236 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5780 u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3048 121),Z6912,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z754,Z4383,Z754,Z754⟩,⟨Z1554,Z5351,Z1554,Z1554⟩,⟨Z2409,Z6190,Z2409,Z2409⟩,⟨Z3333,Z7102,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3596,Z7377,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1005 84),Z4670,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1723,Z5519,Z1723,Z1723⟩,⟨Z2640,(R Z6726 u68 68),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z343 7),Z3824,Z7607,(R u7 Z343 7)⟩,⟨Z1196,(R Z4862 u76 76),Z1196,Z1196⟩,⟨(R u7 Z1990 7),(R Z5670 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2851 u53 53),(R (R Z6842 u28 28) u68 68),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u78 Z629 78),Z4214,Z7809,(R u78 Z629 78)⟩,⟨Z1389,(R Z5261 u102 102),Z1389,Z1389⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5841,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u108 Z3114 108),Z6947,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u78 Z799 78),Z4450,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1586,Z5396,Z1586,Z1586⟩,⟨(R u107 Z2440 107),Z6342,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3384,Z7156,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3446,(R Z7217 u28 28),(R u1 Z12 1)⟩,⟨Z869,(R Z4510 u100 100),Z869,Z869⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5432 u102 102),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u108 Z2491 108),Z6466,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨Z247,Z3654,Z7461,Z247⟩,⟨(R u117 Z1064 117),(R (R Z4773 u76 76) u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1788,Z5576,Z1788,Z1788⟩,⟨Z2665,(R Z6756 u68 68),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z422 65),Z3883,Z7707,(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R Z5197 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2036,(R Z5711 u102 102),Z2036,Z2036⟩,⟨(R u57 Z2946 57),(R Z6868 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4272 u102 102),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5301,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5986 u68 68),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3245,(R Z6996 u28 28),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3503,Z7267,(R u65 Z28 65)⟩,⟨(R u84 Z904 84),Z4562,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1652,(R Z5458 u102 102),Z1652,Z1652⟩,⟨(R u121 Z2547 121),(R Z6566 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3712,Z7511,(R u7 Z314 7)⟩,⟨(R Z1124 u118 118),(R Z4807 u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1834,Z5611,Z1834,Z1834⟩,⟨(R u84 Z2701 84),(R Z6786 u68 68),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z476,(R Z3998 u76 76),(R Z7746 u28 28),Z476⟩,⟨Z1326,Z5221,Z1326,Z1326⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5745 u102 102),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6892,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4330,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1499 u125 125),Z5327,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2344 u125 125),Z6094,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3303 126),Z7051,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3568,Z7334,(R u1 Z44 1)⟩,⟨(R u84 Z944 84),Z4645,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1694 65),(R Z5496 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2612 u118 118),Z6682,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 Z331 71),Z3762,(R Z7578 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R (R Z4843 u76 76) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1928,Z5642,Z1928,Z1928⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6817 u68 68),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z547,(R Z4042 u76 76),Z7776,Z547⟩,⟨Z1370,Z5242,Z1370,Z1370⟩,⟨(R u121 Z2128 121),Z5817,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6921,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z775,(R Z4411 u120 120),Z775,Z775⟩,⟨Z1564,(R Z5361 u100 100),Z1564,Z1564⟩,⟨(R Z2426 u43 43),Z6214,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3351,(R Z7129 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3612,Z7404,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1014 84),(R Z4683 u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1732,(R Z5531 u100 100),Z1732,Z1732⟩,⟨Z2645,(R Z6735 u68 68),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z364 71),Z3835,Z7616,(R u71 Z364 71)⟩,⟨(R Z1207 u20 20),(R Z4878 u76 76),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1996 7),(R Z5687 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2865 117),(R (R Z6847 u28 28) u68 68),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z644,Z4226,Z7824,Z644⟩,⟨Z1393,(R Z5266 u102 102),Z1393,Z1393⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5854 u120 120),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3119,Z6964,Z3119,Z3119⟩⟩,⟨⟨Z811,Z4467,Z811,Z811⟩,⟨Z1592,(R Z5405 u120 120),Z1592,Z1592⟩,⟨(R u107 Z2446 107),Z6366,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3390,Z7166,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3470,Z7231,(R u1 Z16 1)⟩,⟨(R Z885 u20 20),(R Z4526 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1637,Z5441,Z1637,Z1637⟩,⟨(R u108 Z2498 108),Z6502,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z285,Z3663,Z7469,Z285⟩,⟨Z1077,(R (R Z4781 u76 76) u120 120),Z1077,Z1077⟩,⟨(R u107 Z1802 107),Z5586,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2669,(R Z6762 u68 68),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z430 65),Z3915,Z7715,(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R Z5205 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2044,(R Z5716 u102 102),Z2044,Z2044⟩,⟨(R u121 Z2951 121),(R Z6876 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z702 78),Z4286,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1475,Z5306,Z1475,Z1475⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6002 u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3255,Z7016,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,Z7275,(R u65 Z32 65)⟩,⟨Z908,(R Z4578 u120 120),Z908,Z908⟩,⟨Z1656,Z5468,Z1656,Z1656⟩,⟨Z2560,Z6602,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z318 71),Z3735,(R Z7529 u28 28),(R u71 Z318 71)⟩,⟨(R Z1128 u118 118),(R (R Z4815 u76 76) u102 102),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1843 u44 44),Z5625,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u117 Z2758 117),(R Z6794 u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z486,(R Z4010 u76 76),(R Z7751 u28 28),Z486⟩,⟨Z1339,Z5225,Z1339,Z1339⟩,⟨(R u57 Z2089 57),Z5762,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),Z6896,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4347,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5337 u120 120),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u126 Z2377 126),Z6138,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3318,Z7075,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3574,Z7348,(R u65 Z68 65)⟩,⟨(R u84 Z950 84),Z4650,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1701 65),(R Z5506 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,(R Z6714 u68 68),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z335 7),Z3787,(R Z7590 u28 28),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R (R Z4851 u76 76) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1937,Z5652,Z1937,Z1937⟩,⟨Z2832,(R Z6824 u68 68),Z2832,Z2832⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4192,Z7789,(R (R Z569 u28 28) u44 44)⟩,⟨Z1376,(R Z5248 u100 100),Z1376,Z1376⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5825 u120 120),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6925,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z779 u14 14),(R Z4423 u100 100),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1578,(R Z5366 u102 102),Z1578,Z1578⟩,⟨Z2430,Z6294,Z2430,Z2430⟩,⟨Z3357,Z7138,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z163,Z3616,Z7418,Z163⟩,⟨(R u84 (R Z1020 u68 68) 84),Z4688,(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1746,(R Z5536 u102 102),Z1746,Z1746⟩,⟨Z2651,(R Z6740 u68 68),Z2651,Z2651⟩⟩,⟨⟨(R Z386 u68 68),Z3859,Z7637,(R Z386 u68 68)⟩,⟨(R u84 Z1213 84),(R (R Z4886 u76 76) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2012 71),(R Z5692 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2876 u120 120),(R Z6853 u68 68),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u78 Z681 78),Z4232,Z7846,(R u78 Z681 78)⟩,⟨(R u84 Z1425 84),(R Z5274 u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5861 u120 120),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3205 126),Z6971,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4482 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1598,Z5410,Z1598,Z1598⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6390,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3422,Z7183,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R Z7249 u28 28),(R u65 Z20 65)⟩,⟨(R u84 Z892 84),(R Z4535 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1641,(R Z5446 u100 100),Z1641,Z1641⟩,⟨Z2507,Z6526,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z302 7),Z3689,Z7489,(R u7 Z302 7)⟩,⟨Z1088,(R (R Z4788 u76 76) u102 102),Z1088,Z1088⟩,⟨Z1819,(R Z5596 u100 100),Z1819,Z1819⟩,⟨Z2677,(R Z6774 u68 68),Z2677,Z2677⟩⟩,⟨⟨Z450,Z3947,(R Z7733 u28 28),Z450⟩,⟨Z1288,(R Z5210 u100 100),Z1288,Z1288⟩,⟨Z2050,(R Z5732 u102 102),Z2050,Z2050⟩,⟨(R u121 Z2956 121),Z6884,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4306,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1484,Z5313,Z1484,Z1484⟩,⟨(R Z2321 u61 61),(R Z6022 u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R Z3259 u125 125),Z7022,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,Z7290,(R u1 Z36 1)⟩,⟨Z917,Z4621,Z917,Z917⟩,⟨(R u1 Z1663 1),Z5482,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2584 u58 58),Z6626,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z3750,Z7546,(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R Z4830 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1894 u53 53),Z5631,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6798 u68 68),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z499,(R Z4022 u76 76),(R Z7757 u28 28),Z499⟩,⟨Z1358,(R Z5232 u120 120),Z1358,Z1358⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5774,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3033 57),Z6901,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4359 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1544 126),Z5344,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6162,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3325,Z7088,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3589,Z7365,(R Z87 u68 68)⟩,⟨(R u84 Z998 84),(R Z4662 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1712,(R Z5510 u102 102),Z1712,Z1712⟩,⟨Z2633,(R Z6719 u68 68),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z339 7),Z3818,(R Z7595 u28 28),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z4856 u76 76) u102 102) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1981 7),(R (R Z5661 u100 100) u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2847 u53 53),(R Z6834 u68 68),(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨(R Z620 u14 14),Z4200,Z7800,(R Z620 u14 14)⟩,⟨Z1384,(R Z5256 u100 100),Z1384,Z1384⟩,⟨(R u108 Z2173 108),(R Z5835 u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3102,Z6930,Z3102,Z3102⟩⟩,⟨⟨(R u78 Z787 78),Z4440,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1582,(R Z5372 u102 102),Z1582,Z1582⟩,⟨Z2435,Z6318,Z2435,Z2435⟩,⟨Z3375,Z7149,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3633,Z7437,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R Z4700 u120 120),Z1044,Z1044⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5541 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2657,(R Z6746 u68 68),Z2657,Z2657⟩⟩,⟨⟨(R u1 Z395 1),Z3863,Z7667,(R u1 Z395 1)⟩,⟨(R u84 Z1225 84),(R Z4892 u76 76),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2019 71),(R Z5697 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2885,(R Z6858 u68 68),Z2885,Z2885⟩⟩,⟨⟨(R u78 Z686 78),Z4255,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1433,Z5286,Z1433,Z1433⟩,⟨(R u107 Z2233 107),Z5868,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3211,Z6980,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z847 65),(R Z4492 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1603,(R Z5420 u102 102),Z1603,Z1603⟩,⟨(R u108 Z2481 108),(R Z6410 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3428,Z7194,Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3439,Z7203,(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R (R Z4503 u100 100) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5429,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2488,Z6442,Z2488,Z2488⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3647,(R Z7450 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,(R Z4727 u120 120),Z1054,Z1054⟩,⟨Z1768,(R Z5563 u120 120),Z1768,Z1768⟩,⟨Z2662,(R Z6753 u68 68),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z415 65),Z3880,(R Z7690 u28 28),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R Z4903 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2030,(R (R Z5706 u100 100) u120 120),Z2030,Z2030⟩,⟨(R u57 Z2940 57),(R Z6864 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4267 u100 100),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1461,(R Z5295 u120 120),Z1461,Z1461⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5970 u68 68),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6993 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3498,Z7258,(R u65 Z25 65)⟩,⟨(R u84 Z901 84),(R Z4548 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1649,(R Z5454 u102 102),Z1649,Z1649⟩,⟨(R u121 Z2541 121),(R Z6550 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3707,Z7505,(R u7 Z308 7)⟩,⟨Z1108,(R Z4799 u76 76),Z1108,Z1108⟩,⟨Z1828,(R (R Z5605 u102 102) u120 120),Z1828,Z1828⟩,⟨(R Z2691 u20 20),(R (R Z6783 u28 28) u68 68),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R Z465 u14 14),(R Z3990 u76 76),(R Z7742 u28 28),(R Z465 u14 14)⟩,⟨Z1316,Z5217,Z1316,Z1316⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z5741 u102 102),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6889,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z719 7),Z4318,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1496 u125 125),Z5322,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2336,Z6070,Z2336,Z2336⟩,⟨(R u126 Z3293 126),(R Z7043 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,Z7320,(R u1 Z41 1)⟩,⟨(R Z941 u20 20),(R Z4639 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u1 Z1675 1),(R Z5491 u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2607 u118 118),Z6650,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 Z328 71),Z3758,Z7559,(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1919 u102 102),Z5638,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z6811 u68 68),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4030 u76 76),Z7769,(R u107 Z535 107)⟩,⟨Z1367,Z5237,Z1367,Z1367⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5781,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3055 121),Z6917,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z758,Z4384,Z758,Z758⟩,⟨Z1557,(R (R Z5352 u100 100) u102 102),Z1557,Z1557⟩,⟨Z2411,(R Z6194 u28 28),Z2411,Z2411⟩,⟨Z3337,Z7111,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3609,Z7383,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1007 84),Z4671,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1724,(R Z5527 u100 100),Z1724,Z1724⟩,⟨Z2642,(R Z6731 u68 68),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z344 7),Z3825,Z7609,(R u7 Z344 7)⟩,⟨Z1197,(R (R Z4865 u76 76) u120 120),Z1197,Z1197⟩,⟨(R u7 Z1992 7),(R Z5682 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2862 117),(R (R Z6843 u28 28) u68 68),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4215,Z7810,(R u78 Z631 78)⟩,⟨Z1390,(R Z5262 u102 102),Z1390,Z1390⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5844 u120 120),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3115,Z6950,Z3115,Z3115⟩⟩,⟨⟨(R u78 Z800 78),(R Z4457 u120 120),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1588,Z5398,Z1588,Z1588⟩,⟨Z2441,Z6350,Z2441,Z2441⟩,⟨Z3385,Z7158,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3447,Z7220,(R u1 Z13 1)⟩,⟨Z881,(R Z4514 u102 102),Z881,Z881⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5433,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2493 108),Z6482,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R Z268 u14 14),Z3656,Z7463,(R Z268 u14 14)⟩,⟨(R u117 Z1067 117),(R Z4774 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1789 u43 43),(R Z5578 u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2666,(R Z6757 u68 68),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z424 65),Z3885,Z7709,(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),Z5198,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2038,(R Z5712 u102 102),Z2038,Z2038⟩,⟨(R u57 Z2947 57),(R Z6869 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4274,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5302,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2295,(R (R Z5990 u28 28) u68 68),Z2295,Z2295⟩,⟨Z3246,(R Z6999 u28 28),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,Z7269,(R u65 Z29 65)⟩,⟨(R u84 Z905 84),Z4566,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1653,(R (R Z5461 u102 102) u120 120),Z1653,Z1653⟩,⟨(R u121 Z2548 121),Z6570,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3713,Z7513,(R u7 Z315 7)⟩,⟨(R Z1125 u118 118),(R (R Z4810 u76 76) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1837,(R Z5614 u120 120),Z1837,Z1837⟩,⟨(R u84 Z2707 84),(R Z6788 u68 68),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u78 Z483 78),(R (R Z4002 u76 76) u100 100),(R Z7747 u28 28),(R u78 Z483 78)⟩,⟨Z1328,Z5222,Z1328,Z1328⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5750 u102 102) u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6893,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4331,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1530 126),(R Z5328 u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2345 u125 125),Z6098,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3306 126),Z7061,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3569,Z7338,(R u1 Z45 1)⟩,⟨(R u84 Z945 84),Z4646,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1695 65),Z5498,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z6702,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z332 71),Z3763,Z7581,(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R (R Z4844 u76 76) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u54 Z1930 54),(R Z5644 u120 120),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6818 u68 68),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z548,(R Z4044 u76 76),Z7777,Z548⟩,⟨Z1372,(R Z5244 u120 120),Z1372,Z1372⟩,⟨Z2136,Z5818,Z2136,Z2136⟩,⟨(R u121 Z3059 121),(R Z6922 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z776,Z4416,Z776,Z776⟩,⟨Z1566,(R Z5362 u100 100),Z1566,Z1566⟩,⟨(R Z2427 u43 43),Z6222,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3352,(R Z7130 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z156,Z3613,(R Z7413 u28 28),Z156⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z4684 u120 120),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1734,(R Z5532 u102 102),Z1734,Z1734⟩,⟨Z2646,(R Z6737 u68 68),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z368 71),Z3837,Z7625,(R u71 Z368 71)⟩,⟨(R Z1208 u20 20),(R (R Z4880 u76 76) u120 120),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1997 7),(R Z5688 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2866 117),(R Z6848 u68 68),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z651,Z4228,Z7825,Z651⟩,⟨Z1421,(R Z5267 u102 102),Z1421,Z1421⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5855,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3200 126),Z6965,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4470 u100 100) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1594,Z5406,Z1594,Z1594⟩,⟨Z2451,Z6370,Z2451,Z2451⟩,⟨Z3413,Z7172,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3471,Z7241,(R u1 Z17 1)⟩,⟨(R Z887 u20 20),(R Z4527 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1638,Z5442,Z1638,Z1638⟩,⟨(R u108 Z2499 108),Z6506,(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u78 Z287 78),Z3665,Z7472,(R u78 Z287 78)⟩,⟨Z1079,(R Z4782 u76 76),Z1079,Z1079⟩,⟨(R u107 Z1805 107),(R (R Z5587 u100 100) u102 102),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2671,(R (R Z6769 u28 28) u68 68),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z431 65),Z3923,Z7716,(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),Z5207,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2047,(R Z5726 u102 102),Z2047,Z2047⟩,⟨(R u121 Z2952 121),(R Z6877 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z703 78),Z4291,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1476,(R Z5310 u120 120),Z1476,Z1476⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6006 u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3256,Z7017,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3521,Z7276,(R u65 Z33 65)⟩,⟨Z909,(R Z4579 u120 120),Z909,Z909⟩,⟨Z1657,(R Z5470 u120 120),Z1657,Z1657⟩,⟨(R u54 Z2567 54),Z6610,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 Z319 71),Z3737,Z7532,(R u71 Z319 71)⟩,⟨Z1129,(R Z4820 u76 76),Z1129,Z1129⟩,⟨(R Z1844 u44 44),Z5626,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u117 Z2761 117),(R Z6795 u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4017 u76 76),(R Z7752 u28 28),(R Z490 u76 76)⟩,⟨Z1340,Z5227,Z1340,Z1340⟩,⟨(R u57 Z2091 57),(R Z5765 u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3022 57),Z6898,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4348,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1539 126),Z5339,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2380 126),Z6142,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3319,Z7077,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R Z7354 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),Z4651,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1703 65),(R Z5507 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2626,(R Z6715 u68 68),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z336 7),Z3789,(R Z7591 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R (R Z4852 u76 76) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u54 Z1940 54),(R (R Z5655 u100 100) u102 102),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2834,(R (R Z6829 u28 28) u68 68),Z2834,Z2834⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4195,Z7790,(R (R Z570 u28 28) u44 44)⟩,⟨Z1378,(R Z5252 u100 100),Z1378,Z1378⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5827,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6926,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z780 u14 14),(R Z4426 u102 102),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1579,(R Z5367 u102 102),Z1579,Z1579⟩,⟨Z2431,Z6298,Z2431,Z2431⟩,⟨Z3359,Z7140,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3618,Z7427,(R Z164 u20 20)⟩,⟨(R u84 (R Z1021 u68 68) 84),Z4691,(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z1758,(R Z5537 u102 102),Z1758,Z1758⟩,⟨Z2652,(R Z6741 u68 68),Z2652,Z2652⟩⟩,⟨⟨Z387,Z3860,Z7641,Z387⟩,⟨(R u84 Z1219 84),(R Z4888 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2013 71),(R Z5693 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u54 Z2881 54),(R Z6854 u68 68),(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4243 u120 120),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1427,Z5275,Z1427,Z1427⟩,⟨(R u107 Z2226 107),Z5862,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3206 126),Z6973,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4483 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1600,(R Z5415 u120 120),Z1600,Z1600⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6394,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3424,Z7189,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R Z7250 u28 28),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),(R (R Z4542 u102 102) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1642,(R Z5447 u100 100),Z1642,Z1642⟩,⟨(R u57 Z2509 57),Z6530,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z303 7),Z3690,(R Z7491 u28 28),(R u7 Z303 7)⟩,⟨(R u54 Z1089 54),(R Z4793 u76 76),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1821,(R Z5597 u100 100),Z1821,Z1821⟩,⟨Z2678,(R Z6777 u68 68),Z2678,Z2678⟩⟩,⟨⟨Z455,Z3955,(R Z7734 u28 28),Z455⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5211 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2052,(R (R Z5735 u102 102) u120 120),Z2052,Z2052⟩,⟨(R u121 Z2957 121),Z6885,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4308,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1485,Z5314,Z1485,Z1485⟩,⟨Z2325,(R Z6026 u68 68),Z2325,Z2325⟩,⟨(R Z3260 u125 125),Z7024,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,Z7292,(R u1 Z37 1)⟩,⟨Z932,Z4623,Z932,Z932⟩,⟨(R u1 Z1666 1),Z5483,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2589,Z6630,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z324 71),Z3753,Z7547,(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R Z4831 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1897 u53 53),Z5632,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6799 u68 68),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z514,(R Z4023 u76 76),(R Z7760 u28 28),Z514⟩,⟨Z1361,Z5233,Z1361,Z1361⟩,⟨(R u121 Z2115 121),(R Z5776 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3045 121),Z6905,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4364,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5346,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6174,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3326,Z7090,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3591,Z7370,Z88⟩,⟨(R u84 Z1000 84),(R Z4663 u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1713,Z5511,Z1713,Z1713⟩,⟨Z2634,(R Z6720 u68 68),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z340 7),Z3821,(R Z7596 u28 28),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R (R Z4857 u76 76) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1984 7),(R (R Z5662 u100 100) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2848 u53 53),(R (R Z6839 u28 28) u68 68),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4210 u102 102),Z7801,(R Z621 u14 14)⟩,⟨Z1385,(R Z5257 u100 100),Z1385,Z1385⟩,⟨(R u108 Z2175 108),(R Z5836 u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3104,Z6931,Z3104,Z3104⟩⟩,⟨⟨(R u78 Z788 78),Z4442,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1583,Z5376,Z1583,Z1583⟩,⟨Z2437,Z6322,Z2437,Z2437⟩,⟨Z3378,Z7152,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3641,(R Z7444 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1046 u53 53),Z4702,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1762 u100 100),Z5545,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2658,(R Z6747 u68 68),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z396 1),Z3864,Z7668,(R u1 Z396 1)⟩,⟨(R Z1232 u120 120),(R Z4893 u76 76),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2021 71),(R (R Z5699 u100 100) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2888,(R Z6860 u68 68),Z2888,Z2888⟩⟩,⟨⟨(R u78 Z687 78),Z4259,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u84 Z1435 84),Z5287,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2234 107),(R Z5872 u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3231,Z6981,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z849 65),(R Z4494 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1604,Z5421,Z1604,Z1604⟩,⟨Z2482,Z6418,Z2482,Z2482⟩,⟨Z3430,Z7195,Z3430,Z3430⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40014 ok40014)
