import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s10989 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 123709622509721) (lf 128654940913716) (lf 104458571202602)) (node (lf 2214830105) (lf 61030076604459) (lf 8043591147639215128600) (lf 2214830105)) (node (lf 12282405043) (lf 140204243140798) (lf 1035930176930496570) (lf 12282405043)) (node (lf 663621) (lf 3473789) (lf 972874282441244684) (lf 663621))) (node (node (lf 9887797121271134814221) (lf 69825498701915) (lf 123157785346106) (lf 7969930293024530235454)) (node (lf 1368103) (lf 139654017663206) (lf 819747499211669544) (lf 1368103)) (node (lf 991287) (lf 3227941) (lf 1144040757646000230) (lf 991287)) (node (lf 1704141) (lf 123155503644696) (lf 891795194289405974) (lf 1704141))) (node (node (lf 84023517546408279781031942) (lf 123710025113761) (lf 119860995244116) (lf 84023517546408279781031942)) (node (lf 96768365985928) (lf 1859763) (lf 7527091336166825705524) (lf 96768365985928)) (node (lf 1482925) (lf 3342667) (lf 855758700152176648) (lf 1482925)) (node (lf 14698586323) (lf 10469965852) (lf 1071961172301299738) (lf 14698586323))) (node (node (lf 50031738724379) (lf 108203214782563297027211302) (lf 128657893703776) (lf 50031738724379)) (node (lf 1351106279510458380) (lf 16577650871) (lf 1008905280631341108) (lf 1351106279510458380)) (node (lf 516145) (lf 3359083) (lf 972858889278226444) (lf 516145)) (node (lf 9076798001593970114710) (lf 117659287601196) (lf 8191327236412815376420) (lf 9076798001593970114710)))) (node (node (node (lf 188423) (lf 123159866671256) (lf 102266795671606) (lf 1071965570347876394)) (node (lf 123705863938201) (lf 1949931) (lf 9371756720948718764056) (lf 123705863938201)) (node (lf 1499191) (lf 3195149) (lf 8265105231896812109908) (lf 1499191)) (node (lf 663561) (lf 3383707) (lf 1071975465952673804) (lf 663561))) (node (node (lf 1812127763) (lf 123710025195735) (lf 12483231802) (lf 1071965570347909190)) (node (lf 15436529831) (lf 16175186096) (lf 963862687287787560) (lf 15436529831)) (node (lf 335897) (lf 3375405) (lf 1071961172771455038) (lf 335897)) (node (lf 7449731147) (lf 94568469331996) (lf 8191327228716233981974) (lf 7449731147))) (node (node (lf 1253401) (lf 1859683) (lf 14228062292) (lf 1253401)) (node (lf 58826892337187) (lf 958549) (lf 819754096281436212) (lf 58826892337187)) (node (lf 1564735) (lf 3424597) (lf 1071931485487185928) (lf 1564735)) (node (lf 12544308436063486509076) (lf 102265856147496) (lf 738678302637850656) (lf 12544308436063486509076))) (node (node (lf 18143888236565) (lf 1071983720075411622) (lf 131956831289446) (lf 18143888236565)) (node (lf 11812577444) (lf 1007707) (lf 837769594302578742) (lf 11812577444)) (node (lf 175926021586976) (lf 3285391) (lf 118753161592844) (lf 175926021586976)) (node (lf 6510288983) (lf 128654404042796) (lf 91264431505446) (lf 6510288983)))) (node (node (node (lf 79790579942186610048679940) (lf 12765696389844703002650) (lf 119858981978166) (lf 7305766433879904206896)) (node (lf 15033704600) (lf 69826572574827) (lf 1053925883742339096) (lf 15033704600)) (node (lf 855784546461073558) (lf 3260687) (lf 981902374564741206) (lf 855784546461073558)) (node (lf 12175328513094859710530) (lf 12214255623) (lf 972858889278275604) (lf 12175328513094859710530))) (node (node (lf 46731190509573) (lf 123160269373654) (lf 119860458373196) (lf 1071975465952673866)) (node (lf 335881) (lf 974947) (lf 1053934679835361320) (lf 335881)) (node (lf 34638576050203) (lf 3391803) (lf 720650709317664776) (lf 34638576050203)) (node (lf 132506252353741) (lf 112160655638556) (lf 972865486348091418) (lf 132506252353741))) (node (node (lf 88520954929289) (lf 15772475619) (lf 139652339056726) (lf 88520954929289)) (node (lf 10994520702001000833058) (lf 8523800679) (lf 8265096207105371308084) (lf 10994520702001000833058)) (node (lf 8523341883) (lf 3359067) (lf 855758700957646856) (lf 8523341883)) (node (lf 52232641372183) (lf 128654135607336) (lf 936836688792600608) (lf 52232641372183))) (node (node (lf 1279039888305635348) (lf 925799) (lf 15704457322) (lf 1279039888305635348)) (node (lf 1450033) (lf 69826438225983) (lf 981884782378696758) (lf 1450033)) (node (lf 14295867589) (lf 3252619) (lf 855774093314916364) (lf 14295867589)) (node (lf 66526963769429) (lf 100067638165556) (lf 1071947978161864742) (lf 66526963769429)))) (node (node (node (lf 11275534473) (lf 1794258) (lf 139650191573046) (lf 1071953475720003632)) (node (lf 88253503491431971867082756) (lf 140203907735787) (lf 8264952085320225423400) (lf 88253503491431971867082756)) (node (lf 1107989974220062870) (lf 3326231) (lf 1053962167626055770) (lf 1107989974220062870)) (node (lf 42336231399437) (lf 98966247473176) (lf 8191075026037589147668) (lf 42336231399437))) (node (node (lf 116558702772373) (lf 1585320401457315920) (lf 131955086458956) (lf 116558702772373)) (node (lf 97318121808009) (lf 2023651) (lf 954857687056285740) (lf 97318121808009)) (node (lf 12752216242) (lf 3408193) (lf 747672307753074696) (lf 12752216242)) (node (lf 5839167571) (lf 123155772080156) (lf 108856349114394) (lf 5839167571))) (node (node (lf 119307280490633) (lf 1605796) (lf 131956025983066) (lf 119307280490633)) (node (lf 26941055131661) (lf 17114783975) (lf 9371909858729212428340) (lf 26941055131661)) (node (lf 140200551866551) (lf 3408225) (lf 8191327221019652587528) (lf 140200551866551)) (node (lf 122610110881943) (lf 98967589650476) (lf 7010555471708161441828) (lf 122610110881943))) (node (node (lf 10738704532) (lf 991345) (lf 756688308335345688) (lf 10738704532)) (node (lf 11879678120) (lf 14093884496544365527102) (lf 954865383637680186) (lf 11879678120)) (node (lf 1884359) (lf 3375485) (lf 108856349114380) (lf 1884359)) (node (lf 66526963769369) (lf 117659824472116) (lf 891809487940616234) (lf 66526963769369))))) (node (node (node (node (lf 872488965) (lf 123709622493337) (lf 131953475846196) (lf 108856617779242)) (node (lf 53328528777241) (lf 13355992209000575549514) (lf 8486313005409049673752) (lf 53328528777241)) (node (lf 12550856883) (lf 3195139) (lf 1008918474770874444) (lf 12550856883)) (node (lf 729157) (lf 3506557) (lf 1071953475719790604) (lf 729157))) (node (node (lf 9961593105864873607174) (lf 69825498701911) (lf 126456320278586) (lf 8191327250706466537534)) (node (lf 88858040197222780681601030) (lf 1974385) (lf 837761897721184296) (lf 88858040197222780681601030)) (node (lf 434217) (lf 3227943) (lf 104461456883738) (lf 434217)) (node (lf 1679556) (lf 128653061865496) (lf 7010555464011580047382) (lf 1679556))) (node (node (lf 118209782161559) (lf 123709958062240) (lf 123159530176596) (lf 118209782161559)) (node (lf 32438747504683) (lf 1728691) (lf 7822239241346715402292) (lf 32438747504683)) (node (lf 1482909) (lf 3457357) (lf 891787497708011528) (lf 1482909)) (node (lf 14698602707) (lf 139648446742556) (lf 114354578604058) (lf 14698602707))) (node (node (lf 10404224882845128286226) (lf 131407143526599) (lf 15033368672) (lf 10404224882845128286226)) (node (lf 1351104630041640972) (lf 991321) (lf 1035926878395613236) (lf 1351104630041640972)) (node (lf 516129) (lf 3391851) (lf 87963077918732) (lf 516129)) (node (lf 1777753) (lf 119858310889516) (lf 8781623046772594769956) (lf 1777753)))) (node (node (node (lf 319495) (lf 1794139) (lf 112162400469046) (lf 972891874627551274)) (node (lf 10805805208) (lf 1925346) (lf 819738703118647320) (lf 10805805208)) (node (lf 3691307031) (lf 3244301) (lf 963886876543598676) (lf 3691307031)) (node (lf 729097) (lf 3408255) (lf 720657306387431444) (lf 729097))) (node (node (lf 1220629) (lf 140202833862875) (lf 139650460008506) (lf 8191327255104513048646)) (node (lf 1384489) (lf 132507124760752) (lf 981877085797302312) (lf 1384489)) (node (lf 991273) (lf 3457325) (lf 855758700151930888) (lf 991273)) (node (lf 1712209) (lf 98966515908636) (lf 87963749056538) (lf 1712209))) (node (node (lf 88520954929301) (lf 7181492323) (lf 123159664394326) (lf 88520954929301)) (node (lf 58827831877675) (lf 958517) (lf 9371765743541136310324) (lf 58827831877675)) (node (lf 4228341815) (lf 3473749) (lf 7010555456314998652936) (lf 4228341815)) (node (lf 118761551708356) (lf 119858042454056) (lf 792721498568998944) (lf 118761551708356))) (node (node (lf 18143888236557) (lf 1108012517094375590) (lf 15436021862) (lf 18143888236557)) (node (lf 4228243499) (lf 1007675) (lf 918834387595395126) (lf 4228243499)) (node (lf 5033746499) (lf 3309935) (lf 87963749056524) (lf 5033746499)) (node (lf 66526963769431) (lf 131952938975276) (lf 1071947978161602598) (lf 66526963769431)))) (node (node (node (lf 11275534473) (lf 14899962066) (lf 123157516910646) (lf 855780691190202416)) (node (lf 2885984291) (lf 69826438324327) (lf 1143997876692516888) (lf 2885984291)) (node (lf 1107989974220161190) (lf 3326223) (lf 1008923972329013334) (lf 1107989974220161190)) (node (lf 1679437) (lf 983047) (lf 720657307058569236) (lf 1679437))) (node (node (lf 117108525703317) (lf 1144037465621479638) (lf 123158993305676) (lf 8781623070961850581072)) (node (lf 97318121824421) (lf 974899) (lf 1144006672785539112) (lf 97318121824421)) (node (lf 11585104751532957909034) (lf 3522875) (lf 74769609474056) (lf 11585104751532957909034)) (node (lf 15034097868) (lf 116558702215196) (lf 999887084514967578) (lf 15034097868))) (node (node (lf 119307817394327) (lf 15235326117) (lf 123159932829786) (lf 119307817394327)) (node (lf 10994736874783114616866) (lf 8523800663) (lf 954862085102796852) (lf 10994736874783114616866)) (node (lf 8523341879) (lf 3490139) (lf 7969849198544423469064) (lf 8523341879)) (node (lf 103367511432038939215151174) (lf 131952670539816) (lf 855774093314965540) (lf 103367511432038939215151174))) (node (node (lf 1279038238836817932) (lf 7584145449) (lf 139653681234026) (lf 1279038238836817932)) (node (lf 3288703017) (lf 14093884496544902529118) (lf 1008906380142968886) (lf 3288703017)) (node (lf 14228750533) (lf 3449251) (lf 972867685371379724) (lf 14228750533)) (node (lf 53332287332377) (lf 102266661453876) (lf 7969930279830390702118) (lf 53332287332377)))) (node (node (node (lf 42333143932933) (lf 14899962066) (lf 112162668904506) (lf 7969885257028256448574)) (node (lf 11611218085) (lf 140203907735783) (lf 8486313014205142695976) (lf 11611218085)) (node (lf 450613) (lf 3244315) (lf 9371999951612480929882) (lf 450613)) (node (lf 1495239061920104516) (lf 102264782405656) (lf 891794094777778196) (lf 1495239061920104516))) (node (node (lf 116560313385109) (lf 1585320401457315872) (lf 13691191372) (lf 116560313385109)) (node (lf 96768366002340) (lf 2023635) (lf 963864886311043116) (lf 96768366002340)) (node (lf 1532085) (lf 3522881) (lf 6494001586253917896712) (lf 1532085)) (node (lf 6107603027) (lf 126454307012636) (lf 855780690384781338) (lf 6107603027))) (node (node (lf 119307817394313) (lf 7449927751) (lf 14630715482) (lf 119307817394313)) (node (lf 24741897609229) (lf 17114783959) (lf 981883682867068980) (lf 24741897609229)) (node (lf 12819316918) (lf 3490145) (lf 8781623031379431981064) (lf 12819316918)) (node (lf 122609976533143) (lf 102266124582956) (lf 7969786163542802956324) (lf 122609976533143))) (node (node (lf 2080595991) (lf 8121098281) (lf 6715425574329711493144) (lf 2080595991)) (node (lf 16107577516) (lf 140204310388927) (lf 963872582892437562) (lf 16107577516)) (node (lf 581701) (lf 3391869) (lf 4966400012) (lf 581701)) (node (lf 8120901657) (lf 119858847760436) (lf 972874282441244714) (lf 8120901657))))) (node (node (node (node (lf 1409392645) (lf 123159866687700) (lf 12080578612) (lf 936857579513495594)) (node (lf 6509830173) (lf 13355992209000575549482) (lf 8633886957998994522136) (lf 6509830173)) (node (lf 3557072917) (lf 3178761) (lf 1035940072535146572) (lf 3557072917)) (node (lf 565257) (lf 3539325) (lf 114354578604044) (lf 565257))) (node (node (lf 1140957193) (lf 69825364451415) (lf 128655343566906) (lf 936857579513528390)) (node (lf 127005875314855) (lf 132507191877809) (lf 918826691014000680) (lf 127005875314855)) (node (lf 434201) (lf 3195179) (lf 96764875374634) (lf 434201)) (node (lf 5302214727) (lf 10201530392) (lf 8781442895090918227990) (lf 5302214727))) (node (node (lf 12215058583) (lf 123709957996704) (lf 126458065109076) (lf 12215058583)) (node (lf 58827026571307) (lf 135255098540210) (lf 8043600170231632674868) (lf 58827026571307)) (node (lf 1417373) (lf 3490125) (lf 74771757088776) (lf 1417373)) (node (lf 12544308436063486623812) (lf 94569274638376) (lf 972891874627551258) (lf 12544308436063486623812))) (node (node (lf 10404368998033204142098) (lf 131407143297191) (lf 139653010145376) (lf 10404368998033204142098)) (node (lf 1351106279510409228) (lf 1040507) (lf 1053941276905127988) (lf 1351106279510409228)) (node (lf 4228259873) (lf 3441003) (lf 2818785292) (lf 4228259873)) (node (lf 5973401685) (lf 123156845821996) (lf 855775192826593318) (lf 5973401685)))) (node (node (node (lf 581639) (lf 52232909840411) (lf 116560447045686) (lf 999917870841004074)) (node (lf 123156108116120) (lf 1957999) (lf 837753101628162072) (lf 123156108116120)) (node (lf 34638307581975) (lf 3162383) (lf 1008922872817385556) (lf 34638307581975)) (node (lf 58829979623499) (lf 3441023) (lf 81366679240724) (lf 58829979623499))) (node (node (lf 29139004497941) (lf 140202833862871) (lf 116561923440716) (lf 972891874627551306)) (node (lf 335911) (lf 132507124760752) (lf 1008898683561574440) (lf 335911)) (node (lf 991257) (lf 3522861) (lf 675614713715015688) (lf 991257)) (node (lf 6510223437) (lf 100066027552796) (lf 855771894291628058) (lf 6510223437))) (node (node (lf 84122774184073) (lf 1892579) (lf 128657222615126) (lf 84122774184073)) (node (lf 58827831894059) (lf 8523817079) (lf 837768494790950964) (lf 58827831894059)) (node (lf 4228341807) (lf 3490133) (lf 8781442887394336833544) (lf 4228341807)) (node (lf 118761551708308) (lf 123156577386536) (lf 891800691847544864) (lf 118761551708308))) (node (node (lf 15944730714125) (lf 1108016365720617126) (lf 139653412798566) (lf 15944730714125)) (node (lf 4228243495) (lf 25502367860) (lf 954863184614424630) (lf 4228243495)) (node (lf 1613893) (lf 3482023) (lf 87965896540172) (lf 1613893)) (node (lf 8120901719) (lf 11543707692) (lf 8781442903887011250214) (lf 8120901719)))) (node (node (node (lf 1245321) (lf 14899962066) (lf 128655075131446) (lf 8781505959779352690736)) (node (lf 2886000675) (lf 110620845065368920025317422) (lf 6715425583125804515368) (lf 2886000675)) (node (lf 1107989974220161174) (lf 3162391) (lf 1035945570093285462) (lf 1107989974220161174)) (node (lf 44535388921925) (lf 85772107743256) (lf 720657309206052884) (lf 44535388921925))) (node (node (lf 117110136316053) (lf 139653010940122) (lf 126457528238156) (lf 8781650096957661364312)) (node (lf 92919941079177) (lf 811091) (lf 810742498980167724) (lf 92919941079177)) (node (lf 11585104751532957909018) (lf 3244351) (lf 855758700152045576) (lf 11585104751532957909018)) (node (lf 16107962577) (lf 117658213859356) (lf 96760244813850) (lf 16107962577))) (node (node (lf 119307280507017) (lf 1851588) (lf 126458467762266) (lf 119307280507017)) (node (lf 1417261) (lf 8523800631) (lf 8043744285419708792884) (lf 1417261)) (node (lf 69823216705591) (lf 3318163) (lf 8781541966586139164680) (lf 69823216705591)) (node (lf 119311441748167) (lf 11275272232) (lf 891802890870800420) (lf 119311441748167))) (node (node (lf 1279039888305586188) (lf 991335) (lf 16107110512) (lf 1279039888305586188)) (node (lf 7583703085) (lf 14093884496544902529086) (lf 1144014369366933558) (lf 7583703085)) (node (lf 6912925767) (lf 3187075) (lf 96760244813836) (lf 6912925767)) (node (lf 8120901717) (lf 112162266251316) (lf 8191327237512327004198) (lf 8120901717)))) (node (node (node (lf 42334217805837) (lf 1826911) (lf 117660227125306) (lf 972881979022852158)) (node (lf 12148088997) (lf 131957436268774) (lf 810740299956912168) (lf 12148088997)) (node (lf 450601) (lf 3277083) (lf 1144034160576233562) (lf 450601)) (node (lf 1495239061920104460) (lf 112160387203096) (lf 8191327227616722354196) (lf 1495239061920104460))) (node (node (lf 116560313417877) (lf 1585320401457250336) (lf 139651667968076) (lf 116560313417877)) (node (lf 92919873962120) (lf 2023603) (lf 981879284820557868) (lf 92919873962120)) (node (lf 1532077) (lf 3547567) (lf 8781397851398063046664) (lf 1532077)) (node (lf 6107619411) (lf 128653330300956) (lf 1071953475719790618) (lf 6107619411))) (node (node (lf 972861642219094152) (lf 7449927719) (lf 139652607492186) (lf 972861642219094152)) (node (lf 26941055082509) (lf 17114783927) (lf 9371927873127721943092) (lf 26941055082509)) (node (lf 17047216314) (lf 3514795) (lf 81366679191564) (lf 17047216314)) (node (lf 9076798002144061571270) (lf 112161729380396) (lf 8781442902787499622436) (lf 9076798002144061571270))) (node (node (lf 4228112411) (lf 925737) (lf 6862999526919656341528) (lf 4228112411)) (node (lf 3959857203) (lf 140203773386943) (lf 981886981401952314) (lf 3959857203)) (node (lf 663623) (lf 3416479) (lf 118753161723916) (lf 663623)) (node (lf 123709622509781) (lf 123157382692916) (lf 1071953475719790634) (lf 123709622509781))))) (node (node (node (node (lf 73735) (lf 1008925627905638552) (lf 139650057355316) (lf 972886377069330474)) (node (lf 6509830169) (lf 15973834978) (lf 810731503863889944) (lf 6509830169)) (node (lf 99517749035156) (lf 3227913) (lf 1144026463994839116) (lf 99517749035156)) (node (lf 729169) (lf 3359103) (lf 999917870841004044) (lf 729169))) (node (node (lf 3288473613) (lf 105785658223678075989245982) (lf 131953878499386) (lf 972886377069363270)) (node (lf 15436415143) (lf 16175186128) (lf 954855488033030184) (lf 15436415143)) (node (lf 991285) (lf 3244331) (lf 122053643190314) (lf 991285)) (node (lf 6375989323) (lf 92369446043676) (lf 7969930271034297679894) (lf 6375989323))) (node (node (lf 14362787991) (lf 123709555343520) (lf 131955623329876) (lf 14362787991)) (node (lf 32438613270563) (lf 991349) (lf 8264961099116549947444) (lf 32438613270563)) (node (lf 102266662387868) (lf 3391829) (lf 999873890375516168) (lf 102266662387868)) (node (lf 12544308436063486623764) (lf 98967321215016) (lf 999917870841004058) (lf 12544308436063486623764))) (node (node (lf 1286173) (lf 1108016365720846534) (lf 128658296356966) (lf 1286173)) (node (lf 11879686309) (lf 1007723) (lf 1144013269855305780) (lf 11879686309)) (node (lf 401441) (lf 3539307) (lf 4966268940) (lf 401441)) (node (lf 66526426882133) (lf 126455380754476) (lf 891803990382428198) (lf 66526426882133)))) (node (node (node (lf 1122313) (lf 12765696389844703002698) (lf 117659958689846) (lf 1071975465952673834)) (node (lf 15033704604) (lf 62129856929895) (lf 1035911485232824344) (lf 15033704604)) (node (lf 105015642742935) (lf 3211535) (lf 1144030862041350228) (lf 105015642742935)) (node (lf 12175256455500821782594) (lf 3539327) (lf 81368826724372) (lf 12175256455500821782594))) (node (node (lf 46731190542357) (lf 140202699612375) (lf 117661435084876) (lf 999917870841004106)) (node (lf 401449) (lf 16174940336) (lf 1035920281325846568) (lf 401449)) (node (lf 1531963) (lf 3359035) (lf 7010438362724686807048) (lf 1531963)) (node (lf 7584096337) (lf 102265050841116) (lf 87965896540186) (lf 7584096337))) (node (node (lf 119307280507029) (lf 1925347) (lf 14362280022) (lf 119307280507029)) (node (lf 58827831861283) (lf 8121147479) (lf 918833288083767348) (lf 58827831861283)) (node (lf 4228341791) (lf 3424599) (lf 7305766411889671651336) (lf 4228341791)) (node (lf 117112082825364) (lf 126455112319016) (lf 87965896622112) (lf 117112082825364))) (node (node (lf 18143888187405) (lf 8121098343) (lf 131957099724906) (lf 18143888187405)) (node (lf 7449600047) (lf 2089087) (lf 963870383869182006) (lf 7449600047)) (node (lf 5704884293) (lf 3391859) (lf 972865486348091404) (lf 5704884293)) (node (lf 6510288981) (lf 139649520484396) (lf 891803990651093030) (lf 6510288981)))) (node (node (node (lf 1376393) (lf 1818843) (lf 12214796342) (lf 8781541988576371720240)) (node (lf 1351717) (lf 132507192090855) (lf 7822230227550390878248) (lf 1351717)) (node (lf 1107986125593821334) (lf 3227927) (lf 1008926171352268890) (lf 1107986125593821334)) (node (lf 44535388921869) (lf 94568200896536) (lf 7969714097152671875092) (lf 44535388921869))) (node (node (lf 98966516727957) (lf 139653010940118) (lf 128656551526476) (lf 98966516727957)) (node (lf 97318121824393) (lf 111830139851395718072385586) (lf 918828890037256236) (lf 97318121824393)) (node (lf 11585104749883086422042) (lf 3350935) (lf 891787497707880456) (lf 11585104749883086422042)) (node (lf 1728595) (lf 119857237147676) (lf 104457765732378) (lf 1728595))) (node (node (lf 88520954912905) (lf 1851556) (lf 128657491050586) (lf 88520954912905)) (node (lf 26941055131685) (lf 7986798679) (lf 963869284357554228) (lf 26941055131685)) (node (lf 96114251522628260181950494) (lf 3342687) (lf 936823494653067272) (lf 96114251522628260181950494)) (node (lf 122610110881991) (lf 139649252048936) (lf 972867685371428900) (lf 122610110881991))) (node (node (lf 10805813397) (lf 843817) (lf 17046683768) (lf 10805813397)) (node (lf 132503030833321) (lf 14093884496544902398014) (lf 918836586618650682) (lf 132503030833321)) (node (lf 1753287) (lf 3219847) (lf 104457765732364) (lf 1753287)) (node (lf 8120967257) (lf 116560312827956) (lf 855780690384781354) (lf 8120967257)))) (node (node (node (lf 9887652997286160605188) (lf 53332690034775) (lf 119859250413626) (lf 1071961172301398078)) (node (lf 98967590600869) (lf 139654084813034) (lf 9371756729744811786280) (lf 98967590600869)) (node (lf 450585) (lf 3490077) (lf 1053968764695822438) (lf 450585)) (node (lf 1495237412451287052) (lf 119856968712216) (lf 855766396733571094) (lf 1495237412451287052))) (node (node (lf 84022336846697872777953286) (lf 1585320401054597152) (lf 117661971955796) (lf 84022336846697872777953286)) (node (lf 96768366002312) (lf 1859795) (lf 1008900882584829996) (lf 96768366002312)) (node (lf 1532061) (lf 3293515) (lf 792708304429465608) (lf 1532061)) (node (lf 14430150867) (lf 131951865233436) (lf 972881979022753818) (lf 14430150867))) (node (node (lf 972865490711134344) (lf 6912794663) (lf 126458870415456) (lf 972865490711134344)) (node (lf 1351106279510458404) (lf 16577781943) (lf 8486511179185817124916) (lf 1351106279510458404)) (node (lf 17047216310) (lf 3424615) (lf 81368826675212) (lf 17047216310)) (node (lf 9076798002144061571222) (lf 116559775957036) (lf 7969849213937586257956) (lf 9076798002144061571222))) (node (node (lf 6375596055) (lf 991273) (lf 7527082313574408159256) (lf 6375596055)) (node (lf 3959873587) (lf 140204243271902) (lf 1008908579166224442) (lf 3959873587)) (node (lf 581641) (lf 3441021) (lf 855780690384781324) (lf 581641)) (node (lf 119311441764505) (lf 126455917625396) (lf 891817184522125354) (lf 119311441764505))))))
set_option maxRecDepth 524288 in
private def p10989 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x122a250c123094111960c68464893f09340bc4389824e0e2224bc17704d5124e17282e90a35106617484188913005c02f447d85420a9a144c2250442144a0e7c033039d040e0818288860f09d426f40a3849a0952020c2930082028c183447b820604e2232c0410146110222ec1b90a21114e096848888830a4c16882f2883306ec1b54413824612aa206c12b093d0e1e12682df070d0dae164836a83bf0b8402181de87e30a34153404184960a4c020439183560aba1bcc12706f10e3e0d5819c8713046c2794387814a09aa1aec127070d07761ae81dd00860822143c1230949072614381c8870f048c2564385893a0474264438385a601f21c0c12b092d0dfe092849286f70b540a982f486f304842614375824213121b9c16d04a90da609084c685ef18e417b43618246049c258434d83e2072208cc11902d10cfe16382c909a50b5e04283188353121c090847a83230484265414f835206420a6c14f029904a6096812884870a34121428585d60a12167c12d024e11f2034c06906d216c200fc2d7059e0b4c29040118006009400f8010866b00a403d8000865706ec0e2431986c208fa034c06f00d215a20e7c255057e073a182c335063109b6126825684d309b415c826885ff0b3417942ed8372192a162c039028600ea15ac34703890a5614682810486109411484228323064414a832b067d04a6094812509390a6614d82d905fd0a260df82e10589077617081dc84e711ac13983d4850b0b94173842b05321092121c29305121092085c5e50216167a11dc16d034508be16480ff02aa0112115c22b08a6088c22e422b843e089423241fd86c208ea0ecc21d06a9070614583d10802027412b40e9813603a20d3c1fd0399053e06d80d70afd05362b880d90bb104d60d881a080db032c02940558456085a029c05300aa01ac036859280ab014c2ae80690ad5011e0e08218806301540188373056a011c0ad8417078203fc0a68333026a018404a845a829b0e3c0a7845b00c205320a7c1c30096086c23b821d0509053629182eb05d9015601882b50296105a029c5650b5601bc2c6404b838608bc10d404585d60c52018c373056a0114023804b0402014c121815b006204841d6841300c202142d6403184860114025805300aa013c02381ff040207641b982b500920dd409083ad072210340308085029a053c2c585630b5e16cc298812b0062069c01283048487011c04a837a8097011c04a837b008e012c0e68373056a056c09083ad081a0184121822d083205440fa85be8487023c1d6837900c216442d8806f0ad1012e0258044842306d40d0404b809600d41bb404b808e02541bd804b00560b1c1b982b505d604841d6840d00c206ec191831f069a01c41088085043a090c209437b824210421b9c37b06e50df622081f108a50dee0a1837686f310340f8841286ef048409383f086eb052c209437382860dc620b836f823610121b6c04f00a601e21b5c28703890da6036856e856b10a40908408856302cc05341d385620ad40e9436385ca0a4c18d838b060d0c560658314860f0b4417a401f860e007a1b0c353064508560e1821486bf0a4417a435d85c207821adc2e102290d5e15f817304a907360df81cc8603040408342db838e0a1e1a28322849f093c143422984a20a1a109c1c30452084a116c2db045a0c0214cc29905110cee09f815c84830904047409384a20a2a002c00501b6024a18ac31502650c9e07e81328643076c0bb4315865e0c4a186c1d702ed00260e88008857b093c145411986760bb2069c011062a0c3204cc2db045a0bfa049c093020a034c04c8321064d044608882bd023101f617283868017002c03e435585ca0da2142c2e50c910046003801085070b9c142404185ce0a0a004c0090081072616481c8838f0b240e342f385ca0bca099c2eb026508461748210826f0bac09b413585d604d20e2c2c903890bd617282f485f30b9417c434f86e60d7a19ec373069d0c6e1be831a86430dc4190433b867a0cea199c33d06650cb619e832c86a70d741ad434d86ba0d4a1a2c35d06990d0e1ae8344863f0d7418f434186da0d0a19bc38906c10cd619b835686570d541b542ed870a0bb2191c38305d90c6e1bd82ec86270de4176431187020bb2187c37f05d90c36014800906e90bde17282f68097012c022415786da0caa076c0ed00d601a42af40ed8ada01b42ca40958386086203ec0ed00fa04c404a815706460dc419a4303866e0d02011c311004500fe005803e8027013400942b78626008a031c37d06de0ada01fc02900f604c40868063007e0c3418d40018002008c1b1830286170c3c0114307860e0c2a01fc029007d0cc61c5837d06610bde169822305ed00660288018860f0dc4183432f87120cba184c37706110e1e19282f686d30b1c322832585da18ec1c3431786ee0c92186c371062d0c160088023061a0c1218ec36906390dd603d803e86c70ddc1874315862a0dd418240a387160df41b14095812a028a186c3750619191616686448c970b5c0ba81d28c930b5417b434784720d1c1be83588c8f06fc0ff80330399191617282f686930dcc1a44643859207940dc81c48c83088411e463f848206d231ec0b9002d0d4604e8258841f0ba40c6820f05da0d4431dc38906f118e61c483868c6f0bac07f814b0265) (ReplayFast.packedGroup 6 0x19c03c8051000900fe11a8031015200fc115840f07c21074226843f045e1142019c01f027e018c15e819304ae057411b82350066078c0f28043023500ce11a815d050a0a8c019811f008605dc08982a1055202cc020822b01de1142020c0410c1a03ac31140438086077c161835a825307241fb411f82ba08141b6822305c2114c16180a502f20782019c033023e11c42148417089208bc1f6411f867e09541ba8221068d03be0948127043d0106306862b0c6a17d4317825f02d6053a019c1910995007e0a2801f008e018c019801f03a6047c1bf80ef008209340894041827e0af402081bd03d2136c27184e508ca133a0dec2cb024a123424784d30921010609682cf024e054424284830902010423f40ef803e191c03e4033803e011c031801f057a03bc136824d006601f603e814d874a0494202407d825a049c1cc4033827e00cc323811300fa078c01884e70172017203ec233029a132c16a807c829b064412a814d037a058c1aa411385be029424b407d82521374089807c837b0954249814d058e07f2089c2cb067a149a077c2bd03d9007e18a82bd0112018c09f8113057a007c044c2a10551007e03180ef023e04fc15e81a906ae02e404482010432078c122833f06ee124c00f844f08b608940de4089811200c402f40ef81de139a12ac38906d103be03180ef027e044e0b98112843f087c18340ef857a04fc1ab811b043203ba0d4c17304b1047e0d4811e81df091407782d105d903be1bc8121024e131c2628385098100460d8845d00220bc407740118b0e00442ac40058656091c22e800501df156c2c4801181b60042002c0ef05e20a042c380050b39091e2a9817f0c35088e1048223040907ee0fb81fb0741044e12c82550166044a0f6c2a103d909160c882f2847305742294223808605741ad41ed83660a9a0eec2df04d5018e0a280628363177c1c085e2829b049c10f411385820ae408941298512125428b40638362050c031849b0252074c031840d093604a4323835d027e0b9424e814d0596048c0a8831305ee12a20e9c033011201e2031c0630363050c04f826c80c7050c20681ed067e0b9403181e308f2074c09484a70112091c0d882970112010c2444063867e10340ee813f044606c424d8129094e022412382450402087400f83f100c5088e0ee840d05ca0cfc15e84ab0112126c253836104720a1c109820104ee091c0c681ab04450a5e11c828786460d1414381230696135a143c34b095108e614384ce84470b9419f8323068605bc0cd41dd867e10341ae849b03ba0af409f8361052e09dc26183530446132411c4297894e08ee11d841884ef104c26d41dd86ba126c20682e5067e0af409f836106460c6c1a9838b03ba09dc111c21d0446085427d8151094909de2208239035a14120eec29706b9037e06580de80830634020414d8a0209dc25140dd829a17dc2bb80dd0ba5036615f82b903ba00c40f040d781ae17ec2c080db0bb5035e06c80d701ba15f206cc57301b2175a195c32b0c5d0e0617885e0846f025411b8216865718c4178861c862b05cc05142f3862a143c20c851c807f188c2d485f50b8e00fc30642ad83660ab2168c2e5067e0cac1c082d109b613f4179851887030e0411084d902aa13521c0c4fd02aa13c218ac4870a0d0b46195822109b201f415982d1062a147a195c4b7097a12e425f832a867b133425a42f381fa0c52176c5030a1a12c428b41d383ea0e02031c2e505e60e2c1c6833d09760bb40918063095212bc0ba81d285db135c17684e280c7048c07e84a90372018a0dec1bd00f90cfe165833e803f007c24541bd89be05440de84a106d512ee27d82ed0a0112ae24d8128894b13ec25d84e109ad117630782f10c19043606580e28017043400541bd837a117214bc4a706c20a5c09184cf038a136a14bc4ab038a1292127c297049d139e0d982ae829f0a040a74337866e0a0a270c0fd00890e06093838089bf054427c44d382a20d8a266c4cd0196139225fc4bf044212f2179c2f305f20b440a88500896706b411f4495844614421aec35d092910362068127024612ca24dc12b024e09d424d447988f2049c23c84a703de0d72250c4f902de13da243c16f0a1d114e021811086ff0dfc0938452823711e4093811b094213b20f4c4db044a135a094c487025207a2253c4a70246134a26ec15302a213a226cc4f909fa13dc19584fe89ab13c427584ed065613ca056c0b1015e02b429d440d881a139a089c15d0225134604880788933010c0f0449589c204ac24c438584420caa0f6c49503da0e1224ac127092906a609681a889170b4428a44878252121a1b0c36109c90dfe1bf84e685ab0b4c16a84ee837b06ec0de850a823f122c08f4191824e0642265c4e7023613d21bac12706e913260d581a089870b9c1914347859a07f40b1807c865705bc0d681ef068e0caa1a5c16f0c8507160dd818d03de05bc0d681c503360d041a544b182de1062249c2e709251256090812b092912860f784f2893b138c13b849c88f311e427081ef09a511e60fb81f509a107b608d84a083d3048c23c41a9891606a20f2c1e503de07dc0f441e583da07d40f241ed8a1207b428641e583ca144a0f4c1e90a15047e243811f0991087e25884dd043e1362258c22304421352256c3430335122e093811b024a)) (q (ReplayFast.packedGroup 6 0x2400783ed004604d421d824f08e2063400b4023826a10ec12784710852032c011845b031a0034214847702ba05443004023808e01541098217089211dc227821d059205441c1401b842605da00bc13b027e10141e082cb003a130c1a1819d0302067a007c0030002003c00480030552039c136400d853602640bb400988ea000c049847105ce00340a4800908ee0a7c0ae833b052204ec09e83c1080a0fb407d82cb01ea160c2de806b0231003e13180430045002602a845b00120364214800d02920004001809308e211d4007817704fa02641ea82630085003e23a83ed01f603d406585250b6a01841e0804501fa050c202400d8002000c004809308f610a4006822d02ed003623882e708ea11dc14f829102a214a430f85c1064a0a441af82f905a60834227821308b500260018093000205dc20b8475000209f41ea849f00860fb407d80f5001208b408f815a801311c420b847508ee0a7c0af829102a61852001c17900030004006800308c604ec214814107da0af4238814301960f04047808502fe1732001c00d027600040048003085205041f6846b001e0af404e84710182050c06580f100c60f0400b8135003a10ea009c5cf026216ba003c563026215aa001c00d02760024000800f0852004c20b800302820fb40ad814b045211c4065817f0bfd000e000800f00120034009813b028200c420b8429000e0fb40ad814b003611d407d80f50b7617dc308857f0c26168c06380c3034a05ac01280030669006e146824f053611c423b80cb007e0cc41bd4013827610a4052814104d2077405f80bd07da0a34124825101e2025c23880df01960cdc194400d80120034009801981ee03a2009c37100120e1c00083ed001a0dc423582bd0026006423880650852032c01482a502fe0624302401988d60fb41b882bd08e2004c07882b10032032c032842880330004004840506e204240558017004a000c0c5817f0baa181c2dc814d024a0414069859b009e168200bc24b01c215e4194825b066d004e000846b057a11c4125800d06e21014044842901960aa4146828306ce0ccc193816102fe17e2006c371000200240038475001a0fb407d80f5070e11ac15e8471053a0a3c30c86170bfa16f42c1811b034a05ac06580c501920094001833508521694087847a801b002404d826d00c5002600080b107a9000615e8001001a009c00480a700360224238846b0852028400b81410202050c1f683c10196004c0148111022e0bec15040138026006402940a1801a009c00483d5014e02b200dc00d0012006a03dc42b019611ca028c41f0196115a014c02904ba096c2f34009804e03a400682bd08e211ac1f6824b0012014421480cb00f60aa4146828306ce0cb419980a1080a0c9c05d8161012e037a050c09d01750146006846b057a11c4013800101b20a8423b82930112046c07a84748013009c07483ed001a11ac15e847100120a7423a828f01ea17f42c1854d01b602d42ee40098142009c07483ed057a11c4006846b04960004044842901960aa414682a105060b741b28367069e0ccc00480b504ae0afc00a805102920bf409984990566113c0ba826080a302a405a825702c60584160801500a2172a054c541016a0372044c0d90111002629985430a7e096c0b0854900120a82028c051022901ee006846b057a11c414e8475051e00a6304825f0bd5009e03d80010052003403180f707da11ac15e8471016602e401380cb08520364150847700760a4c068825f0aa901ee0008029001a018c07b83ed057a11c4235825704b20afc10c845b015210ec0c6807b019610a409d8065827e0192054c16d026a05c4231844903de106203dc545016e03aa032c4050596051c23d80d902920d8c23b406388d609c423a402987aa03e40a080ee801b000412681dd001a029407c8001049a00a40ee400d801a02941368023057a027c09d847107aa10a41f680cb015e14fa014c0a50047050400bc0ef07a90036052801680030004006802301f209b404e8370804f150c12f8538801b0034011c14106e1006e1398474801b02a415e83710276105c23883ed085200c40ad80cb0296042a000c0010246056a000c2bd023a0e4c20b8471024600c42148063029614d42a0852b0aa2152c29780cd0196033c01381a502d601ec014800d004600040c6831d00360192091c417023f04ec1b740638a86018c29b411d882e047c08e83d4823f047c05480b504d9047e20b80bb013a0dba08dc5ed04be185a07fc1f3089103be091840481d7180c12f85e881b3056423d400985de04242a285410a92069408782fd0a5a151c014807b03a2083411383050011034629c82810a7901fe1f5846f0196109a031c1310a9d01360a88354809303f406581368087026c12b404182e2072a01fc15501fe04ca01dc03b0bde096c2f8403b84be097431440338ac21644035859680430a6c133401f813a09b2006c16b034a003403d82b706160c0c18b8309031e03440308020801301fc00440058286051400f8135003e0014008c17103450016002803b09a1001600f800502e2073a002c0050346007a002c033057e08640198253049a0ae4160813f00c60af402480ab00ce127c0ae82a1046a036410281e5007e04540028477024e101a002c2350092019c002804d0022091a002c1b10092) (ReplayFast.packedGroup 6 0x10c41db801d0622055c15e805101c10056004813b0002005401c8027076e0ebc02a8031078500e61f183db00aa0fbc018c21702a20762013c025002a003c004813b050a0004163831b06220e2c1a082bd004e01540ae8217043a00e400e803100f60d5417f8151051a0a541c782aa806315dc2ba8165006100e620d804d087900c62b58241055d009e00082c7004a002409d828506460c7c188815706260cbc007841f0862007401380750056014431b80e30822025c1804027801204ec15e805102ce15d200ac0090002000c0188097004e0edc00a83a90242035c1d6802f06020e9c02c80c0804f0094007800902760a1400082c706360d640478039008a10cc0138421003a032c2ba81670ad501160048025027600040428285008900e600083df07ba0f940f88085096500c6004802502760a1400082c706360d6401883df07520f940f88085072208fa018c009001e009409d828500020b1c1888157006200e4042804587220b1c18d8359047a0c6410e8033042a0df201cc009027600941428001058e0c440ab808f057a0ebc1de80cb01be03cc1d38167013a1722018c433004e10841dc801d0219009600780090043050407d82bd0276000c0008143006e10e41df807f07d600742ba82e30256059c2be83d30ad6027402d80c0803f04ec211801f0791005e16381b903ce0b6a007c00f0062084410c82bf051600e2007c0170012000413f82750796007c22a4009801200ac010803d004a086409f82bf001d00e610c82bf05760254000805502ee0a7c133827504f211a2007c00105c60a2c01c8001058e003c1b981288087000409383d88047011c000826d004500860238024801300240128219008e00841ab403f806e049c201403985d60b9c21240338066079c0f8844a806710fc0f584428043005c10b863f0341005e10b821d0432070c0db8047000204d411b817703ca008413a801680430afc15d8020802f111400b845e806300e400040098012009600783fa804709d422a400980f200041638047057a003c1d583f70802014c01182810012101c025802503ce0fe2004c2e7058e0c94004402585ce011c1fb805500960ff41fc81b905ae0dac0d5819503420fd200ac0470766079c0f883b504260ee2004c2cd05ea05240a883f302720b0c10c4003800200240078015057a00cc001803107f6100c200802504f609bc03c83c707fe0eac12680530086032c1ec4031806600540008031004a00e613c845880630504001812f057a0054007800900620002001c00300f900ce03e800300fa0024019812f057a00540078001028200c6018827b04de00e4126814100f209b40e0809d074e01b41e2403980f20eec233806d07cd00ce00a800f006600dc2018143077d00de13c8000806700ac1748001058e019c0308037007205040088323063e01cc019839d003a0e5a019c2e900020b1c0408323063e01c2018c079077e01fc0294015802a050c03e4015801e000400a812d0731005600a8031000600cc0a08219072e0afc065828b074500ce09680008007000409d8002806300040048015004a014c0968394805f09fc0004015805e003c00482bd002a00dc0184015857a00bc0048141006600fc1d883bd031a05041d482bd077a04ec1d780cb00020b1c00a8545098606240c284ac807f04ec004803f07ba0fa41cb83db031a018404085ae807f04ec004803f00820074022839b084a0634040856c808b002403080cb0ac602041d140418836032c21b403f827600fc20d839d00c202042d5403f803a15ec2b2818d00c21092019c13b073e0edc21883e3003a0144040856a80630fec1d583f508020634011402f801e0024000813500620e641d5803707fa07e40178011041100c6000813503f6002413f8275026a004401c8209005e0e9c00f83ba805f01a4019402d800209fc13a83cd003e117a014c2bd07a1009e15e8460804703b401185af00de159a011c0ed0b1d0026004807c801f049c000400b857a04d415482a1049a028c1368173013e069c08940098286022a001c12d0735000600080090006002c22d800f0045009602382c480470e942318047089207cc0488087058a01e42cb802f0781003e023820703aa075c10d400b80160f040a180030299002e00582bd08e1002e00183a50012118c0418067011a000400585ab001e04ec21480cb02820fb2007c067074a101401b802d0b15002e1d284630106019c046800b0416083403084290276101401b802d0b3208c40eb81cd01fe165a005c0670b5e01840768429027600da001c00b0876000c023845b0012118c00081b302ee06b40ff8647039a0f0415e8471031a170c3168585031601ac2ab80570ba1002e001800102ee06fc0ff8040800700240008449001e0af4001800b001200040bc82990421002e238843b08c6071422d804b02ed000e001800f057a11c417784490012118c000802304ca0a6c17e847502ee06d40f7827d035e076c0eb85a70c161714310800b0be5008e00d847508c605dc0da81ef035e075c3058633050218b200dc26d061a0aa4190863d00be017403b808e801f0004007828b04a205e2007c009046e11c4224845b0376118c23b8221001d005e0d081a3035605b415a400f8592083c21d81a1034606ac0b681ef0569002600080090036116a004c0010006))) (q (q (ReplayFast.packedGroup 4 0x2e001800b001e09340528113020608e2007c0010012001400c800705d20b1c189832f057a00540a4847b04ea003c2334015858e049c200840706c60ffa005c009000a006415e8173007a028c150801500160ab200ac00902e6028c0bc81a9012e001c1748001000a0064163831102ae03c4059804301ca0b8c15e82a1000e000400980150332007401d83ba802b049c1fa40138832049c1fb4009806e00242238007000209d40fa8469083209341b9400f87ce0eec1ff842300c20122004c001007e00440104007800e011c01783cb00120274011400780120504004813b004a0a140078001058e050c00a80f1002e0f7c1ee83db075200e418d808f07ca0ce40f8808505ae05a400381970025005e004800f004a050c00a80f901e2009c09d828500020b1c1898311065e055c15e8031002e007400f401782760ecc1d783bd0242037c1d68097060200ac04a8017076900c609d842d086e106c02080df0c6e025c20583010056025400b842e803f04ec0008285058e0c6c1c582bd0622055c05580e10062015403d8217043a0d5417f81510486007a018c2c70622055c072809701c20c8c18f830f069204ec01883010056025410c8075006606dc04281c7088500c6090841501961022013c0010012003c09d8025050a050c00a80f1058e) (ReplayFast.packedGroup 3 0x6341888341002a066c0c3817d0832004a00ac007000209d415e8467031a000c0c1817b02de004e313820308890046007800104ea001400482bd000e000c16381b3001605e4233845f086a130c0c681ad0686066c0bd8624801f000413a80050012001c0018011026a002c22f844503ee08ea005c24d05360a6416c801b04cd00160048001000a0af400382e900060b1c005809d06a209b412b816d001e0b0423e8107035600ac01a81a906360c8c09a8359068a00b4320834d010a0eca005c0090002001c0058011026a0054051816d002607d40fb8442802b000413a812707fd003e000827508d9002e00583770001)) (q (ReplayFast.packedGroup 2 0x4ec09583c8800700140068001000600240088007025604bc01483cf0196002c1eb815d02a218042db820d06a900360008005005e003c1e2400b801a002a008c2750001003e0a08127078d001600280090022003c006c24d05360b640068266801f0044007800104ea0af400382e900060b1c0bc8467086a) (ReplayFast.packedGroup 0 0x1000a0044001812b079d000e006800501aa000c000826d013e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10989 : (runProg 5 (evenMask 217) (s10989,get4 s10989 0) p10989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h54 h64 h66 h69 h79 h94 h96 h100 h114 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s10989 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2275,(R u69 Z4300 69),(R (R Z7654 u85 85) u101 101)⟩,⟨(R u32 Z770 32),Z2735,Z4791,(R u32 Z770 32)⟩,⟨(R u121 Z1265 121),(R (R Z3260 u125 125) u128 128),(R Z5579 u124 124),(R u121 Z1265 121)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z3877,(R Z6988 u70 70),(R u52 (R u36 Z1830 36) 52)⟩⟩,⟨⟨(R Z271 u5 5),Z2404,(R u69 Z4396 69),Z7787⟩,⟨Z917,(R (R Z2877 u87 87) u103 103),(R Z5100 u124 124),Z917⟩,⟨(R u32 (R u28 Z1401 28) 32),Z3491,(R Z5868 u124 124),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R (R (R (R Z1974 u70 70) u101 101) u110 110) u118 118),(R u69 Z4024 69),(R Z7231 u85 85),(R (R (R (R Z1974 u70 70) u101 101) u110 110) u118 118)⟩⟩,⟨⟨Z519,Z2489,(R u69 Z4560 69),Z519⟩,⟨(R (R Z1022 u92 92) u116 116),(R u121 Z2962 121),Z5316,(R (R Z1022 u92 92) u116 116)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z3670,(R Z6820 u85 85),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u121 Z2115 121),(R (R u69 Z4116 69) u124 124),(R Z7369 u77 77),(R u121 Z2115 121)⟩⟩,⟨⟨Z609,Z2639,(R u69 Z4660 69),Z609⟩,⟨(R (R Z1100 u30 30) u54 54),(R u121 Z3060 121),(R Z5401 u124 124),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z3801,(R Z6897 u70 70),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2241,(R u69 Z4220 69),Z7561,Z2241⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2294 u100 100) u124 124),(R u69 Z4316 69),(R Z7672 u85 85)⟩,⟨Z797,(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125),Z4798,Z797⟩,⟨Z1341,Z3373,Z5754,Z1341⟩,⟨(R u52 (R u36 Z1837 36) 52),Z3881,(R Z7033 u70 70),(R u52 (R u36 Z1837 36) 52)⟩⟩,⟨⟨(R u1 Z398 1),Z2428,(R (R u69 Z4416 69) u124 124),(R Z7822 u101 101)⟩,⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z5163 u124 124),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z3527,Z6597,(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u7 Z1993 7),(R u69 Z4056 69),Z7287,(R u7 Z1993 7)⟩⟩,⟨⟨Z546,Z2507,(R (R u69 Z4584 69) u124 124),Z546⟩,⟨Z1030,(R u62 (R u57 Z2971 57) 62),(R Z5325 u124 124),Z1030⟩,⟨Z1553,Z3710,(R Z6828 u85 85),Z1553⟩,⟨(R Z2162 u46 46),(R u69 Z4136 69),(R Z7399 u85 85),(R Z2162 u46 46)⟩⟩,⟨⟨Z653,(R Z2662 u116 116),(R u69 Z4700 69),Z653⟩,⟨(R (R (R Z1125 u70 70) u85 85) u118 118),(R u62 (R u57 Z3130 57) 62),(R Z5429 u124 124),(R (R (R Z1125 u70 70) u85 85) u118 118)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z3823,(R (R Z6928 u70 70) u77 77),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u36 Z2247 36),(R u69 Z4240 69),(R (R Z7572 u85 85) u101 101),(R u36 Z2247 36)⟩⟩⟩,⟨⟨⟨Z162,(R Z2318 u46 46),(R u69 Z4340 69),Z7698⟩,⟨(R (R (R Z809 u72 72) u79 79) u96 96),Z2827,(R Z4899 u124 124),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨(R Z1388 u92 92),Z3386,(R Z5794 u124 124),(R Z1388 u92 92)⟩,⟨(R Z1894 u5 5),(R u69 Z3914 69),(R Z7064 u77 77),(R Z1894 u5 5)⟩⟩,⟨⟨Z458,(R (R Z2449 u79 79) u103 103),(R u69 Z4524 69),(R Z7839 u101 101)⟩,⟨(R u52 (R u28 Z990 28) 52),(R u57 Z2939 57),(R Z5188 u124 124),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1461,Z3591,(R Z6764 u77 77),Z1461⟩,⟨Z2070,(R u69 Z4080 69),(R Z7303 u77 77),Z2070⟩⟩,⟨⟨Z577,(R u121 Z2544 121),(R u69 Z4620 69),Z577⟩,⟨(R Z1044 u5 5),(R u57 Z3029 57),Z5375,(R Z1044 u5 5)⟩,⟨(R u32 Z1557 32),Z3733,(R Z6850 u101 101),(R u32 Z1557 32)⟩,⟨Z2207,(R u69 Z4176 69),(R Z7474 u101 101),Z2207⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R u52 (R u36 Z2672 36) 52),(R (R u69 Z4716 69) u124 124),(R (R Z675 u30 30) u46 46)⟩,⟨Z1182,Z3231,(R Z5486 u124 124),Z1182⟩,⟨(R u114 Z1755 114),Z3854,(R Z6950 u70 70),(R u114 Z1755 114)⟩,⟨Z2254,(R u69 Z4256 69),(R Z7622 u101 101),Z2254⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),(R u69 Z4368 69),(R Z7722 u101 101)⟩,⟨Z885,Z2853,Z5081,Z885⟩,⟨(R Z1392 u92 92),Z3430,(R Z5833 u124 124),(R Z1392 u92 92)⟩,⟨Z1931,(R u69 Z3988 69),Z7079,Z1931⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R (R Z2475 u46 46) u64 64),(R u69 Z4544 69),(R (R Z488 u66 66) u73 73)⟩,⟨Z1008,(R u121 Z2955 121),(R Z5275 u124 124),Z1008⟩,⟨(R (R (R Z1499 u77 77) u85 85) u125 125),Z3615,(R Z6806 u85 85),(R (R (R Z1499 u77 77) u85 85) u125 125)⟩,⟨(R u57 Z2086 57),(R u69 Z4096 69),(R (R Z7336 u77 77) u85 85),(R u57 Z2086 57)⟩⟩,⟨⟨Z587,(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122),(R u69 Z4640 69),Z587⟩,⟨Z1079,(R u121 Z3055 121),Z5389,Z1079⟩,⟨Z1592,Z3759,Z6878,Z1592⟩,⟨Z2222,(R u69 Z4192 69),Z7513,Z2222⟩⟩,⟨⟨(R (R (R Z700 u70 70) u77 77) u110 110),(R u52 (R u36 Z2683 36) 52),(R Z4766 u124 124),(R (R (R Z700 u70 70) u77 77) u110 110)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),(R Z3235 u64 64),(R Z5549 u124 124),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3873,(R (R Z6975 u70 70) u85 85),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩,⟨Z2261,(R u69 Z4280 69),(R Z7636 u85 85),Z2261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2281,(R u69 Z4304 69),(R (R Z7667 u85 85) u101 101)⟩,⟨Z771,(R Z2740 u54 54),Z4794,Z771⟩,⟨(R u121 Z1274 121),Z3319,(R Z5736 u124 124),(R u121 Z1274 121)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z3878,(R Z6991 u70 70),(R u52 (R u36 Z1832 36) 52)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2407,(R u69 Z4404 69),Z7791⟩,⟨Z938,Z2878,(R Z5113 u124 124),Z938⟩,⟨(R u32 (R u28 Z1405 28) 32),Z3501,(R Z6257 u77 77),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R (R (R (R Z1975 u70 70) u101 101) u110 110) u118 118),(R u69 Z4036 69),Z7239,(R (R (R (R Z1975 u70 70) u101 101) u110 110) u118 118)⟩⟩,⟨⟨Z529,(R (R Z2503 u110 110) u128 128),(R u69 Z4564 69),Z529⟩,⟨Z1025,(R u121 Z2963 121),Z5317,Z1025⟩,⟨(R u126 (R u94 Z1545 94) 126),Z3675,(R Z6822 u85 85),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u121 Z2121 121),(R u69 Z4120 69),(R (R Z7383 u77 77) u101 101),(R u121 Z2121 121)⟩⟩,⟨⟨(R Z620 u5 5),Z2651,(R (R u69 Z4668 69) u124 124),(R Z620 u5 5)⟩,⟨(R (R Z1101 u30 30) u54 54),(R u52 (R u28 Z3091 28) 52),(R Z5410 u124 124),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z3803,(R (R Z6917 u70 70) u77 77),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2242,(R u69 Z4224 69),Z7563,Z2242⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2295,(R u69 Z4328 69),(R Z7678 u85 85)⟩,⟨(R (R (R Z805 u72 72) u79 79) u96 96),(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125),(R Z4811 u124 124),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,⟨(R u28 Z1349 28),Z3375,(R Z5759 u124 124),(R u28 Z1349 28)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z3882,(R Z7053 u77 77),(R u52 (R u36 Z1838 36) 52)⟩⟩,⟨⟨Z440,Z2430,(R u69 Z4420 69),Z7827⟩,⟨Z970,(R (R Z2927 u116 116) u118 118),(R Z5170 u124 124),Z970⟩,⟨(R u32 (R u28 Z1412 28) 32),Z3531,(R Z6722 u70 70),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2030,(R u69 Z4060 69),(R (R Z7295 u77 77) u85 85),Z2030⟩⟩,⟨⟨Z573,(R u57 Z2518 57),(R u69 Z4596 69),Z573⟩,⟨Z1032,(R u62 (R u57 Z2972 57) 62),Z5326,Z1032⟩,⟨(R u32 Z1554 32),Z3712,Z6830,(R u32 Z1554 32)⟩,⟨(R (R Z2183 u110 110) u122 122),(R u69 Z4160 69),(R Z7423 u85 85),(R (R Z2183 u110 110) u122 122)⟩⟩,⟨⟨Z654,(R Z2663 u116 116),(R (R u69 Z4704 69) u124 124),Z654⟩,⟨(R u7 Z1143 7),(R u62 (R u57 Z3131 57) 62),(R Z5462 u124 124),(R u7 Z1143 7)⟩,⟨(R u1 Z1672 1),Z3824,(R (R Z6934 u70 70) u85 85),(R u1 Z1672 1)⟩,⟨Z2248,(R u69 Z4244 69),(R Z7577 u85 85),Z2248⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z2342 u101 101) u110 110) u125 125),(R u69 Z4344 69),(R Z7699 u101 101)⟩,⟨(R u1 Z817 1),Z2836,(R Z4903 u124 124),(R u1 Z817 1)⟩,⟨(R Z1389 u92 92),Z3390,(R Z5800 u124 124),(R Z1389 u92 92)⟩,⟨Z1924,(R (R u69 Z3966 69) u124 124),(R Z7070 u85 85),Z1924⟩⟩,⟨⟨Z479,(R Z2450 u79 79),(R u69 Z4528 69),Z7845⟩,⟨Z997,(R u57 Z2941 57),(R Z5192 u124 124),Z997⟩,⟨(R Z1469 u30 30),Z3596,(R (R Z6767 u77 77) u85 85),(R Z1469 u30 30)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R u69 Z4084 69),(R Z7304 u77 77),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩⟩,⟨⟨Z579,(R u114 Z2596 114),(R u69 Z4624 69),Z579⟩,⟨(R Z1046 u5 5),(R u57 Z3030 57),(R Z5380 u124 124),(R Z1046 u5 5)⟩,⟨(R u32 Z1560 32),Z3739,Z6852,(R u32 Z1560 32)⟩,⟨Z2210,(R u69 Z4180 69),(R Z7503 u85 85),Z2210⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R u52 Z2673 52),(R u69 Z4720 69),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 Z1193 32),(R Z3232 u64 64),(R Z5492 u124 124),(R u32 Z1193 32)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z3861,(R Z6955 u70 70),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,⟨Z2255,(R u69 Z4260 69),Z7623,Z2255⟩⟩⟩,⟨⟨⟨Z265,(R (R (R Z2347 u77 77) u101 101) u125 125),(R u69 Z4380 69),Z7778⟩,⟨(R u114 Z903 114),Z2856,Z5083,(R u114 Z903 114)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z3445,Z5834,(R u32 (R u28 Z1395 28) 32)⟩,⟨(R (R Z1945 u46 46) u54 54),(R u69 Z3996 69),(R Z7111 u85 85),(R (R Z1945 u46 46) u54 54)⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R (R Z2477 u46 46) u64 64),(R (R u69 Z4548 69) u124 124),(R (R Z490 u66 66) u73 73)⟩,⟨(R (R Z1018 u92 92) u116 116),(R u121 Z2956 121),(R Z5283 u124 124),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z3619,Z6807,(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u57 Z2089 57),(R u69 Z4104 69),(R Z7344 u77 77),(R u57 Z2089 57)⟩⟩,⟨⟨Z590,(R u52 Z2619 52),(R (R u69 Z4644 69) u124 124),Z590⟩,⟨Z1082,(R u121 Z3056 121),(R Z5395 u124 124),Z1082⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z3762,Z6880,(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2233,(R u69 Z4200 69),Z7518,Z2233⟩⟩,⟨⟨(R u7 Z716 7),(R u52 Z2684 52),Z4784,(R u7 Z716 7)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z3255,(R Z5557 u124 124),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z3874,(R (R (R Z6976 u70 70) u85 85) u101 101),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u36 Z2262 36),(R u69 Z4284 69),(R Z7639 u85 85),(R u36 Z2262 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z2289 u100 100) u124 124),(R (R u69 Z4308 69) u124 124),(R Z7668 u85 85)⟩,⟨(R u32 Z774 32),(R Z2741 u54 54),Z4795,(R u32 Z774 32)⟩,⟨(R u28 Z1302 28),Z3351,(R Z5745 u124 124),(R u28 Z1302 28)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z3879,(R (R Z7022 u70 70) u101 101),(R u52 (R u36 Z1834 36) 52)⟩⟩,⟨⟨(R u7 Z335 7),Z2413,(R u69 Z4408 69),(R Z7818 u101 101)⟩,⟨Z952,Z2914,(R Z5146 u124 124),Z952⟩,⟨(R u32 (R u28 Z1406 28) 32),Z3519,(R Z6449 u85 85),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u7 Z1990 7),(R (R u69 Z4044 69) u124 124),Z7247,(R u7 Z1990 7)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R (R Z2504 u110 110) u128 128),(R u69 Z4572 69),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨Z1027,(R (R (R u121 Z2964 121) u122 122) u125 125),Z5319,Z1027⟩,⟨(R u126 (R u94 Z1546 94) 126),Z3677,(R (R Z6823 u85 85) u101 101),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R Z2157 u46 46),(R u69 Z4124 69),(R Z7388 u77 77),(R Z2157 u46 46)⟩⟩,⟨⟨(R Z621 u5 5),Z2658,(R u69 Z4672 69),(R Z621 u5 5)⟩,⟨(R (R Z1102 u30 30) u54 54),(R u62 (R u57 Z3125 57) 62),(R Z5413 u124 124),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u32 Z1614 32),Z3805,(R (R (R Z6920 u70 70) u77 77) u85 85),(R u32 Z1614 32)⟩,⟨(R u36 Z2244 36),(R u69 Z4228 69),(R Z7569 u85 85),(R u36 Z2244 36)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2310,(R u69 Z4332 69),(R Z7682 u85 85)⟩,⟨(R (R Z806 u72 72) u79 79),Z2825,(R Z4824 u124 124),(R (R Z806 u72 72) u79 79)⟩,⟨Z1358,Z3382,(R Z5772 u124 124),Z1358⟩,⟨Z1879,Z3883,(R (R Z7056 u77 77) u85 85),Z1879⟩⟩,⟨⟨Z452,Z2433,(R u69 Z4516 69),(R Z7833 u101 101)⟩,⟨(R u52 (R u28 Z979 28) 52),(R (R Z2928 u118 118) u128 128),(R Z5176 u124 124),(R u52 (R u28 Z979 28) 52)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z3534,(R Z6752 u85 85),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u36 Z2041 36),(R u69 Z4064 69),(R Z7298 u77 77),(R u36 Z2041 36)⟩⟩,⟨⟨Z574,(R u121 (R u114 Z2535 114) 121),(R u69 Z4608 69),Z574⟩,⟨Z1038,(R u57 Z3019 57),(R Z5338 u124 124),Z1038⟩,⟨(R u32 Z1555 32),Z3713,Z6838,(R u32 Z1555 32)⟩,⟨(R (R Z2185 u110 110) u122 122),(R u69 Z4164 69),(R Z7427 u85 85),(R (R Z2185 u110 110) u122 122)⟩⟩,⟨⟨Z657,(R Z2664 u116 116),(R u69 Z4708 69),Z657⟩,⟨(R u7 Z1146 7),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z5471 u124 124),(R u7 Z1146 7)⟩,⟨Z1712,Z3830,(R (R Z6940 u70 70) u101 101),Z1712⟩,⟨(R u36 Z2250 36),(R (R u69 Z4248 69) u124 124),Z7587,(R u36 Z2250 36)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R Z2344 u77 77) u110 110) u125 125),(R u69 Z4356 69),Z7704⟩,⟨(R u1 Z823 1),Z2848,Z5073,(R u1 Z823 1)⟩,⟨(R Z1390 u92 92),Z3422,(R Z5809 u124 124),(R Z1390 u92 92)⟩,⟨Z1925,(R u69 Z3976 69),(R Z7076 u101 101),Z1925⟩⟩,⟨⟨Z482,(R (R Z2451 u79 79) u103 103),(R u69 Z4536 69),Z7850⟩,⟨Z999,(R u57 Z2945 57),(R Z5206 u124 124),Z999⟩,⟨(R Z1470 u30 30),Z3609,(R Z6770 u77 77),(R Z1470 u30 30)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R u69 Z4088 69),(R (R Z7332 u77 77) u85 85),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩⟩,⟨⟨Z581,(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122),(R u69 Z4632 69),Z581⟩,⟨Z1076,(R u57 Z3031 57),Z5382,Z1076⟩,⟨Z1566,Z3756,Z6868,Z1566⟩,⟨Z2217,(R (R u69 Z4184 69) u124 124),(R Z7505 u85 85),Z2217⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R u52 (R u36 Z2674 36) 52),(R (R u69 Z4724 69) u124 124),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 Z1197 32),(R Z3233 u64 64),(R Z5508 u124 124),(R u32 Z1197 32)⟩,⟨(R u36 Z1773 36),Z3866,(R (R Z6971 u70 70) u85 85),(R u36 Z1773 36)⟩,⟨(R u36 Z2256 36),(R u69 Z4272 69),Z7627,(R u36 Z2256 36)⟩⟩⟩,⟨⟨⟨Z267,Z2401,(R u69 Z4388 69),(R Z7783 u101 101)⟩,⟨(R u114 Z905 114),(R (R Z2874 u87 87) u103 103),(R Z5086 u124 124),(R u114 Z905 114)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z3446,(R Z5837 u124 124),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R (R Z1948 u46 46) u54 54),(R u69 Z4008 69),Z7167,(R (R Z1948 u46 46) u54 54)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R (R Z2478 u46 46) u64 64),(R u69 Z4552 69),(R (R Z491 u66 66) u73 73)⟩,⟨(R (R Z1020 u92 92) u116 116),(R u121 Z2957 121),(R Z5290 u124 124),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z3620,Z6817,(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u57 Z2095 57),(R u69 Z4108 69),(R Z7352 u77 77),(R u57 Z2095 57)⟩⟩,⟨⟨(R Z596 u92 92),(R u52 Z2620 52),(R u69 Z4648 69),(R Z596 u92 92)⟩,⟨Z1088,(R u121 Z3057 121),Z5396,Z1088⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z3763,(R (R Z6889 u70 70) u85 85),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2236,(R u69 Z4212 69),Z7521,Z2236⟩⟩,⟨⟨(R u7 Z719 7),(R u52 (R u36 Z2685 36) 52),Z4785,(R u7 Z719 7)⟩,⟨(R u57 Z1242 57),Z3257,(R Z5564 u124 124),(R u57 Z1242 57)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z3875,(R (R Z6978 u70 70) u85 85),(R u52 (R u36 Z1824 36) 52)⟩,⟨Z2269,(R u69 Z4288 69),(R Z7642 u85 85),Z2269⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2291 u124 124),(R u69 Z4312 69),(R Z7669 u85 85)⟩,⟨(R u32 Z777 32),(R (R (R Z2766 u101 101) u118 118) u125 125),(R Z4797 u124 124),(R u32 Z777 32)⟩,⟨(R (R Z1338 u92 92) u122 122),Z3353,(R Z5752 u124 124),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z3880,(R Z7031 u70 70),(R u52 (R u36 Z1835 36) 52)⟩⟩,⟨⟨(R u7 Z337 7),Z2427,(R u69 Z4412 69),(R Z7819 u101 101)⟩,⟨(R (R (R Z966 u67 67) u81 81) u87 87),(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z5155 u124 124),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z3521,(R Z6481 u85 85),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u7 Z1992 7),(R u69 Z4052 69),Z7283,(R u7 Z1992 7)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R (R Z2506 u110 110) u128 128),(R u69 Z4580 69),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨Z1028,(R u62 (R u57 Z2966 57) 62),Z5320,Z1028⟩,⟨(R (R u94 Z1547 94) u96 96),Z3708,(R Z6826 u85 85),(R (R u94 Z1547 94) u96 96)⟩,⟨(R Z2159 u46 46),(R u69 Z4128 69),(R Z7392 u77 77),(R Z2159 u46 46)⟩⟩,⟨⟨Z652,(R Z2660 u116 116),(R u69 Z4696 69),Z652⟩,⟨(R u94 Z1113 94),(R u62 (R u57 Z3129 57) 62),(R Z5417 u124 124),(R u94 Z1113 94)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z3809,(R (R (R Z6926 u70 70) u77 77) u101 101),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2245,(R u69 Z4236 69),(R Z7571 u85 85),Z2245⟩⟩⟩,⟨⟨⟨Z141,(R Z2316 u46 46),(R u69 Z4336 69),(R Z7684 u85 85)⟩,⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z2826,(R Z4896 u124 124),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z1384,Z3384,(R Z5788 u124 124),Z1384⟩,⟨(R Z1893 u5 5),Z3886,(R (R Z7062 u77 77) u101 101),(R Z1893 u5 5)⟩⟩,⟨⟨Z453,Z2439,(R u69 Z4520 69),(R Z7837 u101 101)⟩,⟨(R u52 (R u28 Z988 28) 52),(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z5185 u124 124),(R u52 (R u28 Z988 28) 52)⟩,⟨Z1447,Z3589,Z6755,Z1447⟩,⟨(R u36 Z2047 36),(R u69 Z4068 69),(R (R Z7301 u77 77) u101 101),(R u36 Z2047 36)⟩⟩,⟨⟨Z576,(R u121 (R u114 Z2538 114) 121),(R (R u69 Z4616 69) u124 124),Z576⟩,⟨Z1041,(R u57 Z3021 57),(R Z5371 u124 124),Z1041⟩,⟨(R u32 Z1556 32),Z3719,Z6849,(R u32 Z1556 32)⟩,⟨(R (R Z2187 u110 110) u122 122),(R u69 Z4172 69),(R (R Z7428 u85 85) u101 101),(R (R Z2187 u110 110) u122 122)⟩⟩,⟨⟨Z663,(R u52 Z2671 52),(R u69 Z4712 69),Z663⟩,⟨(R u7 Z1149 7),Z3211,(R Z5479 u124 124),(R u7 Z1149 7)⟩,⟨(R u36 Z1723 36),Z3835,(R Z6942 u70 70),(R u36 Z1723 36)⟩,⟨(R u36 Z2253 36),(R u69 Z4252 69),(R Z7612 u101 101),(R u36 Z2253 36)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),(R (R u69 Z4364 69) u124 124),Z7717⟩,⟨Z864,Z2852,Z5078,Z864⟩,⟨(R Z1391 u92 92),Z3425,(R Z5821 u124 124),(R Z1391 u92 92)⟩,⟨Z1928,(R u69 Z3984 69),Z7078,Z1928⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R (R Z2452 u79 79) u103 103),(R u69 Z4540 69),(R (R Z487 u66 66) u73 73)⟩,⟨Z1002,(R u57 Z2948 57),(R Z5266 u124 124),Z1002⟩,⟨(R Z1472 u30 30),Z3613,(R Z6772 u77 77),(R Z1472 u30 30)⟩,⟨Z2083,(R u69 Z4092 69),(R (R Z7334 u77 77) u85 85),Z2083⟩⟩,⟨⟨Z583,(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122),(R u69 Z4636 69),Z583⟩,⟨Z1077,(R u57 Z3032 57),(R Z5388 u124 124),Z1077⟩,⟨Z1579,Z3757,(R Z6869 u101 101),Z1579⟩,⟨Z2220,(R u69 Z4188 69),(R Z7508 u85 85),Z2220⟩⟩,⟨⟨(R u94 Z690 94),(R u52 (R u36 Z2676 36) 52),(R (R u69 Z4732 69) u124 124),(R u94 Z690 94)⟩,⟨Z1221,(R Z3234 u64 64),(R Z5540 u124 124),Z1221⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3868,(R (R Z6973 u70 70) u85 85),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩,⟨(R u36 Z2259 36),(R u69 Z4276 69),(R Z7634 u85 85),(R u36 Z2259 36)⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z2402,(R u69 Z4392 69),(R Z7786 u101 101)⟩,⟨(R (R Z911 u66 66) u81 81),(R (R Z2875 u87 87) u103 103),Z5087,(R (R Z911 u66 66) u81 81)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z3456,(R Z5864 u124 124),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R (R Z1949 u46 46) u54 54),(R u69 Z4020 69),(R Z7229 u85 85),(R (R Z1949 u46 46) u54 54)⟩⟩,⟨⟨Z514,(R (R Z2480 u46 46) u64 64),(R u69 Z4556 69),Z514⟩,⟨(R (R Z1021 u92 92) u116 116),(R u121 Z2961 121),(R Z5296 u124 124),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z3668,(R Z6818 u85 85),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u121 Z2112 121),(R u69 Z4112 69),(R Z7366 u77 77),(R u121 Z2112 121)⟩⟩,⟨⟨(R Z597 u92 92),(R u52 Z2623 52),(R u69 Z4656 69),(R Z597 u92 92)⟩,⟨(R (R Z1098 u30 30) u54 54),(R u121 Z3059 121),Z5398,(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z3787,(R (R Z6895 u70 70) u101 101),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2238,(R u69 Z4216 69),Z7535,Z2238⟩⟩,⟨⟨(R u7 Z723 7),(R u52 (R u36 Z2686 36) 52),Z4788,(R u7 Z723 7)⟩,⟨(R u57 Z1248 57),(R (R Z3258 u125 125) u128 128),(R Z5570 u124 124),(R u57 Z1248 57)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z3876,(R Z6983 u70 70),(R u52 (R u36 Z1828 36) 52)⟩,⟨Z2272,(R u69 Z4296 69),(R Z7653 u85 85),Z2272⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10989 ok10989)
