import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s29518 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008908580441292858) (lf 90117) (lf 90117)) (node (lf 1253521) (lf 963864885103083564) (lf 1253521) (lf 1253521)) (node (lf 50032947060803) (lf 137999716098084) (lf 50032947060803) (lf 50032947060803)) (lf 1693419988264583256)) (node (node (lf 221195) (lf 7822122132363240767512) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 963869283820683316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709085556881) (lf 1130514567479771162) (lf 123709085556881) (lf 123709085556881)) (lf 3227943)) (node (node (lf 1812127763) (lf 963853891194765336) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 12214730854) (lf 12550824099) (lf 12550824099)) (node (lf 119311441764505) (lf 5534689829625983565832) (lf 119311441764505) (lf 119311441764505)) (lf 3424613)) (node (node (lf 5972893719) (lf 8265096193911231774748) (lf 5972893719) (lf 5972893719)) (node (lf 1564849) (lf 116555078467668) (lf 1564849) (lf 1564849)) (node (lf 7181459531) (lf 8191327223218675843084) (lf 7181459531) (lf 7181459531)) (lf 83571944390680))) (node (node (node (lf 1204359) (lf 116557293076564) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 94565517000748) (lf 15235063971) (lf 15235063971)) (node (lf 1053955576127045770) (lf 1130514566271811592) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 210014640521278)) (node (node (lf 112711552835717) (lf 774702705636900888) (lf 112711552835717) (lf 112711552835717)) (node (lf 792728653582860428) (lf 98964100382772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544308436063486623812) (lf 1130514568285077542) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3473717)) (node (node (lf 46732801155093) (lf 1053925882802782232) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642841255) (lf 102261427224634) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 8191047997842755108872) (lf 1826911) (lf 1826911)) (lf 3424627)) (node (node (lf 85232590831888008332066826) (lf 1053928081826037788) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161600707) (lf 1008923971121053782) (lf 14161600707) (lf 14161600707)) (node (lf 7584178279) (lf 6493992586751244533782) (lf 7584178279) (lf 7584178279)) (lf 100067101958188))) (node (node (node (lf 2483134469) (lf 9060532314) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 1053942380443287604) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854109071898132620) (lf 1130517865075179532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3227913)) (node (node (lf 1187975) (lf 837769596450062360) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 112162400763980) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 1130517867491098672) (lf 52232775720983) (lf 52232775720983)) (lf 3211591)) (node (node (lf 117108525670533) (lf 774704905331245084) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638710399003) (lf 954875277900152908) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690018385) (lf 8191291192222633558024) (lf 53332690018385) (lf 53332690018385)) (lf 3506557)) (node (node (lf 10537361557) (lf 810742498443296812) (lf 10537361557) (lf 10537361557)) (node (lf 954875284410613892) (lf 1053965465221333082) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13651122103079349665842) (lf 8191327230915257237530) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 954862086109429812))) (node (node (node (lf 581639) (lf 9329049700) (lf 581639) (lf 581639)) (node (lf 96768164659336) (lf 918833286875807796) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966989007) (lf 1130496975025029142) (lf 14966989007) (lf 14966989007)) (lf 3195157)) (node (node (lf 3288473613) (lf 918817893713018904) (lf 3288473613) (lf 3288473613)) (node (lf 1450159) (lf 117659958968406) (lf 1450159) (lf 1450159)) (node (lf 9076770979996205891734) (lf 1130525565549002822) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3424597)) (node (node (lf 118207768879251) (lf 100066027946012) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124085) (lf 112158239932492) (lf 4094124085) (lf 4094124085)) (node (lf 7181475939) (lf 6493929530858903093260) (lf 7181475939) (lf 7181475939)) (lf 837753102634795032)) (node (node (lf 1564831) (lf 837764096744439852) (lf 1564831) (lf 1564831)) (node (lf 1712327) (lf 123153356193888) (lf 1712327) (lf 1712327)) (node (lf 991349) (lf 8191291225207982391364) (lf 991349) (lf 991349)) (lf 116560447463508)))) (node (node (node (node (lf 286727) (lf 102263642062906) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 1008900880974168108) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 138001997799494) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2105595)) (node (node (lf 1269899) (lf 8633778871607937433624) (lf 1269899) (lf 1269899)) (node (lf 8633913991695749628042) (lf 98962892341300) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5839167571) (lf 1130496975964553252) (lf 5839167571) (lf 5839167571)) (lf 3162411)) (node (node (lf 14161191059) (lf 1053925882802683928) (lf 14161191059) (lf 14161191059)) (node (lf 3557187621) (lf 12214796400) (lf 3557187621) (lf 3557187621)) (node (lf 14564368537) (lf 7969660047360073564168) (lf 14564368537) (lf 14564368537)) (lf 3359079)) (node (node (lf 5972893705) (lf 954848890426392604) (lf 5972893705) (lf 5972893705)) (node (lf 1597507) (lf 1053958868151615572) (lf 1597507) (lf 1597507)) (node (lf 130307900334251) (lf 6051225691885624573972) (lf 130307900334251) (lf 130307900334251)) (lf 100066028216348))) (node (node (node (lf 1335435) (lf 116557561659476) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 94566053888044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 1103463281961631756) (lf 42336231399437) (lf 42336231399437)) (lf 3195139)) (node (node (lf 7527046280383705464964) (lf 819754098428903448) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693858444) (lf 1053941276368257076) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510330785989) (lf 1130500274902138922) (lf 121510330785989) (lf 121510330785989)) (lf 3277113)) (node (node (lf 83418980732527781374738436) (lf 1053925883742339096) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802505322647) (lf 1008908577958264890) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338079) (lf 7969741112153366380552) (lf 6510338079) (lf 6510338079)) (lf 3408249)) (node (node (lf 102814874558611) (lf 1053928082765594652) (lf 102814874558611) (lf 102814874558611)) (node (lf 8338874188302428700867) (lf 117654590095446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 876647) (lf 8191120063133374562326) (lf 876647) (lf 876647)) (lf 963864887317676076))) (node (node (node (lf 9463472261) (lf 9060679770) (lf 9463472261) (lf 9463472261)) (node (lf 12282290339) (lf 7822257255745224917044) (lf 12282290339) (lf 12282290339)) (node (lf 5436465227) (lf 1130493676355878932) (lf 5436465227) (lf 5436465227)) (lf 3178765)) (node (node (lf 1302667) (lf 1008906382290452504) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 1008922876978135124) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151126) (lf 1130512370872401982) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3342663)) (node (node (lf 7822122132367603810436) (lf 7527082315773431414812) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 32439015923739) (lf 954875279242330188) (lf 32439015923739) (lf 32439015923739)) (node (lf 193520556769360) (lf 6051198665889813790732) (lf 193520556769360) (lf 193520556769360)) (lf 3408255)) (node (node (lf 10537312397) (lf 100067101671468) (lf 10537312397) (lf 10537312397)) (node (lf 12027736550504384708614) (lf 128649974808666) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2007219) (lf 7969849213937586257956) (lf 2007219) (lf 2007219)) (lf 98965106933812))) (node (node (node (lf 1630343) (lf 9060679782) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 954862083089530932) (lf 58827831877675) (lf 58827831877675)) (node (lf 999913480378728646) (lf 1130514567211335702) (lf 999913480378728646) (lf 999913480378728646)) (lf 3277079)) (node (node (lf 5436219409) (lf 8265096191712208519192) (lf 5436219409) (lf 5436219409)) (node (lf 1450129) (lf 128655075131482) (lf 1450129) (lf 1450129)) (node (lf 53332287348821) (lf 1130522267685158992) (lf 53332287348821) (lf 53332287348821)) (lf 3359067)) (node (node (lf 118209782145171) (lf 7822257242551085383708) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074909) (lf 8265105231896812109908) (lf 4094074909) (lf 4094074909)) (node (lf 15772442787) (lf 7969669056758351577100) (lf 15772442787) (lf 15772442787)) (lf 963853892201398296)) (node (node (lf 14966579355) (lf 918828888829296684) (lf 14966579355) (lf 14966579355)) (node (lf 1630345) (lf 1053965465624068192) (lf 1630345) (lf 1630345)) (node (lf 2007253) (lf 8191327260602071187536) (lf 2007253) (lf 2007253)) (lf 12214919258)))) (node (node (node (node (lf 548883) (lf 112159515148364) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 94566053789740) (lf 2886000675) (lf 2886000675)) (node (lf 113813212455107) (lf 1130484879457419272) (lf 113813212455107) (lf 113813212455107)) (lf 2105581)) (node (node (lf 42334217805837) (lf 819749700382326808) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 1008905279289163828) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150867) (lf 1130514568150859812) (lf 14430150867) (lf 14430150867)) (lf 3457325)) (node (node (lf 12013756563) (lf 1008889886260592664) (lf 12013756563) (lf 12013756563)) (node (lf 4094074901) (lf 918836586618650682) (lf 4094074901) (lf 4094074901)) (node (lf 1558297154224275530) (lf 6493929528659879837704) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3457387)) (node (node (lf 10268876937) (lf 963856089010061340) (lf 10268876937) (lf 10268876937)) (node (lf 5570617411) (lf 1053958869091172436) (lf 5570617411) (lf 5570617411)) (node (lf 1126029664987136170) (lf 7010501419716539875348) (lf 1126029664987136170) (lf 1126029664987136170)) (lf 963856091224653852))) (node (node (node (lf 1597603) (lf 117656804687958) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 837769598329110580) (lf 11611185315) (lf 11611185315)) (node (lf 114912724082885) (lf 1130493675819008012) (lf 114912724082885) (lf 114912724082885)) (lf 3260675)) (node (node (lf 139271) (lf 7896017195049270280216) (lf 139271) (lf 139271)) (node (lf 4228259887) (lf 954865387798429754) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406084) (lf 1130514568553513002) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3522875)) (node (node (lf 117108525670547) (lf 6862963500321660567580) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986125593821334) (lf 1053944574500454458) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123710025162911) (lf 7969849198544423469064) (lf 123710025162911) (lf 123710025162911)) (lf 3506553)) (node (node (lf 837755303000948874) (lf 7527082324569524437036) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 55531042021381) (lf 1053959967663243350) (lf 55531042021381) (lf 55531042021381)) (node (lf 7583965233) (lf 7969885235038023893014) (lf 7583965233) (lf 7583965233)) (lf 94567328956460))) (node (node (node (lf 13221601413) (lf 1053965467436007520) (lf 13221601413) (lf 13221601413)) (node (lf 11208532105) (lf 837768493448773684) (lf 11208532105) (lf 11208532105)) (node (lf 5302214727) (lf 1130507970007253012) (lf 5302214727) (lf 5302214727)) (lf 3293453)) (node (node (lf 1433735) (lf 100065759592472) (lf 1433735) (lf 1433735)) (node (lf 62125695672337) (lf 116560447275092) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441649815) (lf 1130525565012131902) (lf 119311441649815) (lf 119311441649815)) (lf 3342667)) (node (node (lf 7822230220957885309060) (lf 8264952078723155656732) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11584825526706189451290) (lf 112156897656908) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101321425) (lf 7010429357724455305228) (lf 15101321425) (lf 15101321425)) (lf 702645113813434392)) (node (node (lf 2080595991) (lf 100067101835308) (lf 2080595991) (lf 2080595991)) (node (lf 14430036163) (lf 7517028442) (lf 14430036163) (lf 14430036163)) (node (lf 2023603) (lf 8191264187117543702566) (lf 2023603) (lf 2023603)) (lf 1053941275965161479))) (node (node (node (lf 1188959098322862084) (lf 128652189565034) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884532267569981440010) (lf 8634031088580233429044) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396716465226540220432) (lf 1130493676758532122) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3293467)) (node (node (lf 14026940557) (lf 954846691403137048) (lf 14026940557) (lf 14026940557)) (node (lf 3959840787) (lf 1053965470321688672) (lf 3959840787) (lf 3959840787)) (node (lf 53332287348761) (lf 5534653800828964536328) (lf 53332287348761) (lf 53332287348761)) (lf 3318163)) (node (node (lf 7896026202252887867526) (lf 8633913981795782049820) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228341791) (lf 963886876006727764) (lf 4228341791) (lf 4228341791)) (node (lf 1603345245797105700) (lf 7010501415318493364236) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 1008889888743620632)) (node (node (lf 1302685) (lf 8265096202707324796972) (lf 1302685) (lf 1302685)) (node (lf 14564237449) (lf 128650914381924) (lf 14564237449) (lf 14564237449)) (lf 8121147495) (lf 12214952036)))) (node (node (node (node (lf 1138821) (lf 1008922874092453972) (lf 1138821) (lf 1138821)) (node (lf 6644129827) (lf 1008900882047959084) (lf 6644129827) (lf 6644129827)) (node (lf 1053955576194228418) (lf 1130496974085505032) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1153058959936815324)) (node (node (lf 112710479126669) (lf 7895981166252251250712) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292645) (lf 1008905280631341108) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 1130500274633703462) (lf 14430134419) (lf 14430134419)) (lf 3244337)) (node (node (lf 29138736029715) (lf 83569729634328) (lf 29138736029715) (lf 29138736029715)) (node (lf 99517816152213) (lf 8265105217603160948794) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305037) (lf 7969669054559328321544) (lf 15101305037) (lf 15101305037)) (lf 3457393)) (node (node (lf 50029725442067) (lf 1008892085954936860) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624713411) (lf 1053959967663145046) (lf 13624713411) (lf 13624713411)) (node (lf 15906726093) (lf 7674755343157132083220) (lf 15906726093) (lf 15906726093)) (lf 85770967646236))) (node (node (node (lf 1409359877) (lf 117656804786262) (lf 1409359877) (lf 1409359877)) (node (lf 12148056197) (lf 100067638460468) (lf 12148056197) (lf 12148056197)) (node (lf 114912724033677) (lf 1130507969470382092) (lf 114912724033677) (lf 114912724033677)) (lf 3350935)) (node (node (lf 385055) (lf 810731502655930392) (lf 385055) (lf 385055)) (node (lf 385067) (lf 102266796032058) (lf 385067) (lf 385067)) (node (lf 9003002018649834291348) (lf 1130507971886301232) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3547567)) (node (node (lf 99516071190661) (lf 774704903854850076) (lf 99516071190661) (lf 99516071190661)) (node (lf 20938391576) (lf 1053944575440011322) (lf 20938391576) (lf 20938391576)) (node (lf 123160269275294) (lf 8191246156226359771144) (lf 123160269275294) (lf 123160269275294)) (lf 3391869)) (node (node (lf 1279055281468424212) (lf 8264952087519248678956) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 117111747289283) (lf 1053959968602800214) (lf 117111747289283) (lf 117111747289283)) (node (lf 974931) (lf 8191327228716233981974) (lf 974931) (lf 974931)) (lf 100067638829108))) (node (node (node (lf 7231862348606289805445) (lf 123154631426144) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879620745) (lf 7822338320538517733428) (lf 11879620745) (lf 11879620745)) (node (lf 647239) (lf 1130525562193559572) (lf 647239) (lf 647239)) (lf 3260687)) (node (node (lf 1695919) (lf 8633913979596758794264) (lf 1695919) (lf 1695919)) (node (lf 11216124826914795126800) (lf 117659958804566) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122609976533143) (lf 1130522266879852612) (lf 122609976533143) (lf 122609976533143)) (lf 3211601)) (node (node (lf 10256777027746147745798) (lf 810733702887145500) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1126004372998078634) (lf 1008918474234003532) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 17248821457) (lf 7674512144379207122956) (lf 17248821457) (lf 17248821457)) (lf 810731504870522904)) (node (node (lf 6375596055) (lf 837764095402262572) (lf 6375596055) (lf 6375596055)) (node (lf 14564253893) (lf 8053981274) (lf 14564253893) (lf 14564253893)) (node (lf 1859795) (lf 8191237167718802685994) (lf 1859795) (lf 1859795)) (lf 98965375615028))) (node (node (node (lf 1187977) (lf 6641530511643681980440) (lf 1187977) (lf 1187977)) (node (lf 129204227498147) (lf 8265105214304626065460) (lf 129204227498147) (lf 129204227498147)) (node (lf 123709085573325) (lf 1130500273828397082) (lf 123709085573325) (lf 123709085573325)) (lf 3522845)) (node (node (lf 14027202705) (lf 963853889852588056) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 128655075131492) (lf 12148170899) (lf 12148170899)) (node (lf 66526426865689) (lf 7231754255613330292744) (lf 66526426865689) (lf 66526426865689)) (lf 3490145)) (node (node (lf 13745439023113) (lf 8633995046589074866204) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325087) (lf 1008922871609426004) (lf 12819325087) (lf 12819325087)) (node (lf 7986798631) (lf 7010555458514021908492) (lf 7986798631) (lf 7986798631)) (lf 1053925884748972056)) (node (node (lf 1286297) (lf 954857686519414828) (lf 1286297) (lf 1286297)) (node (lf 1712265) (lf 8053981286) (lf 1712265) (lf 1712265)) (lf 7986798679) (lf 12214919288))))) (node (node (node (node (node (lf 155653) (lf 102263641899066) (lf 155653) (lf 155653)) (node (lf 1843353) (lf 8634040091381441675308) (lf 1843353) (lf 1843353)) (node (lf 58829979623499) (lf 137999850315814) (lf 58829979623499) (lf 58829979623499)) (lf 2056427)) (node (node (lf 352267) (lf 8264843990133075312664) (lf 352267) (lf 352267)) (node (lf 8633859947400709554314) (lf 963869284357554228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15101206673) (lf 1130517866014703642) (lf 15101206673) (lf 15101206673)) (lf 3260711)) (node (node (lf 10134659219) (lf 1008889885857890328) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 12214796390) (lf 12550824083) (lf 12550824083)) (node (lf 15101272279) (lf 6051198663690790535176) (lf 15101272279) (lf 15101272279)) (lf 3457381)) (node (node (lf 1677893641) (lf 954848889621086236) (lf 1677893641) (lf 1677893641)) (node (lf 2105535) (lf 1053958868151599188) (lf 2105535) (lf 2105535)) (node (lf 7181262891) (lf 7674521155976508391444) (lf 7181262891) (lf 7181262891)) (lf 83572212826136))) (node (node (node (lf 1335431) (lf 1053958870366240852) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 94566053871660) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 1130517864806744072) (lf 1679437) (lf 1679437)) (lf 2105569)) (node (node (lf 112711552966797) (lf 8633850929201975492632) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693907620) (lf 1053941275965571124) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308436063486623764) (lf 1130517866820010022) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3522869)) (node (node (lf 46731190509573) (lf 83570400739352) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015642841239) (lf 1053944574500356154) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034775) (lf 6272631650169745866760) (lf 53332690034775) (lf 53332690034775)) (lf 3506547)) (node (node (lf 85232590957989897477251082) (lf 85769423994908) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235342531) (lf 8634085150467459645526) (lf 15235342531) (lf 15235342531)) (node (lf 925803) (lf 7969741119849947774998) (lf 925803) (lf 925803)) (lf 100067101990956))) (node (node (node (lf 4630618117) (lf 128649974726663) (lf 4630618117) (lf 4630618117)) (node (lf 1324114368157466630) (lf 100067638640692) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8707854107422429315212) (lf 1130525561656688652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3260681)) (node (node (lf 1302673) (lf 918834389742878744) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 112162400829516) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 1130522265537675312) (lf 48934106488855) (lf 48934106488855)) (lf 3227975)) (node (node (lf 117110136348821) (lf 774704905868115996) (lf 117110136348821) (lf 117110136348821)) (node (lf 33539064422427) (lf 954875278034370636) (lf 33539064422427) (lf 33539064422427)) (node (lf 1585320401457315920) (lf 8191327221019652587528) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3539325)) (node (node (lf 10537361549) (lf 954863188104085548) (lf 10537361549) (lf 10537361549)) (node (lf 1630279) (lf 123152819290202) (lf 1630279) (lf 1630279)) (node (lf 2056437) (lf 7969759141945038684196) (lf 2056437) (lf 2056437)) (lf 954862086377865268))) (node (node (node (lf 1122439) (lf 9329115236) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 918833287546896436) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 1130500273559961622) (lf 13893198023) (lf 13893198023)) (lf 3162391)) (node (node (lf 5435957261) (lf 8633995044390051610648) (lf 5435957261) (lf 5435957261)) (node (lf 1450157) (lf 123157516910682) (lf 1450157) (lf 1450157)) (node (lf 9076798002144061472918) (lf 1130517869235929162) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3473749)) (node (node (lf 100615985504407) (lf 1053942378832674844) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124077) (lf 1053954470507790412) (lf 4094124077) (lf 4094124077)) (node (lf 6778806339) (lf 7231799293808627335180) (lf 6778806339) (lf 6778806339)) (lf 837753102903230488)) (node (node (lf 1826975) (lf 7822338316140471222316) (lf 1826975) (lf 1826975)) (node (lf 14027382921) (lf 1053965465221382240) (lf 14027382921) (lf 14027382921)) (node (lf 958565) (lf 8191327254005001420868) (lf 958565) (lf 958565)) (lf 116560447496276)))) (node (node (node (node (lf 155659) (lf 102263910498362) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 94564845830188) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 138002266234954) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2056429)) (node (node (lf 1400971) (lf 702645112269930520) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 1053941275965472820) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 1130500274499485732) (lf 6107603027) (lf 6107603027)) (lf 3195179)) (node (node (lf 10403111059) (lf 83570400641048) (lf 10403111059) (lf 10403111059)) (node (lf 3557187605) (lf 7822338323837052616762) (lf 3557187605) (lf 3557187605)) (node (lf 1008925627905638552) (lf 5682272789415183171592) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3457383)) (node (node (lf 10268893333) (lf 954848890963263516) (lf 10268893333) (lf 10268893333)) (node (lf 4765294659) (lf 116555749572692) (lf 4765294659) (lf 4765294659)) (node (lf 130307900137643) (lf 7969687075554907602964) (lf 130307900137643) (lf 130307900137643)) (lf 100066028249116))) (node (node (node (lf 1597579) (lf 117656804606038) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 1053936878321745964) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 1130484879725854732) (lf 44535388872717) (lf 44535388872717)) (lf 3219847)) (node (node (lf 7527046286980976582794) (lf 6862999526919656341528) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433647) (lf 1053941276905127988) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 1130507971483648042) (lf 117112149942421) (lf 117112149942421)) (lf 3309881)) (node (node (lf 99516071190675) (lf 83570937692184) (lf 99516071190675) (lf 99516071190675)) (node (lf 855784546461073558) (lf 1008908579166224442) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6376087639) (lf 8191102041038283653128) (lf 6376087639) (lf 6376087639)) (lf 3424633)) (node (node (lf 6862900449933387776138) (lf 85769960947740) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1613893) (lf 1053959967663226966) (lf 1613893) (lf 1613893)) (node (lf 876623) (lf 7969786155846221561878) (lf 876623) (lf 876623)) (lf 963864887586111532))) (node (node (node (lf 10000343173) (lf 9329115226) (lf 10000343173) (lf 10000343173)) (node (lf 12282355879) (lf 7896044232040197341236) (lf 12282355879) (lf 12282355879)) (node (lf 5436465223) (lf 1130494775867523092) (lf 5436465223) (lf 5436465223)) (lf 3195149)) (node (node (lf 1433739) (lf 100065759494168) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 116560447176788) (lf 12819226791) (lf 12819226791)) (node (lf 119311441748119) (lf 1130514569895690302) (lf 119311441748119) (lf 119311441748119)) (lf 3162443)) (node (node (lf 7822230220957885309074) (lf 7822230220953321111580) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11584834534455804051498) (lf 8265105227498765598796) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101321437) (lf 6124985642184786214924) (lf 15101321437) (lf 15101321437)) (lf 3441023)) (node (node (lf 14832345237) (lf 100067101687852) (lf 14832345237) (lf 14832345237)) (node (lf 12027736550504854511622) (lf 7517012058) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 2056439) (lf 8191327236412815376420) (lf 2056439) (lf 2056439)) (lf 98965375369268))) (node (node (node (lf 1122313) (lf 9329115238) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 8265096207105371308084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 1130517865746268182) (lf 1712209) (lf 1712209)) (lf 3293463)) (node (node (lf 9731940489) (lf 954846690597830680) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 12214796378) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 1130525566220091472) (lf 66526426882133) (lf 66526426882133)) (lf 3391835)) (node (node (lf 118209782210711) (lf 8264979100320919928860) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 963886875201421396) (lf 4094009373) (lf 4094009373)) (node (lf 128658095751330) (lf 7453178237092054122508) (lf 128658095751330) (lf 128658095751330)) (lf 963853892469833752)) (node (node (lf 12819095703) (lf 8633995055385167888428) (lf 12819095703) (lf 12819095703)) (node (lf 1712325) (lf 1053965466160939104) (lf 1712325) (lf 1712325)) (lf 2007221) (lf 12214952026)))) (node (node (node (node (lf 548899) (lf 963886877550231636) (lf 548899) (lf 548899)) (node (lf 3422871587) (lf 1008900881242652716) (lf 3422871587) (lf 3422871587)) (node (lf 129206509478091) (lf 1130488177992351752) (lf 129206509478091) (lf 129206509478091)) (lf 2105565)) (node (node (lf 80999653353768227677749252) (lf 6862963498122637312024) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 1008905279423381556) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 1130517866685792292) (lf 14295916739) (lf 14295916739)) (lf 3522861)) (node (node (lf 14161240211) (lf 8634085116382599184408) (lf 14161240211) (lf 14161240211)) (node (lf 3557072917) (lf 7896161328929044070458) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224275482) (lf 7231799291609604079624) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244399)) (node (node (lf 14563877013) (lf 85769423896604) (lf 14563877013) (lf 14563877013)) (node (lf 5570650179) (lf 116556286525524) (lf 5570650179) (lf 5570650179)) (node (lf 1126029664986939562) (lf 7969759133148945661972) (lf 1126029664986939562) (lf 1126029664986939562)) (lf 1008892087766876188))) (node (node (node (lf 7158066364012550996100) (lf 117656804704342) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 918834391621926964) (lf 12148056227) (lf 12148056227)) (node (lf 114912724082829) (lf 1130494775330652172) (lf 114912724082829) (lf 114912724082829)) (lf 3285391)) (node (node (lf 253969) (lf 810731501850624024) (lf 253969) (lf 253969)) (node (lf 401455) (lf 963872587053187130) (lf 401455) (lf 401455)) (node (lf 9003002018649834406036) (lf 1130517867088445482) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162431)) (node (node (lf 117110136283283) (lf 7527046286976412385308) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220062870) (lf 102262098411578) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123160269340878) (lf 7453367386077380771848) (lf 123160269340878) (lf 123160269340878)) (lf 3187075)) (node (node (lf 837756402512576650) (lf 7822230229749414133804) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11953868503918561476612) (lf 117655261200470) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 202317723467824) (lf 8191246163922941165590) (lf 202317723467824) (lf 202317723467824)) (lf 1053936880133685292))) (node (node (node (lf 11074183301) (lf 123154362925152) (lf 11074183301) (lf 11074183301)) (node (lf 1368229) (lf 837768493582991412) (lf 1368229) (lf 1368229)) (node (lf 6375989323) (lf 1130512368053829652) (lf 6375989323) (lf 6375989323)) (lf 3162383)) (node (node (lf 1695879) (lf 100065759658008) (lf 1695879) (lf 1695879)) (node (lf 1369121227842879504) (lf 116560447340628) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 135804250415255) (lf 1130512371275055172) (lf 135804250415255) (lf 135804250415255)) (lf 3457357)) (node (node (lf 1237015) (lf 810733701544968220) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 112158239834188) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305049) (lf 7231790286609372577804) (lf 15101305049) (lf 15101305049)) (lf 702645114081869848)) (node (node (lf 4228112411) (lf 7822257251347178405932) (lf 4228112411) (lf 4228112411)) (node (lf 14430101703) (lf 8053899354) (lf 14430101703) (lf 14430101703)) (node (lf 2056419) (lf 8191327237512327004198) (lf 2056419) (lf 2056419)) (lf 1053941275965161483))) (node (node (node (lf 1188963496369373188) (lf 9060679792) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 102816082665643) (lf 954862084565925940) (lf 102816082665643) (lf 102816082665643)) (node (lf 101553901350691461298487312) (lf 1130494776270176282) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3391773)) (node (node (lf 11879456905) (lf 954846691940007960) (lf 11879456905) (lf 11879456905)) (node (lf 12282405043) (lf 123157517041760) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882073) (lf 6051162634893771505672) (lf 66526426882073) (lf 66526426882073)) (lf 3375457)) (node (node (lf 7896026205551489900678) (lf 837755300114546716) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1432179320012783646) (lf 963886876543598676) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 13134604253569890156580) (lf 7969732107153134878732) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 83571944226840)) (node (node (lf 1302681) (lf 954857685714108460) (lf 1302681) (lf 1302681)) (node (lf 1613961) (lf 8053981284) (lf 1613961) (lf 1613961)) (lf 8121147479) (lf 12214919270)))) (node (node (node (node (lf 1204357) (lf 116557293060180) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 1008900882584829996) (lf 11208532131) (lf 11208532131)) (node (lf 927853687049044106) (lf 1130500272620437512) (lf 927853687049044106) (lf 927853687049044106)) (lf 974943)) (node (node (lf 112711552868493) (lf 774702704831594520) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 98962892423220) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 1130507971215212582) (lf 1744981) (lf 1744981)) (lf 3309873)) (node (node (lf 29139004465171) (lf 1053925882802765848) (lf 29139004465171) (lf 29139004465171)) (node (lf 134152566751396) (lf 963872581550260282) (lf 134152566751396) (lf 134152566751396)) (node (lf 14832804045) (lf 8191029983444245594120) (lf 14832804045) (lf 14832804045)) (lf 3482023)) (node (node (lf 50031738724379) (lf 1053928081826021404) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 117655261102166) (lf 14161584323) (lf 14161584323)) (node (lf 15906726061) (lf 8191264177221939052564) (lf 15906726061) (lf 15906726061)) (lf 85771236081692))) (node (node (node (lf 2483101701) (lf 117656804851798) (lf 2483101701) (lf 2483101701)) (node (lf 810742502000967812) (lf 1008906384169500724) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8707854109071898132676) (lf 1130511268005314572) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3482023)) (node (node (lf 647199) (lf 8633886957998994522136) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 1053944579600760890) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 1130511270421233712) (lf 1761367) (lf 1761367)) (lf 3178821)) (node (node (lf 117108257235077) (lf 774704904525938716) (lf 117108257235077) (lf 117108257235077)) (node (lf 20938948632) (lf 102262635364410) (lf 20938948632) (lf 20938948632)) (node (lf 1008928926440472734) (lf 7674755336560062316552) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3416479)) (node (node (lf 1279055281468424204) (lf 810742497637990444) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 14295867589) (lf 117655798153302) (lf 14295867589) (lf 14295867589)) (node (lf 811091) (lf 8191102050933888303130) (lf 811091) (lf 811091)) (lf 100067638861876))) (node (node (node (lf 73735) (lf 9060532324) (lf 73735) (lf 73735)) (node (lf 1450149) (lf 7896125296833490157620) (lf 1450149) (lf 1450149)) (node (lf 778319) (lf 1130488178931875862) (lf 778319) (lf 778319)) (lf 3293455)) (node (node (lf 7600842271574581133446) (lf 837753101628162072) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1369155862660497424) (lf 117659958820950) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9076798002144061571270) (lf 1130525565414785092) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244369)) (node (node (lf 10256777031044749778950) (lf 837769596718497820) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1126004372998078618) (lf 1008918474770874444) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9445746397716005191888) (lf 7969660049559096819724) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 810731505138958360)) (node (node (lf 6375858207) (lf 837764095536480300) (lf 6375858207) (lf 6375858207)) (node (lf 1630405) (lf 123152148234336) (lf 1630405) (lf 1630405)) (node (lf 1859763) (lf 8191327239711350259754) (lf 1859763) (lf 1859763)) (lf 102266796302394))) (node (node (node (lf 1253513) (lf 819740904289173528) (lf 1253513) (lf 1253513)) (node (lf 129205167038635) (lf 963869283015376948) (lf 129205167038635) (lf 129205167038635)) (node (lf 15101206735) (lf 1130507970409906202) (lf 15101206735) (lf 15101206735)) (lf 3195173)) (node (node (lf 1204243) (lf 963853889986805784) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 12214730852) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769369) (lf 7453115184498247565320) (lf 66526963769369) (lf 66526963769369)) (lf 3514795)) (node (node (lf 1677910037) (lf 918820093407363100) (lf 1677910037) (lf 1677910037)) (node (lf 12819292335) (lf 8634085149367948017748) (lf 12819292335) (lf 12819292335)) (node (lf 6912794663) (lf 7674638245168773726220) (lf 6912794663) (lf 6912794663)) (lf 1053925885017407512)) (node (node (lf 15100780697) (lf 954857687056285740) (lf 15100780697) (lf 15100780697)) (node (lf 1777801) (lf 128650914431082) (lf 1777801) (lf 1777801)) (lf 16577650871) (lf 12214952056))))) (node (node (node (node (node (lf 286725) (lf 102263641915450) (lf 286725) (lf 286725)) (node (lf 1843345) (lf 963864885774172204) (lf 1843345) (lf 1843345)) (node (lf 58829979639883) (lf 138000118751274) (lf 58829979639883) (lf 58829979639883)) (lf 2056379)) (node (node (lf 614411) (lf 702645111464624152) (lf 614411) (lf 614411)) (node (lf 8633913991695816810634) (lf 1008905279020679220) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1008921229322190992) (lf 1130525562596212762) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3309863)) (node (node (lf 10403094675) (lf 83569595334680) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 128655075180650) (lf 1482805) (lf 1482805)) (node (lf 14564384921) (lf 6124985639985762959368) (lf 14564384921) (lf 14564384921)) (lf 3506533)) (node (node (lf 48929945329673) (lf 954848889755303964) (lf 48929945329673) (lf 48929945329673)) (node (lf 2105521) (lf 116555749556308) (lf 2105521) (lf 2105521)) (node (lf 1630361895557480490) (lf 7969669061156398088212) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 810733703893778460))) (node (node (node (lf 1597575) (lf 116557293158484) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 1053936877919060012) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 1130522262853320712) (lf 44535388921925) (lf 44535388921925)) (lf 3162371)) (node (node (lf 6346382602072256233604) (lf 774702706307989528) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693907596) (lf 98963563528244) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308434414017740820) (lf 1130522264866586662) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178809)) (node (node (lf 46732801187861) (lf 83570937610264) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 102262098313274) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338139) (lf 6493992579054663139336) (lf 6510338139) (lf 6510338139)) (lf 3252619)) (node (node (lf 85232590957989897410068490) (lf 85769960865820) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 1008923971792142422) (lf 14161633475) (lf 14161633475)) (node (lf 925799) (lf 8191102048734865047574) (lf 925799) (lf 925799)) (lf 837764098019508268))) (node (node (node (lf 4630683653) (lf 128651921014874) (lf 4630683653) (lf 4630683653)) (node (lf 1324114368627269638) (lf 100067638706228) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 8707854109071898083468) (lf 1130485979774369812) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3293449)) (node (node (lf 1433745) (lf 954863186761908248) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 963886880704348244) (lf 12819243183) (lf 12819243183)) (node (lf 47834326425623) (lf 1130525564072607792) (lf 47834326425623) (lf 47834326425623)) (lf 3260743)) (node (node (lf 117110136283269) (lf 819754098697338908) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576115739) (lf 8634031101774372962380) (lf 34638576115739) (lf 34638576115739)) (node (lf 193520556818520) (lf 5534689831825006821388) (lf 193520556818520) (lf 193520556818520)) (lf 3359103)) (node (node (lf 14832345243) (lf 100067101589548) (lf 14832345243) (lf 14832345243)) (node (lf 12027664488512300269574) (lf 123153356161114) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2007267) (lf 7010555471708161441828) (lf 2007267) (lf 2007267)) (lf 963869285364187188))) (node (node (node (lf 1237127) (lf 128652189450342) (lf 1237127) (lf 1237127)) (node (lf 32438747504683) (lf 918833288083767348) (lf 32438747504683) (lf 32438747504683)) (node (lf 14966972619) (lf 1130507970141470742) (lf 14966972619) (lf 14966972619)) (lf 3211543)) (node (node (lf 3288473609) (lf 918817894384107544) (lf 3288473609) (lf 3288473609)) (node (lf 11879686289) (lf 12214632538) (lf 11879686289) (lf 11879686289)) (node (lf 9076798001593970114710) (lf 1130522267282505802) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490133)) (node (node (lf 118208171548823) (lf 100066028027932) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124061) (lf 112158240014412) (lf 4094124061) (lf 4094124061)) (node (lf 6778806307) (lf 7453160222693544607756) (lf 6778806307) (lf 6778806307)) (lf 954846692946640920)) (node (node (lf 10671579287) (lf 7896125292435443646508) (lf 10671579287) (lf 10671579287)) (node (lf 1777863) (lf 123152819339360) (lf 1777863) (lf 1777863)) (node (lf 958549) (lf 8191327255104513048646) (lf 958549) (lf 958549)) (lf 117659959091286)))) (node (node (node (node (lf 286731) (lf 112159246549068) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 1053936877918961708) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385855918090) (lf 138003608412254) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2056413)) (node (node (lf 1663115) (lf 702645112806801432) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 98963563429940) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 1130507971080994852) (lf 6107619411) (lf 6107619411)) (lf 3244331)) (node (node (lf 12013723795) (lf 83570937511960) (lf 12013723795) (lf 12013723795)) (node (lf 33538661834789) (lf 918836585410691130) (lf 33538661834789) (lf 33538661834789)) (node (lf 52232909840411) (lf 6124994647185017716744) (lf 52232909840411) (lf 52232909840411)) (lf 3359083)) (node (node (lf 10268893321) (lf 8265105201110486532124) (lf 10268893321) (lf 10268893321)) (node (lf 5033730115) (lf 116556286443604) (lf 5033730115) (lf 5033730115)) (node (lf 129207851638955) (lf 6272631656766815633428) (lf 129207851638955) (lf 129207851638955)) (lf 954848891969896476))) (node (node (node (lf 1335443) (lf 1008923973335646294) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 1053936878858616876) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920104460) (lf 1130485979237498892) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3227907)) (node (node (lf 7527046286980775231620) (lf 7527082313574408159256) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 98964100481076) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 1130511270018580522) (lf 119311307415701) (lf 119311307415701)) (lf 3359035)) (node (node (lf 117108257235091) (lf 6641602571436743295004) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220161190) (lf 1053944574500438074) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6376087583) (lf 6494019600652427411464) (lf 6376087583) (lf 6376087583)) (lf 3449251)) (node (node (lf 711654513434574986) (lf 819754099771080748) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55530505150531) (lf 117655261184086) (lf 55530505150531) (lf 55530505150531)) (node (lf 843855) (lf 7453367393773962166294) (lf 843855) (lf 843855)) (lf 94567060504620))) (node (node (node (lf 10000375941) (lf 123154362843232) (lf 10000375941) (lf 10000375941)) (node (lf 819750800901554310) (lf 837768492777685044) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6376005711) (lf 1130496974890811412) (lf 6376005711) (lf 6376005711)) (lf 3244301)) (node (node (lf 1695883) (lf 100065759510552) (lf 1695883) (lf 1695883)) (node (lf 855780697969082534) (lf 116560447193172) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 122610110881991) (lf 1130517868430622782) (lf 122610110881991) (lf 122610110881991)) (lf 3195211)) (node (node (lf 7822230218758660702340) (lf 7896017197248293535772) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11584834534455804051482) (lf 963882477289128012) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123710025179345) (lf 6272559594774731063308) (lf 123710025179345) (lf 123710025179345)) (lf 3506559)) (node (node (lf 990878240020267148) (lf 1053942379906416684) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768159698950) (lf 8053882970) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023651) (lf 8191147093527231856678) (lf 2023651) (lf 2023651)) (lf 98965107015732))) (node (node (node (lf 9739988966106397196292) (lf 128650377510919) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 954862083760619572) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192781) (lf 1130522263792844822) (lf 62128917192781) (lf 62128917192781)) (lf 3195163)) (node (node (lf 1187981) (lf 954846690732048408) (lf 1187981) (lf 1187981)) (node (lf 3959857203) (lf 123157516943456) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603545) (lf 1130525566756962392) (lf 48934106603545) (lf 48934106603545)) (lf 3440987)) (node (node (lf 6715326495144419672198) (lf 837755299309240348) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564735) (lf 963886875335639124) (lf 1564735) (lf 1564735)) (node (lf 55531981545509) (lf 7969687071156861091852) (lf 55531981545509) (lf 55531981545509)) (lf 83571944144920)) (node (node (lf 14966579351) (lf 918828889500385324) (lf 14966579351) (lf 14966579351)) (node (lf 14027366537) (lf 123153356292192) (lf 14027366537) (lf 14027366537)) (lf 2023543) (lf 123157517262944)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963886877818667092) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 1008900881376870444) (lf 6644097059) (lf 6644097059)) (node (lf 129206375243971) (lf 1130493675550572552) (lf 129206375243971) (lf 129206375243971)) (lf 2007261)) (node (node (lf 81000833945388945089052676) (lf 7527046284777389129752) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 8634085131775761973300) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 1130525563267301412) (lf 14295916691) (lf 14295916691)) (lf 3178801)) (node (node (lf 7748434236364146507923) (lf 1008889886931681304) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 8265096210403906191418) (lf 33538661720085) (lf 33538661720085)) (node (lf 1558297154224209946) (lf 7305586267904576503816) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3285391)) (node (node (lf 972861642219094152) (lf 1008892085149630492) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 6644392003) (lf 117654455795798) (lf 6644392003) (lf 6644392003)) (node (lf 9224435015574619766954) (lf 7969786154746709934100) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 85770967482396))) (node (node (node (lf 1089541) (lf 117654589980683) (lf 1089541) (lf 1089541)) (node (lf 12148121765) (lf 954863188640956468) (lf 12148121765) (lf 12148121765)) (node (lf 130305886871749) (lf 1130496974353940492) (lf 130305886871749) (lf 130305886871749)) (lf 3293443)) (node (node (lf 385041) (lf 8264952076524132401176) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 102266795933754) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 1130522265135022122) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3277119)) (node (node (lf 99516339658901) (lf 7822194192156302082076) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 102262635282490) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008928926440472734) (lf 7674728314962298044424) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3219847)) (node (node (lf 1286173) (lf 7896017206044386557996) (lf 1286173) (lf 1286173)) (node (lf 13758931139) (lf 117655798071382) (lf 13758931139) (lf 13758931139)) (node (lf 974965) (lf 7674755344256643710998) (lf 974965) (lf 974965)) (lf 94567329038380))) (node (node (node (lf 13221666949) (lf 123154631360608) (lf 13221666949) (lf 13221666949)) (node (lf 1450151) (lf 837768494254080052) (lf 1450151) (lf 1450151)) (node (lf 647243) (lf 1130514567077117972) (lf 647243) (lf 647243)) (lf 3211535)) (node (node (lf 1433759) (lf 837753100285984792) (lf 1433759) (lf 1433759)) (node (lf 1369155862660497452) (lf 117659958722646) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 122609976631495) (lf 1130514570298343492) (lf 122609976631495) (lf 122609976631495)) (lf 3490125)) (node (node (lf 10256524826167014998022) (lf 810733701679185948) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911276699) (lf 1008918473428697164) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305041) (lf 7305577262904345001996) (lf 15101305041) (lf 15101305041)) (lf 774702707851493400)) (node (node (lf 6375596059) (lf 7896044227642150830124) (lf 6375596059) (lf 6375596059)) (node (lf 963883583311200390) (lf 128650377511002) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2056403) (lf 7969786166841337839658) (lf 2056403) (lf 2056403)) (lf 98963563118599))) (node (node (node (lf 1188963496839159814) (lf 9329115248) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 129204361732267) (lf 954862085102796852) (lf 129204361732267) (lf 129204361732267)) (node (lf 12396716473473078771728) (lf 765696606900404250) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3440925)) (node (node (lf 1450129) (lf 963853889181499416) (lf 1450129) (lf 1450129)) (node (lf 12550840499) (lf 123157517107296) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769429) (lf 6272523563778688778248) (lf 66526963769429) (lf 66526963769429)) (lf 3408225)) (node (node (lf 7896026205551422750854) (lf 837755300651417628) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819325111) (lf 116556286345300) (lf 12819325111) (lf 12819325111)) (node (lf 1603345245796859940) (lf 8191102043237306908684) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 83571944243224)) (node (node (lf 1843359) (lf 954857685848326188) (lf 1843359) (lf 1843359)) (node (lf 1777873) (lf 128650377511014) (lf 1777873) (lf 1777873)) (lf 974951) (lf 12214952038)))) (node (node (node (node (lf 1335429) (lf 116557561495636) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 94564845912108) (lf 11476967587) (lf 11476967587)) (node (lf 1053955576194228362) (lf 1130507969201946632) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 974911)) (node (node (lf 95118293049477) (lf 8264916047727113371672) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 1053941275965554740) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 1130511269750145062) (lf 46734814781461) (lf 46734814781461)) (lf 3391797)) (node (node (lf 29139004497941) (lf 83570400722968) (lf 29139004497941) (lf 29139004497941)) (node (lf 134152566751380) (lf 963872581684478010) (lf 134152566751380) (lf 134152566751380)) (node (lf 14832803997) (lf 6272586614173472079880) (lf 14832803997) (lf 14832803997)) (lf 3359091)) (node (node (lf 50031738740763) (lf 85769423978524) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235326147) (lf 117655797973078) (lf 15235326147) (lf 15235326147)) (node (lf 15906480301) (lf 8191327227616722354196) (lf 15906480301) (lf 15906480301)) (lf 810742499986800684))) (node (node (node (lf 4630585349) (lf 117657073287254) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 100067638542388) (lf 1368103) (lf 1368103)) (node (lf 8117504253868195217548) (lf 1130512367516958732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3178761)) (node (node (lf 81605370723245044590002182) (lf 810731503327019032) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 385063) (lf 102266796113978) (lf 385063) (lf 385063)) (node (lf 48934106587207) (lf 1130512369932877872) (lf 48934106587207) (lf 48934106587207)) (lf 3195205)) (node (node (lf 117110136316053) (lf 774704904660156444) (lf 117110136316053) (lf 117110136316053)) (node (lf 171531867422744) (lf 7896161338824648720460) (lf 171531867422744) (lf 171531867422744)) (node (lf 122609909481630) (lf 7969903241739952013320) (lf 122609909481630) (lf 122609909481630)) (lf 3441021)) (node (node (lf 10478020865789331144716) (lf 810742497772208172) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14295801989) (lf 123152013983834) (lf 14295801989) (lf 14295801989)) (node (lf 811059) (lf 8191120065332397817882) (lf 811059) (lf 811059)) (lf 837768495797583924))) (node (node (node (lf 188423) (lf 9328967780) (lf 188423) (lf 188423)) (node (lf 1351817) (lf 8265060178308352278580) (lf 1351817) (lf 1351817)) (node (lf 14027448523) (lf 1130493676490096662) (lf 14027448523) (lf 14027448523)) (lf 3326223)) (node (node (lf 1187857) (lf 7822338305145354944536) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 1053959972763549782) (lf 11879702701) (lf 11879702701)) (node (lf 8191327264458147414166) (lf 1130514570432561222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3342673)) (node (node (lf 10256777031044682629126) (lf 954863187030343708) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1126004372998013082) (lf 112158239916108) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1859683) (lf 8191020978444014092300) (lf 1859683) (lf 1859683)) (lf 100065759780888)) (node (node (lf 1302683) (lf 8633913990591875072044) (lf 1302683) (lf 1302683)) (node (lf 13356277897) (lf 1053965465221365856) (lf 13356277897) (lf 13356277897)) (node (lf 1728691) (lf 7969849220534656024624) (lf 1728691) (lf 1728691)) (lf 102266796335162))) (node (node (node (lf 1138699) (lf 6862891440528599253016) (lf 1138699) (lf 1138699)) (node (lf 129205167055019) (lf 963869283149594676) (lf 129205167055019) (lf 129205167055019)) (node (lf 15101206733) (lf 1130511268944838682) (lf 15101206733) (lf 15101206733)) (lf 3162407)) (node (node (lf 1543675923) (lf 8634040080386325397528) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 12214796388) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509781) (lf 7674476113383164837896) (lf 123709622509781) (lf 123709622509781)) (lf 3375461)) (node (node (lf 1677910025) (lf 918820093944234012) (lf 1677910025) (lf 1677910025)) (node (lf 12819292319) (lf 1008922872280514644) (lf 12819292319) (lf 12819292319)) (node (lf 13208400238163494748198) (lf 7969786150348663422988) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 83571944325144)) (node (node (lf 1286289) (lf 963864884297777196) (lf 1286289) (lf 1286289)) (node (lf 972891882010476680) (lf 137998105485324) (lf 972891882010476680) (lf 972891882010476680)) (lf 16577642678) (lf 954865384644313146))))) (node (node (node (node (node (lf 548869) (lf 1053944576715079738) (lf 548869) (lf 548869)) (node (lf 1008893188419813520) (lf 963864886311043116) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 58829979607107) (lf 138001460928574) (lf 58829979607107) (lf 58829979607107)) (lf 25502318652)) (node (node (lf 1155211) (lf 702645111598841880) (lf 1155211) (lf 1155211)) (node (lf 8633913990596238000266) (lf 98962758123572) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1728595) (lf 1130494776941264932) (lf 1728595) (lf 1728595)) (lf 3326247)) (node (node (lf 12013707411) (lf 83569729552408) (lf 12013707411) (lf 12013707411)) (node (lf 4094074931) (lf 128655075246186) (lf 4094074931) (lf 4094074931)) (node (lf 15101272277) (lf 7674512142180183867400) (lf 15101272277) (lf 15101272277)) (lf 3539301)) (node (node (lf 5972893717) (lf 8634031075386093895708) (lf 5972893717) (lf 5972893717)) (node (lf 17181425840) (lf 116556286427220) (lf 17181425840) (lf 17181425840)) (node (lf 130307900334283) (lf 8191029990041315360788) (lf 130307900334283) (lf 130307900334283)) (lf 810733704162213916))) (node (node (node (lf 1204363) (lf 116557293224020) (lf 1204363) (lf 1204363)) (node (lf 15235113123) (lf 94565517017132) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 1130525561388253192) (lf 44535388921869) (lf 44535388921869)) (lf 3187075)) (node (node (lf 7526974222789667537028) (lf 774702706844860440) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062944631225090188) (lf 98964100399156) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486509076) (lf 1130525563401519142) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3211577)) (node (node (lf 83417800140907063963435012) (lf 1053925883205468184) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802505322663) (lf 102262635184186) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338135) (lf 7231862342004387381256) (lf 6510338135) (lf 6510338135)) (lf 3375481)) (node (node (lf 102815008792731) (lf 1053928082228723740) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235375299) (lf 1008923972329013334) (lf 15235375299) (lf 15235375299)) (node (lf 925743) (lf 7969759134248457289750) (lf 925743) (lf 925743)) (lf 954857688062918700))) (node (node (node (lf 4630814725) (lf 128652189450330) (lf 4630814725) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 7527109350565335220276) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 1130488178797658132) (lf 1695823) (lf 1695823)) (lf 3326217)) (node (node (lf 1695889) (lf 963870386016665624) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 116560447094868) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 1130511271360757822) (lf 52232641372183) (lf 52232641372183)) (lf 3293511)) (node (node (lf 6641530511650192507012) (lf 6862999529118679597084) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 34638576050203) (lf 954875278705459276) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818512) (lf 5682263784414951669772) (lf 193520556818512) (lf 193520556818512)) (lf 3383707)) (node (node (lf 86322065875085) (lf 1008906383632629804) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736546106338197510) (lf 6845923418) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2007251) (lf 7969786163542802956324) (lf 2007251) (lf 2007251)) (lf 963869285632622644))) (node (node (node (lf 1368199) (lf 9329049702) (lf 1368199) (lf 1368199)) (node (lf 32438613270563) (lf 7896161325630509187124) (lf 32438613270563) (lf 32438613270563)) (node (lf 14966972615) (lf 1130512368188047382) (lf 14966972615) (lf 14966972615)) (lf 3227927)) (node (node (lf 5435957257) (lf 7896161310237346398232) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 12214648922) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 1130525565817438282) (lf 1777753) (lf 1777753)) (lf 3359063)) (node (node (lf 118209782161559) (lf 7527109337371195686940) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074925) (lf 963886874530332756) (lf 4094074925) (lf 4094074925)) (node (lf 15772442819) (lf 7674521151578461880332) (lf 15772442819) (lf 15772442819)) (lf 954846693215076376)) (node (node (lf 12819095707) (lf 8265060173910305767468) (lf 12819095707) (lf 12819095707)) (node (lf 14564253833) (lf 123153356210272) (lf 14564253833) (lf 14564253833)) (node (lf 958517) (lf 8191327257303536304202) (lf 958517) (lf 958517)) (lf 117659959124054)))) (node (node (node (node (lf 286739) (lf 112159514984524) (lf 286739) (lf 286739)) (node (lf 3422855203) (lf 94565516918828) (lf 3422855203) (lf 3422855203)) (node (lf 99740291233317385788735498) (lf 1130480481410842632) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2105589)) (node (node (lf 1155085) (lf 6641602569237720039448) (lf 1155085) (lf 1155085)) (node (lf 33538393350187) (lf 98964100300852) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107586579) (lf 1130512369127571492) (lf 6107586579) (lf 6107586579)) (lf 3309867)) (node (node (lf 14161207443) (lf 1008889886126374936) (lf 14161207443) (lf 14161207443)) (node (lf 4094074917) (lf 8633995063081749282874) (lf 4094074917) (lf 4094074917)) (node (lf 50033349713947) (lf 6272568599774962565128) (lf 50033349713947) (lf 50033349713947)) (lf 3391851)) (node (node (lf 14563877015) (lf 963856088875843612) (lf 14563877015) (lf 14563877015)) (node (lf 5033746499) (lf 1053958868554301524) (lf 5033746499) (lf 5033746499)) (node (lf 1126029664987136202) (lf 6493992585651732906004) (lf 1126029664987136202) (lf 1126029664987136202)) (lf 954848892238331932))) (node (node (node (lf 1597587) (lf 1008923973604081750) (lf 1597587) (lf 1597587)) (node (lf 10773132750418740527108) (lf 94566053969964) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1495239061920055308) (lf 1130488178260787212) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3252619)) (node (node (lf 139275) (lf 7822230218754297856024) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 918836590779400250) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 1130512369530224682) (lf 121510330671253) (lf 121510330671253)) (lf 3391803)) (node (node (lf 99516339626131) (lf 819749700650762268) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220161174) (lf 102262635266106) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123710025162959) (lf 7969759126551875895304) (lf 123710025162959) (lf 123710025162959)) (lf 3473785)) (node (node (lf 837756402579759242) (lf 6862999537914772619308) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 55531042086981) (lf 117655798054998) (lf 55531042086981) (lf 55531042086981)) (node (lf 13503521123394619293742) (lf 7674728322658879438870) (lf 13503521123394619293742) (lf 13503521123394619293742)) (lf 94567060521004))) (node (node (node (lf 11074117765) (lf 123154631278688) (lf 11074117765) (lf 11074117765)) (node (lf 11879637157) (lf 8264979113515059462196) (lf 11879637157) (lf 11879637157)) (node (lf 663631) (lf 1130500273425743892) (lf 663631) (lf 663631)) (lf 3260685)) (node (node (lf 1302663) (lf 1053942378564239384) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 1053958873251922004) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 1130522266477199422) (lf 122610110881943) (lf 122610110881943)) (lf 3293515)) (node (node (lf 7822230220957683957892) (lf 810733700873879580) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11584834534455803985946) (lf 963882478497087564) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101321433) (lf 6493920523659648335884) (lf 15101321433) (lf 15101321433)) (lf 9329115143)) (node (node (lf 1302559) (lf 100067101769772) (lf 1302559) (lf 1302559)) (node (lf 13893165251) (lf 128649974825050) (lf 13893165251) (lf 13893165251)) (node (lf 2023635) (lf 8191246172719034187814) (lf 2023635) (lf 2023635)) (lf 98965107032116))) (node (node (node (lf 9739988966106397196292) (lf 128651921129578) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884532267570048622602) (lf 954862083894837300) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396644407632502292496) (lf 1130525562327777302) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3277083)) (node (node (lf 11879456909) (lf 8634031073187070640152) (lf 11879456909) (lf 11879456909)) (node (lf 3959840803) (lf 123157516959840) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769431) (lf 5460866824533992112136) (lf 66526963769431) (lf 66526963769431)) (lf 3490139)) (node (node (lf 7895918115861830975622) (lf 837755299443458076) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228341807) (lf 8634040113371674230868) (lf 4228341807) (lf 4228341807)) (node (lf 1603345245797105732) (lf 8191048000041778364428) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 83572212580376)) (node (node (lf 14966841503) (lf 7896161321232462676012) (lf 14966841503) (lf 14966841503)) (node (lf 1777861) (lf 8053899364) (lf 1777861) (lf 1777861)) (lf 991351) (lf 12214919268)))) (node (node (node (node (lf 1106053) (lf 1008922873824018516) (lf 1106053) (lf 1106053)) (node (lf 3422904355) (lf 8634085127377715462188) (lf 3422904355) (lf 3422904355)) (node (lf 129206509461699) (lf 1130494775062216712) (lf 129206509461699) (lf 129206509461699)) (lf 1941725)) (node (node (lf 81000834017446539126980612) (lf 7822194189957278826520) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068316684945203691532) (lf 1008905280094470196) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14430134467) (lf 1130496976098770982) (lf 14430134467) (lf 14430134467)) (lf 3211569)) (node (node (lf 1220629) (lf 1008889887468552216) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 954865383637680186) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101305045) (lf 7674521149379438624776) (lf 15101305045) (lf 15101305045)) (lf 3408241)) (node (node (lf 1269787) (lf 1008892085283848220) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 117654590013526) (lf 13356277955) (lf 13356277955)) (node (lf 1126029114627145898) (lf 8191246162823429537812) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 85770967498780))) (node (node (node (lf 872488965) (lf 1053959969877868630) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 963870387895713844) (lf 11611185285) (lf 11611185285)) (node (lf 112713566560397) (lf 1130500272888872972) (lf 112713566560397) (lf 112713566560397)) (lf 3318163)) (node (node (lf 647185) (lf 810731502521712664) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 1008908583326974010) (lf 4228243499) (lf 4228243499)) (node (lf 9003002017000365523092) (lf 1130525563669954602) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3350935)) (node (node (lf 117108525703317) (lf 7895981168451274506268) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120606745) (lf 1053944574903140410) (lf 8120606745) (lf 8120606745)) (node (lf 123160269340830) (lf 7969885227341442498568) (lf 123160269340830) (lf 123160269340830)) (lf 3375485)) (node (node (lf 15944730714125) (lf 810742496966901804) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295802051) (lf 1053959968065929302) (lf 14295802051) (lf 14295802051)) (node (lf 974947) (lf 8191291199919214952470) (lf 974947) (lf 974947)) (lf 94567329103916))) (node (node (node (lf 13221798021) (lf 123154362990688) (lf 13221798021) (lf 13221798021)) (node (lf 1368201) (lf 837768494790950964) (lf 1368201) (lf 1368201)) (node (lf 6375989319) (lf 1130517865612050452) (lf 6375989319) (lf 6375989319)) (lf 3244303)) (node (node (lf 1695903) (lf 837753100420202520) (lf 1695903) (lf 1695903)) (node (lf 11216124826914795126800) (lf 1008923976489762902) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135804653068487) (lf 1130517868833275972) (lf 135804653068487) (lf 135804653068487)) (lf 3178833)) (node (node (lf 84023517438318590189256710) (lf 810733702350274588) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 1008918473562914892) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272273) (lf 7453151215494289850380) (lf 15101272273) (lf 15101272273)) (lf 774702708119928856)) (node (node (lf 4228112407) (lf 8264979109117012951084) (lf 4228112407) (lf 4228112407)) (node (lf 14027382981) (lf 128650914381914) (lf 14027382981) (lf 14027382981)) (node (lf 2056371) (lf 7969849217236121141290) (lf 2056371) (lf 2056371)) (lf 98965107179572))) (node (node (node (lf 1122437) (lf 6346382606463792283672) (lf 1122437) (lf 1122437)) (node (lf 102815948431523) (lf 963869282344288308) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448525) (lf 1130496975293464602) (lf 14027448525) (lf 14027448525)) (lf 3490077)) (node (node (lf 1712273) (lf 8265105198911463276568) (lf 1712273) (lf 1712273)) (node (lf 12148170915) (lf 12214648932) (lf 12148170915) (lf 12148170915)) (node (lf 53332287332377) (lf 6493884492663606050824) (lf 53332287332377) (lf 53332287332377)) (lf 3440993)) (node (node (lf 1253401) (lf 918820092736274460) (lf 1253401) (lf 1253401)) (node (lf 12819325103) (lf 1008922871475208276) (lf 12819325103) (lf 12819325103)) (node (lf 7986798663) (lf 7969759128750899150860) (lf 7986798663) (lf 7986798663)) (lf 83572212678680)) (node (node (lf 10537345169) (lf 8634031084182186917932) (lf 10537345169) (lf 10537345169)) (node (lf 14564335753) (lf 128650914381926) (lf 14564335753) (lf 14564335753)) (lf 974935) (lf 128655075401834)))) (node (node (node (node (lf 1597573) (lf 116555078336519) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 1053936877919043628) (lf 12013838499) (lf 12013838499)) (node (lf 1053954476615417994) (lf 1130512367248523272) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 778303)) (node (node (lf 112710479093893) (lf 774702705502683160) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 98963563511860) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 1130512369261789222) (lf 48933972254741) (lf 48933972254741)) (lf 3424565)) (node (node (lf 46731190542357) (lf 83570937593880) (lf 46731190542357) (lf 46731190542357)) (node (lf 134152566636692) (lf 963872582892437562) (lf 134152566636692) (lf 134152566636692)) (node (lf 14832738461) (lf 7969687068957837836296) (lf 14832738461) (lf 14832738461)) (lf 3391859)) (node (node (lf 85231410240267290920763402) (lf 85769960849436) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624729795) (lf 1008923970986836054) (lf 13624729795) (lf 13624729795)) (node (lf 130307833036972) (lf 8191048005539336503318) (lf 130307833036972) (lf 130307833036972)) (lf 810742500255236140))) (node (node (node (lf 1409392645) (lf 123154631229530) (lf 1409392645) (lf 1409392645)) (node (lf 1324083581831888902) (lf 100067638558772) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 8707800064226900869260) (lf 1130514566540247052) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3211529)) (node (node (lf 1187979) (lf 810731503863889944) (lf 1187979) (lf 1187979)) (node (lf 516143) (lf 112162400682060) (lf 516143) (lf 516143)) (node (lf 52232775721031) (lf 1130514568956166192) (lf 52232775721031) (lf 52232775721031)) (lf 3162439)) (node (node (lf 99516339626117) (lf 8633850931400998748188) (lf 99516339626117) (lf 99516339626117)) (node (lf 1531963) (lf 8265096220299510841420) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 8191264170624869285896) (lf 1843297) (lf 1843297)) (lf 3473789)) (node (node (lf 1279055281468375052) (lf 8633886968994110799916) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 117111747289221) (lf 123152148201562) (lf 117111747289221) (lf 117111747289221)) (node (lf 679987) (lf 8191291202118238208026) (lf 679987) (lf 679987)) (lf 837768496066019380))) (node (node (node (lf 319495) (lf 9060614244) (lf 319495) (lf 319495)) (node (lf 1450121) (lf 918833286741590068) (lf 1450121) (lf 1450121)) (node (lf 14027448519) (lf 1130494776001740822) (lf 14027448519) (lf 14027448519)) (lf 3178773)) (node (node (lf 1140957193) (lf 918817893578801176) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 117659958902870) (lf 11879702701) (lf 11879702701)) (node (lf 9076798002144061571222) (lf 1130517868967493702) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391829)) (node (node (lf 100615582834835) (lf 1008906382558887964) (lf 100615582834835) (lf 100615582834835)) (node (lf 1126002723126591642) (lf 1053954470105104460) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6913040483) (lf 6051207673089068548108) (lf 6913040483) (lf 6913040483)) (lf 100065759813656)) (node (node (lf 1302679) (lf 837764096207568940) (lf 1302679) (lf 1302679)) (node (lf 14564335815) (lf 123152819322976) (lf 14564335815) (lf 14564335815)) (node (lf 9224480056518695862450) (lf 8191327243009885143088) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 112162400985164))) (node (node (node (lf 106507) (lf 7526974227183351070744) (lf 106507) (lf 106507)) (node (lf 129205167022243) (lf 8634040095779488186420) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027432081) (lf 1130512368456482842) (lf 14027432081) (lf 14027432081)) (lf 3211559)) (node (node (lf 1812111379) (lf 963853890657894424) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 128655075131494) (lf 12282388627) (lf 12282388627)) (node (lf 14564384981) (lf 8190984947447971807240) (lf 14564384981) (lf 14564384981)) (lf 3391845)) (node (node (lf 48929945346057) (lf 7896161312436369653788) (lf 48929945346057) (lf 48929945346057)) (node (lf 860289795624386718) (lf 1008922872817385556) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1925227) (lf 7969849200743446724620) (lf 1925227) (lf 1925227)) (lf 83572212760600)) (node (node (lf 1843357) (lf 8265105209906579554348) (lf 1843357) (lf 1843357)) (node (lf 1663051) (lf 137999045009434) (lf 1663051) (lf 1663051)) (lf 8121147481) (lf 963872583899070522))))))
set_option maxRecDepth 524288 in
private def p29518 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26fc7468ecf1dae073c1bf8325007e30dc6318eb303b23a0c0e08cc503f207fc6278e070a7205ec6608465197e11042c1842711c500fe0e780b30572020c0338ed905221ecc16986950d2e189c31586890c96324c70380f71d3a036c74181c108ba06d40498005007e09b42c18c549927073c76d85b118d607441298c8319263a0c0da8ec29db7180c51385a914553b660e78603185a07440ec8c2f18863a0c0e08e0703f230ac620817b0b62248c2d489269daf3b3c15c8083137e3a3473082cb00ce18140f0837f064a3b5c76c8c2d1db60a346188251181e3b34227845b1882381c6214edb985a017415c80830c0617542e587b31d8e310470380f71886036c22e845f187e30f42728583098e280a76cc2910012111c227845b0f66036c07b82050a7233aa3d9c6030f6616a43d84ed78572020c61b8c631db2381c660844f1dad3b6663182b90106331422d8ed79daa095c60d4ed580ba00dc06f8ed382fa3a92004c083052203840044ed19c5a3382767c9bf1d1a39846548c351da2038403f82b3059618140f08ecf06fe0c9463080091d9a0a5460c825119113b464df8e8d1cc230d465482cb0c1a182c30281cf06fe0c946308eb103b23a0c0e08cb703f207fc6268e070a7205ec65984650b621104658842711c93b3e227845b1966381c65b4ecd80ba03940be8ecb817a194c32b86270c5e18f43338ec980da000c0aa4ec781d2113c7504ec585b202f2761c0e100823b0604982d31d7f192c75ec7350d2d3aee0468eb988ba036a757ceaf01793ade39286669d6b199c39286569d5f1964754ce2502a926fe12989be9d4302f42d882d98cb60b6434dc6370d353a7674e8c8503b2316a74ec1d103aa31ba73cc007078d0026159860305a6396434a800900ba01843138c6118ce1a24716826d0b0631a2624c081010631da608c0e901ca308a4dfc2cb010e3a74033860b0c0a175c2e182a31d4207841bf8325063603b406d8e951d5a39e462489bf0626175c2ea8115189e311462382b303a230424dfc603137e16a44de4c118102111c02e81011cb203a40728ea9010e17542e98c1118ae012422e845f0152387c21c83a8989331c47578c489cf339e47578eb1051a3ace63c81d118c53ac663b81d118c13abe62e81d118e139e630582a31d5a175c2e1831b1d5e39e46388c4981023122757cc791916318c62781011d513ab604381c91ca53aa602e831302f60ce40aa8ea70d4939e6043828d18ee318402e81011d52029401a804d0092313473c8c189d53180c0e481f9189a0c4c0bd88bb0b4622f2624c4470c160a8c04385d70baa322c62e8c71191201740808ea90152029421181c9022a312470f817b071210440aa8c910cca160c3158eab8d9a102a754c05d006a01340248c49182a39e60bd8e789d4f1ccc3314ea580da3a8e05e8e559caa18f2337c7150cdd3a86165860504923a7e0f0837e9d3b1814301822305113a6e157805f1cb13a6614582d29ce739cc33e4e9783a2055274ac1c31d053a4e34a82d29d231ccc33e4e8f8e6a19b2746c60b0c0a180c15282a901160b24745c21d05113a2639986be9d0f112c03081d5017a194c32b86270c5e1b5c361846f0a460f12742c0bd0cda1cd432a4e69817a39a432d4e838c0a3a0604481ae9ca3175c2e5806500ce0cc47284e7f83ce393273ec10302d939ee33487150d0539e60728e7782aa01b473ac6631ce71ccc31e4e7187c6136a737c7470e393986302860301163982736c433083939ae33582111cd308fc733c6370d09399616583308e1f1cec3874e638d0a02f431b865a9cb7181472d4e6185920a1272fc0891cb53976108823e9cb7042c0d94e5985a602f472bc6951cab1ccc3294e53809a0292728c605019e03441bf4e4f8c0a030c38cc0c506fd18ee31d87189c9b1814725c089036539262eb85cb0661391e2f483bb0a3612c2722c1670661390e0cd81b89c8317bc310469d8e761a7271fc1351c7b17ac179831c8d3f17a424885010a3a04dc25942218c0e088434f47218e42170233ac6750dc31cb43704e3b8e8e1ba2373c7470dcd38e6396869e9c6f00b4017856a9c6b0b2414046bb858e0a0a312c3b3002a1aec39986249c67150c395872d0ded38c61ad835f01160874164828289ab136426a81149c5f184c28b820703c20e1a271c39f09c538b60468463073e1082715c5eb063538a633e87330d290d7e302835e8d671ccc3594e27818e035c10346c58d8a389638a86689c470bd418d4e2183c614e270fc0cd01a600ca70ec5e30aea386e303870104431cb439e421f843e08842ef4e198a3211026cec5cd0bb2137a6cbc4611c2d361e6ce8d870986365a70bc1e30a69385629285469c27381c7044e1182060522707c5190889383635f8e0b8e661b5a271c08d08c6106a26ec4e30b9e13722acc5590aaa1862704cc210a1a309a2a5c1e3040e188c2a586189c0b0f5c26e4537811a0e6470245338a6e035c2994e0783c6154423085389c0b10c422e841a9c07100c700c5111bff181c3748dfd8e8e1cda6fdc223050137e639486ff8e761bfa348c6070d221c6c39f45c78baa171c2ce85190c31120e23d848301b537de3938df58e8e1d126f9c113035937c66f88b7d09d62e926f8c4ef09ea2dc26f7c493092a00ca6f6c223058e09326f5c523091a1442300c5e10c01) (q (ReplayFast.packedGroup 6 0x2c47468e6105b230d464b8caf01c211641f68c1907f232cc2d88bf487db00dc1f88071048218f400986270d7e0f1a16cc1eb11c602c4746803f015e0acc30182d907da26fc31b8291144a168c51346378d2e30cc61e8c0f07ce11641f843ed81ca03846078e0707d90b6616c80e901c23102058c03f03d6238c05780b1053a3124767863718220b6231bc6370c67117431946378566180c76c863701ca304c6108e130b062f3a76cc45508b2337231bc6970c0a180c31b8c9f18fe33741f385830d022cc45e7862f033a39b231bced907ce1a141f8863718421b1c2064ed98c0a180c6398ca10b060e3c5988bcf078e067431cc6c9017a18e432e43f18cfa1a1431386370c7a1b1c1f84ecf807e0a74043869703d6238c05782b3192e32bc60c845901ca396c0788ecf01b218cc658838f078e1afc36386270c6e18f43428071000a0902767c1eb11c631dc624806501b611841228cb71d671a040ea8e798c5e39b632b80bc853b021c302860305920a1414e82609cb730441598605189231dc6578cb3183211642d88bd11666067466cc0bd0ca6195c313862f0c7a1b0c1f8ce7900e102c6043803f03d6238c05780eb00f602c44df83f907e22fd266bc0bd078e195c65dc7250d852fd603d89230bae170c12e831b17f20cdc55243f18d2e07ac03282b30c0a180c2ea85cb0b62337c659845905920fec1f8828909b600b40b749bf87f20b623d9c6850de21b1a16cc0830d2e0acc1eb82d907ce19f434086270c5e1a5432b87b30b62337c6418ceb08b2075405e47b38c0a180c5fa8b3304d20b5a16cc083056618143018ca318e6329c22785b103aa2fd459980bd04d20b6234bc05f00c2327a1ebc0830566181430183d7089e16c45fa8bd1166609a416b86950c4e194c33e80bd07ce067463943d79946337c1f384590f6502c60758087007e07ac05782b3016202dc07483d70d2e0fe46518cdf07ce1ece34286370d8e0f1c1e5838f0976338c232853c8d2f381c1f8c1eb00ca32cc6518cdf0592036c232824519c61a141c786370d8e0f1a1ebc0e90162021c15986050c060fb41f883d707f232cc65182c907ef0904104828887db03a41f683f187f233aa1f6c0e901620acc1eb83e707f2328a1f3c21104810f5e07480b701621a1431b86c707ae0fe466f43d7878e0f2c1c584bf07ae0fb41fb8cd887af335c1f88ce8815f00fc64c805f057a3b3c1eb80870f660f9c76e8ca9042202bc1fc8cc10d2e33144df82410d0a18dc36383e9197a0f1c1e5838b097e32ec1f88cc2937f15ec1f48cbc8d2f07ac15e86970d8e18dc34289be8d2f3b3c02f869708ce119465e8cbf0af610361c783c6815f32640f58edd195208444718c7901ba02bc15e805f1836039c6608e0704c23314027840d0c5619fc120857b07c232f2206c0871d9e1a2c3668e5b0c6632fc2c1850d04da10341458423015118ce04386031cd90f9e3d980b307ae00fc64c82bd00be318c0f08edd195208441f38c1b1d2a31e411f81010d0618cc334817d02a90f9e01f8c9907ae078476e8ca90422318c3d980b3057a017c30285d70b960cc41bf8e95047e036463c8683020218cc334815502ba060425d8cc30a7a0f9c66284c7197927ae1c784c707991ece1eb80871d9e00fc64c82bd00be1ecc0e781e718f202044f547b387ae021c01f8c991db23b746548edf01b23b843d98eb29dc3084415e805f0c06238c63c8ee1048215ec65e8e2d197e160c6498cc51dcb1434771c5a517a93b864718c791d9e0af402f86810d0a18bc31b86570d8e02f40ea8cc51c0e1a5c6604edf807e32641eb8edd195208440438ed91d9e0af402f86050c06175c2e5837f1ca203b4198823f01b6238c3408c790c5e195c05e81d5198a119c2328cbd197e15ec2c18b31033a2f3a76ec0871d9e326415e805f0c0a180c1648285053a0a241048261047e1a1431b83f307d21b1c65d8cbd07163b6e2bd83c69db318143018081010631e46548e4d05923b5e01682889d673b3c15e805f13d702f432b862f0d0226fe02f86050c0608fc72e820919520b2414447b39d2a3aca1ebcecf007e326415e805f0c0a3a3461b8e6100fe32a44df83d713d6078405e837f01b21ecc6318eb303b23a0c6628e7183fe14e23d9c211057a017c4718e7118f232f40ea857b198a090470387b3198139c64718c7903aa3314649c4d90a7927ae15e805f0cae18bc3408e5c87af26fc7468e61195230dc01f8c9901c6037c6608c1b04ba30dc645829307ae32f42bd89ca87af30dc306860b0c0638b41eb8cbf1976110c2c1842913d526fe01f81e1137e330464c8e8d1cc232a410882bd00be08fc340862f0cae19fc31586cd0bae172c6498e7106613b3e301845508b23b0e65f8e2d197939c64718c7900ca3a347308ca9186e01fc2ea85cb1c0e03dc662845b017a037c60d818d1cb60dec06d802707ee39c40b74e5b88b6117422f8cbf197a39262c1838f0a1a103a649ce4911c631e40ea8e07198926fe64c8e8d1cc232a410882bd00be08fc340862f0cae30dc03f80e3089e02f40e78e4911c631e40ea87b31989238e0448e5a8f67017c03f844f057a1a04317865701c602f40e786850c6e1b1c33f862b0d9a1a5c2328467197e32f42c18427071e102a34bc44f00be14f425d84d9197a15ec1e5403f8c1a182c30286030596) (ReplayFast.packedGroup 6 0x328c31385b11d35045631780b1015e00fc2eb85cb0662099c06c82c9022a180c716829d195e15ec16ac5a316010a7602f82b30c0a397433e86270d2a2fd407480e1086615ec55c85a304d20b5208ac03f0162099c16480cb0b96175c19881e11c9e394402f862f0a5a02bc159860b0ba60a74108823f0cfa189c34a8bf501ca03846108c3f04ba0a8c114811497eb0acc2d182da960b1d1c356471381ae0dfa14ec29d196118be01f80b10b96175c1988bf48867180c0468e2d083a30f42198cde8af309b434486271d2514b62bc8455016202bc01f86030bae172c1988e4f03c2099c06580d9059218bc63085830a5a00246168e9518b61c4c145828d18ba013c05281ff0a7231bc2868ae88e27160c04282b31d9e1c4a296c0b1007e099c164862f18c2160c06c81e1015e180c5828e831d2a07fc7468c2d0a720a44637852d14192c1605980b1007e099c164862f18c2160c2bc8455010a02bc1598c5b1d3a381c6048c6a8c5f00fc0588267059203640f085cb0bae0cc405786030c5e07440ec8e711d623a742c18e07190616c45824e718c063934741810503fe07e429c8cb718b2160c709c17b119d30462608b98981316c4759462f807e02c413382c90b96175c19881e10af2017c22a83ff010a02bc15986031d9a302460c8583001239745748c0f0d023a543178c130cae384c60880bc9813099c16480cb0b96175c19881e11c9e39441ff860b0ba609741518229022a097404282b307f22fd42c18c89186a32cc14a8ec6822b175c2ea85d31d2a012475680a9022a00cc1da83e907512fd63018b050b4a2bfa2bcc455010a02c405782b3007e175c2e58c5f053a325c2c183311c9e078413380d90af216bc5fa825d182d2fd602e80e502fa02f472c8ed50ca60a2c61986271d5a18f46258bd5807201b22d7c1d103b231cc6538e711d0515e664b860b0c060a8c643828d13990a7616482678c0a175c2e581e106620dfa058c0af007e183430586050c06175c2ea85cb0b8601940f580b104ce022c164828505120a742d78e8d003a00b411880eb1c56036c0c683f907e60fec0b784b109b60534232843b0a522f542bd8c87194632742bc8c4a97ab323c66f8cd318a615e62d884250626298a294cca10af63372133c0b103d6238c01f8c4917ea15e45db8529194216a4133486d9d7e025a133c03f015e0b5c2d2826685af03a40708ca30c6630ca133c03f0c0638b464f84590d2e02bc159826705ae1a543138c0917a9099e3018e2d0d2e18145ea8b3704ce3aaa294c03f03d6238c0588579176e2fd462480af0566180c02f8ee31c5a324c2948ce7051a116c0ea8c9104ba3084072886c9dc715ec10880af0566337477185a904da1a24313869505aa0b4c2d880e119be18cc61e4ee38af602bc159828d0522323c61e825d0c66337c608844f0b6216a4759c21100be180c5ea8eab9dd2189c74dc69505b52ede3018c73190215ec7168c7e8af32fd40f588e3016202bc01f860d0c12180c2c1857918e615ec63f8c93190a3a6c1f08bd50a5614945db8be909a2156a74dc5b107c2320a2bccbf503d602c4057803f06da15e44718c490b063a6c6538c93193e15dc34b8c030b0611541598ee31dca0a3c7598c098ca61a24136826f041a067464380bd04ba039460b457997ea07ac4718c49016202bc1b685790af63aac767828f1dca30246498c0c9bfb17043038dfd0e393ba63298689017a06741384ee59dca1882773c5e11c823b963038dfd0e893b8e3018ee29dc339046fa86fc9dbf337c6498cea9d9f08442c182b304da1a24759c6270d2a169416a4e6f8b8239bc37e4eab81622fd42c18e9b8c063b925fac1eb11c6312405880af056600fc3018c9718ee017c2bd8caf1c5a324c5fa8cb1196e11540ea886d817a194c31386950b4a0b6a168c04f014902c60f588e3015e0acc01f8603016238b464982d10b5e325c65b8c771962116c0f58c93196e0754042805f10da02f45fac0e901ca32cc1f18c1890db017c421c6570c5e1a0412245af87d20a72168c1eb0162324c47180af056600fc16885290b061c4c63985af194d1c4e041805f04220f9c136867f0c571cd434545af807e02bc05881eb05a214a42c186030a1a2f3a294c08303d6324c3018e2d11c632046508ce703aa116c74d80e901ca338c1f18c2085a3020c64986031c5a238c159828b051a0a442d785b105a214a46408ca119ce075402f83e708b6398a294c60308aa160c315852900be3b3c421452988aa160c315808317ea14a4317868107ce0f846514529810e180c32b80bd03aa14a42968c7119062f0402780f103fe0292315c083188632546538ceb010e013c02f80f101520f9c21184390cfe336c315838d1d5516be64988e305663acc22a85830b5e1c4c317868110da329c76ec05f07cd21b6301886d17aa0f9c767c50d18e53ace148828d0516020c64986031c5a238c1598c3f190232846488ce700be0f9c027845b03aa19fc340862b0c5e19b432b8713017a16bc07482691d66338a649c46719253ace04386031c5a238c64080f108be029464981b519ce07540cf80ff1d5a31525fac083186630bc6218eb307cd289e32987330c910a76302860301160b24142829d1d1926fe0438049014918de30286030b462cc216cc60517a22ccc0cd89a2816300fc34b80af0566))) (q (q (ReplayFast.packedGroup 6 0x77462481cf00b602f432c87150d6a187c7758ed5196d3c0e301845b08b2078c7354f019c5a339a771c1cf1dc6180c6658e2d1992131c0574eff99a207b46324efb8ca602f2320c6410e4a1a6416d4ef58c66332a03ac05b00e93bc675f82b119553ba610883949caf02f472b82da9dc7180c229845719963b467168cc89cff0af415f8c9a9cd73b446734e63817a322e32987330c7a01c2644c5831646186e207834306920e4e30d83928cb7160c591426783be099a1cace630481099e32d81e318de035430f826718c90e4e1c983951bf92b8e37886850481196e2eb85cb02a63b8c32d836d066a3bd47788efb01be078c15d81cf01aa016c5718cc5188605f47568e7f1cd632da571c10105760354064805b0c061814774834715c608fc104820b0512322c6448c351dfb07c414f4ae3839e1a14378866b02ba149c29581f515c53bee15d81cf1df305f473b4ef19dc6196c0a985d70b960db419a8ef500b6039430f81e301020aec30186051df232dc1a38ef115753be60e780d701aa0324301860505120a14018828b0842396422a8ce69deb0774779c61f1dd53ba63028ee91569196e0ee8ef518f63b8c0a985d70b960cd406a81e30cb63bca77bc58319553bd606a815304cd1c7e39d871f0b81196e0d781010102073c02d8603057a08fc34286f10cb619ac73f815d02fe131c6678cc91c5a332c229850d017a039c2938ccd0aae2b8a779c26719a13bc60e785a9048a1a14378865b0b5602f2777c211068e3bb6145826a9dd7078c6424ee98a42054c2e586050baa14942958ab71566140c26f4ee383c6329c06a815304ce187c64d406d80b601b276ac34706e53b3e16b86989d473a8c03a41af81aa03243018605041208440d74ec9897614fc299406d807601b2763c05b00dd3afe15b82ad19713ace2c18ce69d63016c01e806e9d17035c064805b0c0632447168421191e0e2426383c49cef016c74586f10d0a08fc00780051ced3a2e02d86450cd63b22347c6f10d1d322e3018605191632a40458e8a8533087414c46c98d6e1b22756c0870c06181414d82849d57289c05e4ea981162ffa14cc6030c0a022c14c82869d370b5c3264e7f8202055272ac34704d5393e24685230a25384e041826a830b06140bf8c44988f0b041444bff8c0618145ff46af8e761aba328c6c3078d0b4634786f10ca10a7e04380ef053e0b425ffc223058e0a2231ac68f002a1bc431a4a258c3e31ba4dfc6070e521cec39c472b9caa01ba375c7490dd31cec37546df8e5a1caa367c65b01791ab663d81b118c90d3e39d86de835f0a246554127869e19841a78127035e394463c41af9d26182c3018605011206c472781e71cfe06bc01682891d2a07e472882a51146318c0bd8c4e869f049c30182e31456169451241278c06181409381c7966e169459841278bae172c0e3812703620d3c19882ef84aa0022093c1270d5a1d1c39b836305dd170e2fb85270c410bbe5ff8606838f0bbc0e38c7a8873115466542f18112180c30282f0869f181474981e706fd0bc61438285005a035472642ef85e20db414585d70b961824301860505de02240d8832f070e077417081b3035e0a1408281f918c2384c62642ef8516180c3028c77069e022c1048286824f0d8c093836d05e20d4417782ed069e06c404485c30bae172c3018605065e290418e81dd020a06ca1a7c28b0c06181463b808b050e0a1400e8031043a088c06280d905560b042108c7118e631e4640829500be08fc0428455185e1a1405486f10846196c367840b071a31f421c8c8301d20dc405e42f186da0d3c178431b807a01c2178c2f106351986304838686370a2c2e185d70b9631c4146829318f230bc18d866104aa0cb2330c60314820c4c330434f86da071e1b181c705e31824132c25b070d071e0d880890c1a170c2eb85cb0c0618142ea832f0636290457485e703ba06cc0d7810503fe2bc429286070e6e1ce43a3873b0dd21bd428985450916139c2598ace824f0d8c1a6834f05e20bb41328127038e238e1c080088cc339c462341c7851631ec60e81c7187203ac0e189be838f0a4c1488c8d04b232e2093c6051d3631ec04481b118ca07740d98e95020a30e462880df02f2049a0d8c1e511c5049e74e805b051601b431e863f0e661cd433e86611cba326c0938c3905260a44646824f1971049e0448605038e314409381b5035e06c4061801b0149071e0448605038d3a760448605006e00e461c8c51038f04140e381b09d373a6c1c0828b18f20a441468c2f18e2013c04385c30bae180c0768e71014a311c18e81f9030622ea74dc5c30bae180c302808903ce393c47181af1ca20c741c081f9189e318c0bd88ba9d270b140044e7181da3ab23a2c7470e8a3902704cc770b063202609ce091825394e00280709ca30b3c0044e4f820a39fa604c0c30192394a2d6cea900be196434180bd0b5a091a344c7330d112fd63018cb11c5a32ba5eac603083a10cc2118037012918be108857b048d189e02f8e5d048a15ec65745d38e4a1a022d7cc61189a3064296c17902a90b5e3928640822b017c5ea40b18b063282057c05d017a3ad40ae4009807e02bc058852d022a0024650429d8976131c29e8ca68013180c7168c9f08b2317c02e82d70566078413380d9059216bc64b8009010630cc05e86330ca6) (ReplayFast.packedGroup 6 0x189a77ecc370c6633021c9c08d0346180c30280dd01ca037c07383930512008c06d845d19823ab46204ef5806e025a749cc33187a3a1e2bd86b4869314341a4861f1d250d26286834919620ae422d81d50102016c77a80bd01ca32fc1c08e869deb14341a48cb10572195c39286810c3e332c72982ef19410d26286845b03aa02041a480e501be32fc7568c3e9d273a4c6654e878c3e332a1a4c05b0c0618140458bff0512328410e82bd0691394e02d8e5c9c530b6c7148e5c881b112402d840c992b016c1e3426780b6180c3028bff0512329c10e82bb04ce3252724c05b08ae39e43284c3781ca037c61b465180b61942645c50d03aa020402d839317ea037c01b84571cc5317605e86530e661b5c2384c11878a01bc25d817702dd196e02d8e528863009406d43df8102039c74343499922099e05e803b1915068e0ee81a301be039c1338c2f190618cc78642678346039c06f80d70c0618140f081e3069210cc218826707be334467383470cb50f7e13384310346037c07380d7069210cc0f086030c0a0f7c591861f18b90f7e13380d70346039c1a4843101be10cc0f181e103be172c30185d5068e3194665858307be137c6088cce87bf07840d180e70692099c1a38ccd07be3322133c26703c607845cccea91e1d10c60d180df01ce035c1a4843303c6078466d8f030692078c13381a301be039c7548cc703c2336c1a381df0862180c302850d0b0633845cc8ced02fe07cc46c4b998346039c0f183df19d50d260f181e103be068c07380df04ce3aa4301860506923c3c5cc83471646160c7248f02973317542e583c309ca180c6688c65199a30e4263863318ba2e621a4c1e303c2068c07380df01ca186c7248f030a1a0d246624e498c3e18d6621863319d50d261338ea90346037c07381e30726078430d834703be10c408080b503ba31241c7850d1886160c1a48efd1929186e6688ccd1872143477a44319dfe30b43198c6a872732dc61a8cb30a1a18cc658434980b600ec106863504e1068e0ee86030862068c63f8e2d1e19068e21881dd04ce3aa462481cf00b63c140ef81e103c63a2c72480bd0caa1cd4336868b0d9a0d240d081a30c350d263018f151c5a3c3c7898101034a0d941a38349180e334466583931e113c566338caf199204041a381a4834706840d18101068e3192789cc6518d2101c7844eb38c3e3aca787ccad19553c1e32e80bc9e0b10c40ee82671d5231240e7805b0c06077c0f081e319b63a2c6638e49068e02f432a87350cda1a2c7768e2d1dfe3c14080819e9e0b3034781c61f19cd30361a385830a1a143c1378271181a18741b58f0e9dff31bc2868c689ddb187c6704e8b85723aa415f8caa988b0afc6224e498c06116c67084551e01336e3018cc919a238b42868cca998f2fd42868cb6886307741338ea91892073c02d8459086231dc78f82b9017931762c18cca987716a4590461b82023182218cc3b08620f0c1338ea90b96180c2ea81e103c63bac655861b18ca13942638ccb0b0614345cc4c45857232aa61dc43108b207741338ea91892073c02d815303d63bfc65582b9017a195439a86cd0c363924665461b83ba099c7548c4908b2073c02d843119560ae405e80d70192180c2108f030732331a218c4590c3607741338ea91892073c02d82bf017a195439a866d0d163c7c0ef81e3144a10c461d819f195a003c07f810104d63114145824f1ce231741498c2c9877099c754834719b528966248c3b034a04045124c3b868e32b2218c1b503ba099c7548c4908b2073c02d82bf017a3c7c0f181df0862195c39286c30caa1cd4345866d0c36066c6568c3b049e3bb4782828b04d63a2c1068c5c9e0b035c06180c90c1a182c30180a50156007c028842108753bb630f8f069877073c13381dd1d52312430d8459057e016c05e8f1f03be078c6568f050862195c39286c30caa1cd434580d7019218343058603049e3c8478a8eed1e2e3a2c1458c0918763c4c2204e8b83ba099c7548c4904d609bc1068c950b063a2a790c03703ba099c7548c4908b2073c02d82bf1cc53c7e0ee80d70192180c78684211e060e6463e4f1d8846107278dc17900dd3c660bc81569ddb31846168c5d181208347764f1781ae030c0648603083a029c61f850d18853c561338ea9057e11640ee8c49039e01540268f0518753c4e1cc84209e2300ec0384f0580b63c12783cc6f18b2310c08081b7033d10c62188f0d03ba099c7548c4908b2073c02d82bf017a195439a868b0cda3c1c1a3861f03be078c6378c0d19ce04042c1819f034a09c4137836b0a1e1874787c219042e37f2786c2671d520774785ce09024d3c262c1840e9e0f099c7548cdb83c632b630f8cb6886311640ee82671d5231240e780d70192016c301841d0862336c65682bf1e0b3c0c05e4cdb8c3e336a781c6530e6618f402d831a99b707741338ea9189211640e7805b056e02f432987330c7a078c18d8cda9dd7078c0f08cd09dab0b5c36d461b84ce186c76a803f19713b8e1b58dfc880f0adc1a380110026069420382709dab186c0f18cd98c3e331235ac05b19b1186e0ee82671d5231240e7805b007e3bc435a81e318f6301c6558cd103be3b5463280bd0202195477187350b06143433686cd0c36069235ac6b51dab115478146b583c6099c01f8ea91de2)) (q (ReplayFast.packedGroup 6 0x20430186050d2a02347168465083a1084211803107322ffc6528289050e0b041458459197a334c227803d086621b46484ca5811a180c23281a30a7210741ff8bf5089611f46594bff8346119429e84bb011a180c2108389006238b41b6805b0c0a32945ff82891cfe0b0405e86570e4a1b0c65a8ce1193d32d602d83c4994b1194046860308420e241ff805b17ea1ad436187250cae0afc05e469585b21a5422784551863381c6714695857e074c16c80810346016c05e86530cae1ccc39286d70d86199c34a8ea9196230c46578c9308ce318429e8101097613340ab817f196930c6754805b071e1ad42308255196632a42d884751d920f1235ac1a300b630c234ac2bf03a60b641ef82ef0d6a0b640e982bf0102016c05e86570e4a199c34a8c878346016c64f8c9308ce317c29e8101097613340ab817f19491a5604582bf00b602f432b87250cce194c39986950346180c3028c8701b214f425d8ce1192613346618cdb1d320a1a66dc6570e4a1a0402d8cda9987016c6618c6302fe056a670c08b0cae1c9434086530e661a5415f805b0c06181465e8c9105160a1c66dc209047d324615f82d2990f022c0d1860b0c06181414282890516008c10e82a9190e119c647c0ed01b5321e32987330d2a0afc1698cbc8d6b0afc04081d300b602f432b87250d020f0c18d8ca10a52091218dc08100b602f432b87250d86068c1c7831b0d6a0364618c53d09760f1235ac08b0ca61ccc31e805b0c061814144821d1e22321a18dc38f0116016c05e86570e4a1b0c0d186030c0a15ec1e684bb0a7a0364144820907290bbe045808100b602f416c81a30c06181416082990c360a14144828b0046082417786350636337231ac467080303d406d431b8caa1cd431486530e661924040805b191e30f401d831a85df020402d80bd0caa1cd431486530e661924200803b09023284619838f05dd120602d84808803195439a86290ca61ccc324808100b63244618838f006e0bbe177809287bf0afc04081d300b602f432b87250d86068c6588c97080232bc649846707be3182200c1a300b60e3c2bd83cd081a12ec65984610a790f7e29e8101097602ba1c9c2b1057632621a4c101015d0b6616c834907260f7c20044818af60e521efc4810102074c1a383de8903037c073863487bf0ae43018e2d19c21164046805b017a194c399864907be331435a8cc719d618cc22e84811885331e30186050b6216a459b43df8c0638b467084590572016c05e86570e4a1a0412a82b919c2016c3178ca687270b6430183491c5a338422c808d010232dc5ff8ca7057a15ec1c983df19a2074c663439385b232dc1a480e507260b046624cc78c0638b435a8ce086930b64673834901ca037c6628c430702334430d8cb70b060d1c3018605181b30342d28b36981b180c3028b308cfb329c301860519c2189e2bd8b308c370b04756434985b2339c1a4840191c633421efc05b0c0618140458bff05923984653828905160af4104823f0cfa1ccc34a82d3070233121a4c2d908aa020402d81d3057e02f432a87350cda1a2c1a48ea9196e160c1a38c0d04e2003c0cf434985b2115404081d300b60afc05e86550e6a1a2c6538349196e160c1a3821104e10d2616c8ca708aa02040e9805b057e02f41a48cc507be16c4675840107c233822c0c5811bf9100622a808103a60afc05e86570e4a1a042bd824487bf0afc72b43498116195439a86290ca61ccc32482d90102016c301860505823ab4142828918860a2c104803706373bd4049840105df066400a42d98636187c16c80df01ce0bbc30d42d985b20d2418d861f0572023422d81d50102016c30180bd0ca6195c39987250c921b5c3618cc7007e32e466d83df199a189c30d448185221202663c45b0102075416c83490636187c15c805b017a195c39286c30ca61ccc36b81a3058610c47498c9d87023332328c47f01b5189e148845d09033c7477a431b8692120430f831b01ca037c073861b058a3bf218dc3490902187c046860301b210841cc8389055638b422d81d50102016c05e86530cae1ccc392863d0d86189c1628eff1c9215ec18d8c9c8c4f016c66d8edb193512061a4861f0902039406f80e70c360e0477e448185b2187c15c8603069238b422d81d50102016c05e86530cae1ccc39286d7198e3bfc34086c3011a068c301852507be189c22e841d084200941c480db0ca212042d485a517d13bfe0048cc8998f116c04081d505b2187c15c805b017a195c39286810d86194c39986d70c060d2471681a30862331c749c6031c5a0f7c73cc3811991331e3138cde99170e0464d4431811a180c21846278572016c3178ca288e70e6407784448863117407c843108410f7e02d808d0c0614ac29283c508de0e24211841e85b3187c16c8ea905de32aa16cc61f08b6075404083df05b20aac16482c119b6326c65c857b01ca1ad216cc3df06920234301860507260a1416c82b3057a0b8c64c42d98c06023430282890062107c211842108ba0a141458e2d08b60754040805b017a194c39986490dae3bd474980a30a4a189c16c8473194615ec66f46278c06168c2d28637033626821efc603069238b422d81d50102016c64b82bd07be0e4c73c862687bf325c15e8cc70692023430180d9083a1084211838907be322a313c681057a) (ReplayFast.packedGroup 6 0x34c2eb85cb065a05ca0ccc32d02e900fe16c8199007e0394073831b0702101a01fc217038e00fc3264217842e00240e3c1c705b2066435a4217842e06643018cc90b4e38b421c464d85b2066418d81c78332193422786d9007e32e415981c68db30e04326844f1d16071a32ec50309c1193622788e30b4d192636b84748b4f39fc0e344199992324c2668c65199e04040e8817f05df02f475a8156838f085c16c81a3038e14f40cc808100b6332464984cd18ca333c0e8817f1d45085e177821703320b64004831a87af11f420e431b9c0e3332177c21705b2068c0e385390a7e14f425d81990102016c22582ef1d5200fc6558cb9057216c423a86db0dba1c9435b86c30cba0f2c05e819d198d0bbe225821705b2068c0e385390a7e14f425d808100b6192418d819d017a0bbc1eb431b8c9a106210bc2d90332085c35a426b864a0dfa10bc21703460b640e3853904d6066418d805b038e0b640d1853d097614e429f8217089602043018605071e0f1435f86c30e661c9436b865708ea11bc20185a7017a067440380f50cb5085e0cc82d9042e1ad67038c9c868711641e181a30a7a12ec02d83430d2b0e241c786370a520f2a31bc6030aef0234210434388b21ad210bc199042e15ec645421780b6071c16c81a30a7a12ec29c853f0332085c1eb845901020d0c20cc4590c6e0f2c706847487af11641e186030ca6195c39987250dae1b0c23783c50796108c1c484190a51085e0cc81c708b20b640d185390a7e14f425d808100b60e3c1e286bf0d861ccc39286d70cae11d410b8343833a02f415e8c8a842f169421941c783320b6423381c7199200240cc82d908ce39e40e3c19905b211840e38ccd0012066416c8461193a071e0cc82d908ca111c290808100b6180c30282170572071c1eb803f1996301c65c85830b622cdc0ce8343017a195c39286c3081a15dc77243d785b211840e382170572119423384470102065c02d86030c0a0f5c2c182ef017a067460643d78346016c65f852907ad0bbe32b87250d86194c39986d700b60e3c20683c50af612ec64c85330b622ffa0e3c19905b2119418d82ef038e085a177c2d908ca0664177831b8702332a177c44701020b6410b82b900b6067405e86570e4a1b0c32987330dae0e3c20683c5097614cc29f85a508e9071e30186050b06071a10bc199042e0bbc754803f19550bbe16c8461042e1194233844701b203340cb86030c0a0bbc142828b06360674219864d8af6331c64c44338c0a10ca18dc6490102016c18d8ea1197d192615982bd19310bbe02d806b1952325c2bd8e5a842f066410b8ea90c91085e0cc82d908ca119c23082170d2a0bbc3268199070230e2177c60d0c16023c213844105dd1a563028529086718dc59942ef8c06181458785a91619085e0cc82d9088e02040ce819b0866085c177864d8c3619261c08caa85df0b642328447186a0bbc619443385b211942238cb119420bbe15e82ee842f00dc1c78427012a193432587250e6a1b0c36c886c83330b640d1819901ba039406f80e7080e10141a38649010e085c1a4865b0866381c1b685210bae172c301860519c63b7c19a84378b062aea1a4c46108ce337a10bc2d90332037c0738649010e03942038405068e03740d1806b0c060f0c1a485390cb6085c319841d086e153c1fe465b80ce0b0c06d434985b211941a446499c0e310210bce0719c6160c10b44079c0e3302202ce070723310430d8cb28693066407380df01ca0b642308ce31982310430d8cb3068e160c12a82178c0618143138ca28333085c0cc839105b2180c716844f06910e4622c819985b2068c10b84650a7214fc29e84bb011a180c2108399071210742118e2d0d2a0adc0e9808100b602f432986570e661c9432486d70d86199c65a8cd3007a0664643826b197a11bc2198291012d09ae046860308420e64012841d0c160b0c21880db01de383a0ccc217011a180c16c846508420e6471681a30a72107421183890a7a12ec34a82b70102074c02d80bd0ca61ccc36b86570e4a1b0c65a8cd3007a195439a86290c9214fc1088015033211bc5ea421785b2085c135844f186109ae16c8695042e09ac1a38449080a068c22385390a7a14840d186030c0a0d2426682031c0e2364147817f19d10d267038cde84d711442258c30842f1a5415b81d305b202040d1805b017a195432b87350e4a19b434586cd0cce09ac10b8cdd1926119c634853d020212ec266815702fe3392147cedf18d509be0e98081069109ae34a82b70102074c02d80bd0cae1c9436186550e6a1b34345866d068e0b6429081a3042e302c137853d09760f14345866d010200440098391033e09ac1b58e0084df1a5415b808103a6016c05e86550e6a19b434586cd042e302c60186570e4a1b0c32987330dae18f41a382d90a421184671865b04e209ac12a8cbf198e0a3c2d883c708e20e44701421980b6001c0384217868e0adc0e980810c06181428784070b06102c138880704de108c007820d0432085c145861d033e06d41b580911bfa2ff4600804f0159300e1e18695056e02040e9805b017a195439a868b0cda300c6508c918a523ba2601c347056e074c04086030c0a143c2c18271166209bc00782110432085c2bb819f18063b8a5ffc53f08e921b602d83c51d9211ba34ac1d305b2)))) (q (q (q (ReplayFast.packedGroup 6 0x109c51380968d2b31a462a8083007205e475243ed87da06c405880d30c0a03340d181b3005a036434a40b18c0a036430180cd034606cc0168289020a03ec0d88011024e21b423280b111b3075c63485ad8b063182058c2bf0022049c2d688450af602c22d6c0e7088e0364066805b007e32841a18c690b5a3152436c1b10c0a036430180cd034606cc0168289020a03ec073861f0022071c15f805b196e329c6378c590b5b020c10881790b5921162bd8c9687db004409383ed1d5221121f6c011057e039c223812718e615ec1f688459c12210e232880687db004402d861b07da30ba420c011100f187c64246d983621b360d9802d0d291ad62638f188d2b175c2e5832f049919b615d8c968cab02240d98021080118ce00881a301be039c6208e951905169e2638f1918ad102601c8f1a880f0f14202ce890c790b6600881a30c06181463d8cab01120b621c8c0110346180c3028c7f05b232ba1a1c0110346180c3028c8119620b6676b81b2838f075c0ed8c6f0362321201fc05b010a18e42064011802200241c080118022039c07282d904aa071c0d1803f0022039406f80e70686037430183911872021c3198ccb0b0621141fb845f0ca90fde64d8603199215ec5e74391807e071c1a385a6838f004407280e7038e0b662038408838f004406f80e7080a01bc5cc801101be071c0738405034600fc16c83911dda01a41fb465585c2036a1c8c57b10820fda16cc03f0022039406f80e70686117c16c43438c0618146608ccd06860e422d3c5d70b9618141968ab48023004400485a68c9b016c71446498c0639aa2d5c28705163b122d3c0110cc111a63018ec285b716c416d443980b6396220cc071000a08fa204ccd919710f7e66284c718c50f5e659845f195d0d2629e865d0a710d0e1a38c3b1645004612a8010851f074c0ea8cd080230e04008426785c60a120ccc843017905ce15a8e5c802300fc3018173002210e41338ed0802300440b98199063633420ccc01102e6333407c8c07007e02040d1805b0c0618140ea81991cfe02f432a87350d9a099c66480691c5a332c14780db05823224655428f8c06022c77b884684cf326c3018266833300440b98ccd1936020402d845d08be332c6648e7f071e15ec66b4173802200fc0d185d70b96180c0b9819908b20a3c64983350b562ba2147c447034614e43018ed919be02341eb41998c06116c22c84551e023bb20b9c173002206640e9808100b6068c73f80bd0cae1c9436183430a7a12ec290826f1c0e0a3a0ccc03f0c0611841a48267194505ce0cc801102e600fc301860507be38b420483471d662c8a204c06903460fde30f8ceb196e03e410c43df807e0b663018eed04cf15ec5e785a317a105ce0088e7f02e63bb422f81a18c3e33aa0b9c1730333187c653417383a6020402d80bd0cae1c9434080d9019a00fc30186050af62c841a3861f07ee32da008c44f0332326c008803f0102068c02d81a10a7a14e425d853f1cfe106430181730af61afc5e787330b4619220d0c03f0102119c2328cc9199615ec1c7840d05b21b0439a86cc8333113c0e98011007e02040d1805b0c06066429e84bb1cfe02f432a87350cda1a2c36681a100d238b4649826f1e260f7c07a821981160b0406d41a1834614f425d808103a6016c05e86570e4a1b0c0b986550e6a1b3432987330dae18f429c853f0c0611bc21181a119ba085e046841c834300fc0408219084e3c2461e861b195d05ce02d81728333074c008803f0102016c23384651cfe02f432986550cae1ccc39a87250dae1b343618199193e32841c7821710d9066604081d300b602f432a87350d9a1a2c32987330c7a119c232803f034233740cc82190811068604081d31d0d004601f808100b6180c00882670342334466481d51c5a332c73f80bd0ca6195439987350c7a1b3410c82d884cf180c22684491cd506860088e7f1dda02040e9805b017a195439a866d0ca61ccc31e81d3007e020402d81a104ce0d1c0d2800300e1099e3018e2d0caa1cd4366803f0102187c13343cb80b602f432987330c7a01c4002839485b33c242048cab084e186c61c426799ce32dc204861b084e310a0d0c6530e6618f410c41998576031c0668081084610942138cd3187a186c0288caf1dde02a2008c03f0102016c301844b002239fc0cc8cd1193607542bd80bd179e194c32b85a30e661c9436b86c308ea149c0b94199802239fc225803f0102065c0d1805b0bae172c30181d3017a195432b87350e4a19b43618173097603d40d0808d0842009401780db0582066451241a18cae1c9436186550e6a1b341e1844b007e02040d08c950a5215ec20482179e12109c0e3cc970c3630ca0d0c38f1e0505ce1e1869507890046225803f0102016c301801119a2326c0ea8e7f0af602f45e786530cae168c39987250dae1b0c23a8527079501be61c861b1955004622583c308d602040d1805b03a639fc23480bd0ca6195c39987250c7a1b0c00884bb034205cc0bb818b00de001c01c8c950af6312a0d0c08103a6016c05e86550e6a19b406c80cd007e065c3018605144a099c14484c70412120462f40118cae1c9436186550e6a19b432987330dae18f40e980c7019a112c01f80810346016c30183c50712001c008841f00de06842118177036a11bc29f820682e7) (ReplayFast.packedGroup 6 0x31f401e8c10830b004442140b18c0601ac71680110346016c05880b30176071c232853d0c6e10c425d8389073206c463e8c7f007a101c03840b182520e4c301806b1c5a02341ff801103461814058846918fe327c07281b10366041423940b1825201ac301808d034618140c281b3005e1084058845d08ca06820c2c39307fe004402d8c7918e62edc22c80e507960fc4006824080d70044093806b1d520e440d888d900d63aa41c886050112068c0d9810502520f9c0d882bf00b606146348c55196200e40bc808303f602f4227845b19c6381c67341fb80b61caa0c2c06b1d520e443028089034606cc082812907ce06c415f805b010a061422a80bc830b00440938ea90b5a016c32987330c7a160c2048c4c80d701ac09480110346183430586051cfe082404481b11d0606cc08282ef03ae071c6318c6718d2119c29e85391c0e3a5426681fb18d611046168c6d0b62109c0c288e485df04a40358e7f0412181404481a3036604141f381b10c6639fc094806b041216bc22a82f1010a181404481a30366041407d83e70362016c05e86570e4a199c177808508710bbe02d8c630a5a313a104c01103460e4463c8c8118fe31cc04284550412075c0e38c9318b50826072808b0022049c02d86030c0a02f432b87250d02066411f85a1041216aa172c0e5053b016c20c406b82520044093806b1d520e440d883e711b20e443028089034606cc08281b1057e0f0c76c805b053a0b9434a8cb085cb068c0d883c30b9617541a482bf00b6021405e86530e6618f400881270362181404481a303660414230858306850a761c886050112068c0d9810501f606c41e18ed90022049c02d829d010a02f432b87250cce16b42c1805b189a1ad465b429d80b632c46348c5519ce020c0bc84c705dd01ae1e18129002239fc21981b100d6071c21880b107d901ae0948e7f0866181404481a30366041407d802d0b9606c41f383c30baa01ac1a48e7f025210cc04481b107ce18140d181b3005a03ec082806b07863b6402d8655017a195c3928667053a04a473f8433036219543028089034606cc07d83e707863b6417283df05e210e614584388cab17542e583c309ca02146348ce70a52131c41a43df997e318c1ef8085015d0b96219808903620f9c30281a3036600b407d810500d60f0c76c805b05ca32b40418c9080d7180c30280d9051201aa219c3c31db200446408c730af619541b884328cab15ec042801118f203941e5447398ce11cc6294633994231a462a847382f239da218c0110346172c2ea8349038d0f9e0d18e95186d0b9622880850726181404481a30366041407d81b100b602f432986570e661c9431e86670d020b94729829d98be312c14e8f1885cb181404481a3036604140d88c4d18c20b9464b43d79d7e3bc465443438c66016c626840918c10b960bc81148253004409381a300b6180c302812918f61ab404481b31d3a00bc0828c5102f20b9404182b90b06332c210844708ba11943198cd103b23a92172c12905b20b046554129834618343058603068604a475482c308620f5c1c8846b011a107421084730cb504a61a180110346180c30283e702520234716842118fe00bc0d9412987ce39fc1a18011024e068c02d860505ca02240d88e83036610c40da80fb020a0b0432a853d097619a42c18cdd18d23154266803902f233940ac86630e66197c094849f07b63352334c1b1196231840eb85ae8cab0b0400881c70b5e192630f86488b5f181404481a30366041407d81b10022049c02d808508aa160c6268c6102f2055433487150cb202f406f84819d2a30d2172c0110346180c3028c7f072201a404582c1050a0b9406d43e79cfe0d0c00881a300b6180c30284810a7a12ec2d783ff011a1084018802f071239346398bb708b20f3436386f10d0a311c008805b07ce31da2d7c3430346120429e84bb0a720f0c73f85cb0baa16bc0d8865c8b5f0f0c76c801100b631cc64083910af60e3c14c83cd18e21b1c1058ae289030d0c00881a30c0612040468421005e393440344818686004409381a3108210c41608eb3195910c6302865487230044785434386860e4406c80d31d520f5c0d88605019a068c36643d78022049c0d18c83086238221c8c01106860fb40e380d9019a049c0d186030c0a39fc1c88481036206cc01680fb020a0a241eb85830b5e38b42188cde8b5f01ac319845f19b91206641845f18fd0fb606c80cd0022049c0d186030c0a11842328c8319c606cc2c1802d051232ca1c8c34301b2068c1c8843103410e4600881c71cfe036406681270346180c3028391036206cc01680fb020a0a2403580df195a160c74a8c3e8723111c06c80cd0022049c301860518e6320470480850c360a24617820901be12021a1c0d901a6033400881a30c0a0fb41c881c706860afc36c886c868700441f68391038e39fc1a1439181b2034c0668011024e068c31a84650722160c66e434381ce111c06c80cd0346016c301860510da06c40d9802d01f60414144806b07fe38b45fa8c6718a6020c0bc8eae80d7111c008812700b601ac04180bd0cae1c94333858318d214b462a406b888e0364066805b00d60d0c04280bd1d6a16ba436c0e7088e03640668011024e016c301860518fe38b47048c810532186c142808518e230bc14580bd0076)) (q (ReplayFast.packedGroup 6 0x3e22cbc07f1de901c602d807080e7016c03945738bc615ca0cfc081033d08fe02f823e84db020c13641a5810206921e4c06107910f1e03083c6812701fc049440b810a102a1e2c06107890f3603083cc8487017c121424580be09120aec05d02b9055e02e815682b301740ac415b80ba056a0aac05d02a90c5e2f38316894f179425344a58bca1292251c5e5094509c60418270881f021420744a18bca12822bac5e30ae915be2f1856e8ae3178c2b845958e5a1c822c9c72d0e010fde39d83f68b231cec33943d58e4a0f522c7c7331df5160639986ca8a5b1ae435845298d721a8a287c6b90d2512e635c8678896f1bec37c44b58df61bba259c6fb0dc912c637d86d489031bec33b44738e361c42234c71b0e1510e638d86d2886f1c6c38143d78e8e0f5a219c7470e1910c63a3870888431adc36e441f8de21aaa20ec7150d51106e39a86bc88331cd433d44098e86181a203c7410c0d0fde39c860687db1cdc30343e78e7e181a1f1c73d0c0d0f7e39185c087af1c742e040158c6200521eac62d002905ce02f81728797040402e8e968727022c35d4391811638d21aec08d083502b604380ac8153021c054435b811a107a1acc6030b210936033824c8513022c144428181160a02141c08b05050a1604582848693022c6fd428781160a1a1a2c60506b50d0e2f484b28683180c2ca416d80ca05b20bac06502e9029e04380a6814b021c05240ab810e02aa0b8c06502e105be032816e866b17a425c431f8bd212d218ec5e909610c6e2f484b685e3180c2c942ef8c06165a16ec6030b1d0b662f5831c85ab17ac18f42998c0a0d72147c60506b109be0448df2835b02240d641ab811206aa133c5eb1c45091e0338dec80230044613424180223092104c011183507ee0ef8065031639f20e3c5670065063603281df031a05b20d9c59d054506c675e868a835f167421d41a38aa2365a0d0c1e30a9e081a0cec06907a906160728ef882f3184c1c341298a4e27f2093c6b70da101ae304806b070d045601783c080d701ac0cb812703ba022430281b3005a04a412f81148253180c3028c46822b00446108583183101ae330825500d503ce0ef80da817b040c270409580be091a037c659017901ae330806b00de3bcc63d406f812a004460e83e900dd02560378011012a0fa4610409580d6078c2eb85cb02520cd4037806b039e035406486030c0a03cc14c861b050a0a2c04a83e30022187c613409581020fa404a40f3822a32b2037c08100d61a5c76c80f31996326c66481af071e15ec0ef8c65020205e42c18cab00de0a646468041002a18a439a86c113d63baa0bcc1df0bae172c19a8c9b199215ec3018afe81e7172c03585d70c0605e403581e3025201ac06a80c90c06181407982671e1d05e62948179066a0b5457f417983da3c0a094c1df00d503e607c845f01b502560088455182e017c04a40b181f2025e23080da80d701ac302860301160b0413340958022305c6118c15181e0aec020842701c63aac04b406b8c0618140358f0b03a607441478ccb193632ac6328c930b0633241fb857b033a2cc2035c0951e1602c40bc806b00220fa460e406b8bae172c19a806b0c0618141a38129194231a402f821102022aec30f85a919ce091c233853d0d0a12ec378866b02b904a62eb85cb025105e605885d70b96025419a860302f2332c64d8cc90af6160c57f41798b9602c478585d7012a0cd4302834702f214a455c417981623c2c2eb85cb012a04a619a8115868e180c302843681e70d1c2eb85cb066a0454286812881633c2c2eb85cb012a0cd40358011183232ac6588c6108aa05e465684670a7a12ec13783e300223064031860d0c1632cc0718c35010e18d405883dd087502c6024808701e602c20bccc050c061814657884515722b9c57f83450682143c30e8580822b181455a40959e16025412f81148253160c33e41158022180c3028c17183a30841a385831646304c6498627183d02c616e80a8812b004412f8c1880d701ac15b82b5193501ae3368caa802301ac004801080d70e04008c0110346016c3018605025201ac63d8cb90d5a02240d881b307ce00b401780fb020a02546658e2d0842107c66480d9088e1174232842305b20a246228cd10106076410480bc812b00440358127012a326c7548ef6812b0214008806b0d5a31ec3028089034606cc0828c5102f23a0c0da812907ce3a7408a863f0e6a192c05881d919a20c6c74a8c39084e0252058c12900d632e400886ad18f6181404481a303660414628817907ce045431e87330cc6194c157808501f6016c05e8157088e114c25d853d19a101ae09480110346016c301806b011a38b405880671d520f5c0c280b30176071c232853d0a7218dc20e843109760e2421181b118f231fc2a883c519061afc70581fa830b180c716808d07fe00440d18605030a31fc0d9802f0842119432441858c0602340d1805b0c0a06840c281b307ce00bc07d81050842107c223845d08ca108c66c8209017a020c03f84808413016c32986570e661c9436b866703f631ac2d38cea83f716c423841858022068c02d8c7918b631240728459017a195c39286c3030a18dc1c483c50976131c29e8c84834300440d1805b036231e462480e508b202f432986570e661c9431e86c3030a18dc01783890732) (ReplayFast.packedGroup 6 0xab41684c3f83a204040ae4c3d892e0e9e1d385de9877062c0b74c3983ae057261bc5030ab62b8c2414c35986a30dc4428121130530de08e812511d530d645b8953023e29b2617c7510eca04943ac4c2d985a1e14090878c985b047c08e87c08fcf02441b587e68c33181430c4c158be21802513c4910ff717ec2ef47f58ac215ba3f8c1e1144910e62dd849d0ae510be1b5809107ce10e421747ed8bf6136a288c5250a211fae2ce80a305491f9e0df86750949045600d81148fbb021c04582e3046a0a82091c1230fb91eee1b583f68f47047c333438583960e123c5c55f0bc637f23afc75f1ace10946b1475f884e10a46d741bd87e60c72091c1230ff50636513854482471e8c09187e70f161fb43f583630bc2102425c875f0f7606341b185e107c6164c3f888430fe906360cd8363045638ac16a82eb022e063414981bc8ebf0cdc101875e98230ebc2b747e783fe1fb23efc4b309410f7e25184b307bd048e3d181230fce1f7a3f1c51f08811f7e29f83630bc21e2c60a8c110fc6101c25984b70fbe07e43af47df811a021c2a48c2d0a3e1f7c3f5848b181e1284215842502f63592616c0870112073408b8c0f0fd5305604380890a3a07340fc81430ebe0cdc3dd47e78f460d8c2f08c150fc610241f684b91c761fac0cd8e4f0fce12446168c2f036a14fc619c0c9186302fc1034c2f8922021c04485011ada024472387de985b139c72387df012206ea613c5211dcd307e2848342982b1e8c60f84f51829309627a86cc98471ca430046a1886e1a82610c51709fa1c8a60fc5f10fe93076149828d1af1306e6b882911b8930662b08570981f13dc3fbc48b09451e3e3c787f70eb604943b347f7823e04743e1478f8ea61e1c090878e8ccf122427684a28247048c3fd418d811602241a88c750ccd048e60787dd02461e2c60d8c190f160d940c6452d87ce10dc2b7418d8c2e1784046808b05e207ec3fb818d081214b41a882690f45306e09186170116021c17182a49833066c3f54c1784b60b520c6c2eb05da0b643dd4123804e03240b681230a0a05d2091c7eb0192009c0b682030192009c0ba81fb0e46303c3ee816d02ee021c044818d0f16066c3f18c111b1635b468f81250246037c19c8ec7083f107c3224c1586c61b32609c5250a25165e01b8ec71d36165a608c7e309ea1fb2607c027019207e40b646fb8df60f8a39ec73d09411b362f086cc981b0eac70e4c0b80a202a2112c225044e177a603c5df044e0d7a602cdeb09de148c601c6e90dea1512600c0c309092ffe22a838f0af60f3209cc13905a92ff6077829b01512fd60f3835703552f5607a81e101b510d628c84350c312ede07a8b9983c6036a59bc21d05011d163a2872696630f440194ae380ca2b8a591c5610ae52c8621384251aa52c3e6ad817f1a891bae375851295cf0bbc2cc835c95c701a426e4ab981ee03b46ac42d18522024c1688e12944f12dc2034a2581160b2406d49eb8b320d624dfc0570065238e173859d01360a920d8c2ad05a606c4709426d855a0834146826c91b30d5c1c8486d86ea0bec14748459bee1882421c55f0ae1210624484e9094520d637f85708e9b151425b874c826b04d416c4807876e00ca3a3c13d05b11d0e28b86ba8e83145c18e4151820a06aa0a5c1510036052a39fc5910de918ee1f3863b0b651cf625984068e771ca437c47398a4a151239bc2f506bd1cd61a786ff0ade16ec250473385ea0b62396c5fb065d1cae248831e8e4b188c2ad472389220d0a390c50706391c762fd8167065d1c6e31185eb0c311c5613d835e8e131c2425147118a4a1452386c6f70dbe1802385c5ef0e1312cc39886008e07122c380c6ed0df71b8425146f98bde1802378c4b908111bbe11a82668dcb08d434b46dd82820c6a36cc13706851b56283855a8da709ec1ac46d187da0bb458283508d9b26fc30046cb85ea0a3a362c2ed06a11b0e10e82828d83021404186bc8d7f0b8c1c346bd8ac2161235dc6230c311ae604284550b1d1ade0438c8e8d6b014405346b181ce037c0728d7a8d5b0f1c2028070812f078c07b80968d57017426384530d8a0572354c03d01ca01c2024c049014d0e8e040805f0576074c73441c78ad2071a1d0c3a30742177a351c6c907891a5e1798e2a8d2b119c0ce422184420c5a349c647084211d2345c1ed02d90e161c286188d0b16641a040f380ca03ca341c37901b51a060a48151020e38aa33ec4ff0922391a33dc38b078919e631e80748697199c1a5467780260f1a339c3290646177a336c3cb1cf60912325c64b02e519a6176834a8ccf2c141f64663898e0572330c12f046600ca32fc3970339196626c819c8caf12ec0ce4655843e08ea329c59b054519360f5810302d9192e341841d067119262cc86188c173a9c1e5457985220ab4041860b000a15e231fc59b054918de0c18ec68c6b0cdc3ab463385a6186c34c463181ee081a1cece751d8d0e6e1ce839b0bbd18be7638e7507950e0e1c186188c5b038402082950c1518a60bb8074866705bc2fd832c86570cac2e883328c4f091430ec7b3078d186e16b80708af30ab42bc460b80fe3b021cac05f0729066602f8198807f114401f4607855e19321f8c06107e117060418e548b5f039c23745ad80c218ba229c45313d516ae28e8e2e8b4f181471840f980d2))) (q (q (ReplayFast.packedGroup 6 0x3af626f84e108ce14e275ac49707a20ea2759c2f50269384e7098c0e9d5b119410b4eab892e177a754c45d042d1d2e292848b05ea13d475486ed0e96304c720819706da1ab2754c6e11d43384c2514dff9bfe3a82752ce3b0a25384e08b82d88d1b1bb4370854c80a33a7402881cc87ab08341ea868d1c2500560cf866f00293a8e30b8e9c9d43122c2894e9d839a03b40544cb9891613d465c8c138916304a74dc5f1159938160fd8e049d33170c5704e979cd20a3a74ac06500c60652749cd0906ea069c0b7832a9817149454541f78a3a04dc0fb8c0b03993a2e17a8e8782860b62741c5270a4a29da73fc5a3152d11ce20184729cfb39f445a84f314f139f627d84ef116139e66628aaa85330d1414c808b1cd139de45384f1140d39d6044808b053139ce0d48e0a9cd728447278a069cd30c0418180329c5b022404381cc999b38b410b8ccd09c9335e66b8442990b124428e8c849cbb12446424dfd8a3a04dc284833499170dd4645447387da38ec1f384730a4a1c4428881970b7616e42c28ee504c637f2717c2fb1c5d396e1ba8d3990da17ec69c442d88da02442164e59845a387272bc5270a8939565f485a517c5394e1cc83bb06b539360cb8d089c9307040d64e438a4a3b9271ac337114538063028e00972b14945ca4e339c7238c62de83169c5f34e41474e29809a03bc0524e238a5614945d34e0d8a36027c1df84449c170d7c1a282c90505232e19b88ca9c130da41b3893a9c0737e43004dc58b7e3712700c2fb144d37f61b682989bf714ac5cf4df78bb60a3a6f9c3e31b8b38e42c983171b8a15ca6f6c3ab063537161d58117063532de65b8e409b5f0de41474d97891a27ba3efce330df11c163ef87048e7b0ebc39e4d8b822e0c5a185c4071bfa12cc18584a29b0b122c39e4d7b875e1cd26b6c3671ad935e604881be9ae313d45764d6d845a3372674cce90e09359e27a8a928e7b179439e4c898bca32242034d6390da0dd469c4d3b811e06fa644c4b3191134e61c98c8a809f013c05643a7874a0e9a68fc4eb09ea2e7a684c2fb06ea0d12680c409012212e40df469181221a4267ec04f014d33ae07880a699d312cc2534ce7875e311a672c5270319338e1cc83fc931b13ac4c64ce189d62e8a66fc28f03ce06b266ec56119b7386c2b84cd38186334a643cc8709b933662fb852b1dc9244e19b891299af15dc22e844499ab0cdc48d4c91811a00cc0a38c908e1b1c342a24cd3835a031c0178576972b149c5ca46dd8a360efc36e4cd1820a051a667c5e10bce1f5a666c0d702d9332e0168e4a9993125c0194439894e12841898438998f059c6414cc58b462ab2661c4b30e0932e665c86ec998317642e684da997f0cbc65ec1e5021606b265cc6e10622128a380cca7091613d43804cb786da32d60cb834499671bc40df452d8abe14b2381c703194d32c65c785a5171132be15d8ef8995b168c2d48be49957168c2d48b8a97a314945e84ca98b4616a45524ca789161442652c4990bbd328e2958ba098bb03a462e46c589ea129a264c3610d890b9e17382a882a7054c264434b85da0d2a650c5e10bca29d24b5c36106d225aa39dc3f70e75327e4ab836514a9327617182a89937088c163828891cf13bc4734c9986c20da44b446d186c21b4264bca5106ca254a60ec4f509ee22fa2e0c0e70b81000e15880028cc308e4330463988ae18e260dcc1d18350b6e07482da8d570764355457981c215e20c2c2af030900fe073803e8c0f0394303463786ca390a01cc0390c6d31a62cd8c68834b07540d24a278bd2289a5eac2c517a932560eb81548b5b0ae42d6445380c2114a649c5170e4131b60f48c6c98bf308462f4c4d8a3e313261dc1df187509ae0f5826a991b0d846464349858e0d22648c3990635323e2bd83f0991b020404186c48a8711b42a14297845a0a5a348c691052d322e17d832c991304843334c878fda07ea642c4ff0639320e28284dc99030cac3fc4ae795ce0d6207ec17d01fa00e46408155017202cc1228e731d8d320601c866b1c4a399c3218245016a18da63fc5dd06611ab617a834487e31ab41f84c7d83de14e263dc053029d31e628b834298ef061c6804c75923a23941d788f098e72e341d78b6081d7082c15d823e809303ac0244c7186be0dfa1c9c223072531be15d819898db119429c4c6b8b32159c20a82dc98d309ec1514c6780a20292632cd0902fa3612416c4ed09e213cc5bf46398102018425f81d50c7219ea40bc82d102e13bc409482d89ea13ac4164c638af6090a630c51b0635153624584a08a6b153429a4c5f80ca01a462284dc98b7082c11f4c598bba1744272439584220e5262bc2b51db9085669d842919f9084e10a821307ad31562ec85cd09c1314e2af856e98a30aec73b4c4f806e3a92626c59d01461112625c22d0ae91ab600980050d593126034806500c634e40be8db2988f12242504c4581a6033c29c4c4380d2019424884e0988301a403280631a86346c2618d38985f025473d815c985b30b4617468f80ce0194179833087e30fc404a46718bb21774114464f8416090a30dc14d028e147418e45c188de0b4630d86da804b007c012802b006237bc18f426b859609aa049c39906b9000e1a382910126067c001800f05a1024e338866f0d1e193c2e080050125069628681a485a3) (ReplayFast.packedGroup 6 0x7de19b890e81ff243c2798b9e802b005407f8bdd0b522f6a07fc01501fe07dc17d8af883ef005407f83b1153a07dc5f883df17561a7c66a43df802a03fc50f83b1153a0d9c5e48bf10bc2148c1ef43b19d1607de00a80ff03ee396c57c41f7802a03fc5f88b830bc2287c5d5852703ee0bec5e4874b07622a720fbc01515f203fe00a81f701fe0bec17a81f9060507de37683751a721bb4436839303ee39cc64585cf0a3a0bac74946ed8ef207dc07f80150dda1a7c18146ed8ef203fc00a86ec8ef33a1c0fb430b89de0c2a0fbc1f71cb603fc00a877909ea2b2a3bccae50a4a2ba45654303919628f20fbc0ff002a0c0c0fb8e13172a34240cb85e10ef21dec3e883f707be1ca460a8ba88fa30d9c65c89f28ef716a454d47798b522f1a0fbc01501fe07dc376cb950bc22b9451e89c915b20ec61b383de83ef00540fb80fe861713ec47c43039a3e0c062778b6a83ef2b2c3a58ae481ff00542d18bf2802b07dc17d801506162bc200ac1f706060c042ee830b002a147407f84e706860c7409b8141076213ec1db87790ef639a21d8c87110de201a07fc1f706160ec437682fb01fd1bb618581f705f62c1a1d8c30b03ee0bd45558a4105ea283454542eb826e307a00ac30b03ee0bec376801509ea2b3a07fca0b139900560fb830b0dda005417d89cd0bde0d9c366401583ee1bb418585ef05ea0bac2f181b5067e1f4c3e88a711516302c24586f90e521c9c1a786e90e3e1cd46fa84a31826158c2b283b11c8203fc0e980148a273bbc37c44739d5a3332185c30b03ee0bec76085a3139d0c2e0fb82f505f6168c52141f783ee11cc185851317d622ec34f8912917711cc0fb85130bc62e8c50b8367178214ac1ef451383ee32b21efc48d080e336425a836d196a144a185c1f71caa0c2c376847303ee22ec76083de9177168c6f8430b8dda11cc0fb830a87bf396c4e3430b8bde15842f188bb07be23d4245830a91eb371450443df860a0c1c1888edf09160f7a45dc5ef1b8a27c2239c1f708e622ec7438a94917707dc73f8e8708e707dc2398a951c262bc2239c47303ee39fa239c47303ee22ec09a85a916f213e42d189149177288c23945158a5628e2239c1f715323a1c37641f7948a23d445d890909de13ec27a81f70a4a11cc50188a30d3e27da239c5ef0bc608b41b38ee507c6101c1b68593096a0d140cb85130b7615c20fbca45121213d427d88bb11ea3b040fb84730d3e396c4e144739cb622420fbc52509f613bc2f189ef0a6622646fe81371d8a0eac0fb83b713ca0d6c0cb840308e6145418a8d9a964716fc2894a7f822e3312484c8bb11ea2914484852514fe282c591869f15d227da591ca0b1c6929fe2928a0b1406123451c86f89417178c1b3873a921322ec47a8a450b4624245058e5b139d282e29285e306ce0632484c1f91ce63b044848337112122ee5228b2316ce13bc27d84f5141629fc45d869f14e12d9e47a8a451646282c5208a0c95d31be456ac48b1471290672d8a4094731ca439386e91bea32dc2894a0d941a30545514a0d94fe1ca43748e4f1c9a2902505cb231951242643683931d2523d652285e311ea283434f8a39141613ec44d8d6d121128e647a8e5b164628e2506c8f5148a282c27a8e5b158d282e47a8a0b1cb62ba2505c8f51cb629142f78b231be62f5a47aca4516462d9c28e8bd71416139c27788f5026e0d0c56a85cf1ac5282e5058a0d179e08b42af8c151bf215c26f9cdc513892d9e5228b230bc62d9c5eb8df31db61cea6f9cb67141717bc6e285a9141537161168ee897af2a2c2d48a8896cf13bc27a8b6693df13bc27a89ee948b2c8c3768bd71be6396c2f484910a3a178c2928a451cd6065c4e8822d06ce0f8c20384b51b8a144a735c5e3068a301c1b685ed1d863b926f9cbd70dda147459185e31d3221b46848393032e322c2e785251cf23bac25a8e6b0a2608b41b385bb0b7e37ca775c4071d870d9c5164e9996463a640cb8a451dd62b8274cc5e3068a0db474c874907ee3bb45224dc58b763712662c3ab06692f5e77a8bd696473a1c3768cc50e96384c7618ae891eb13bc27d88f48a2b2c8c20186fd1c761452779c4ff0e453bc6119823900653b0e27a85ef1d8533167098acf0dda331427d8a22998b384c09a88c4944717bc76c8ee88ddb1bb45c385e514462f845e68cc515420d9c1f68e3b1826065c6848afc998b384c57e46ed9de21bb4516ca2d0b5228a2376cef30dda178c6628aab17ae0d9c1f68e3b1826065c6848b06998b3b046624e458bf63912376c6ed1de32fb42d18bea8ddb1bb4709c2f5026a39cc77846ed960e3bcc17a81351dea099c2d3819718261bb43708e1311a53bd62d18bd89de727ec7798a751d822e42779c2f51ce604d45698ef190da0dd41c98e2f0bf63a4a777cd7b0e513b0e7618ee89dd7178c7758eed86ce2742775c407096a393c5754ee98c0237e460c4ee389f213ac47b4edf950a0d9c50446eb8bee123429586eb0c4139ce0168e729dbb1484772474d8e9a188276dca8b06ce28326f5c12906ce3a0a601c4f1180637aa76cc22b1c552e6e2928527173504a629281289daf149429388f4980f18146038e0a9da3386c3fa4ec9879e0ea2762c3bb1bf9194623b86509d8708ac1334ec18bc635b275fc3a1033933762f18cdc8a9b0ebc2a68cc30ae9)) (q (ReplayFast.packedGroup 6 0x2aae2f4832d066207ac0878a2702dd279639a8c2285a7279401941e983d22aaa036c2d300d9320624885fb02ce1382620c6170549132628e84c8980b308428b84fd148b015418e499982ce06524cbc51d063523d65da892509da2e32453c5cf11e9212622c8c8e9073037c03848338a360cd230ec45904160e2c30e482b90c61edc11687d8901308941c842d39d9e0b4a106c50718f106c6106828d03610a7e2c1857885370a7c14d82288fff042c52247d797b62e0427a8bee8f93118c1cf819c8f8b0bcc02982d88f7b040c0b847998a4615123c2c44908e11db64e4803302560b62385c48909d61c2c25146f38bc61b342db8cda8cdb04f4284831e8cc7198c44e84f5112d19964fd8a1b09ee229a331c4fb09f227c2278c36317ad13266f7831c898b26642d2899687470b8c634431580ae28e2142c6ff069e0fdc2ba8315094909ce13e82730029090e0ee808901ee3ae2113c05b1cc5084e04582c701b5067e228838f078904061428281044e0b7207ec1d90cc5034608080fd01a217cc42684e700ce0194109832b06da067c4264213994e1c320cfc4e70a4e1d12080c8390b4a20ca07ec83b01a2139c426806700ca32e42a286f31bea170c1b68c8081a3034c067853b109a019403180d1032a03f441d878109e2290207ec06500c6065407e876909f6290207ec06500c60654034806709de29046658c411bca374c6dc8d870af603f2068c021002e32dc36c8ccd01a21f1441d882b022e019c03283370fca1da41958c8b026e0db43ff87911c8218dc2c8874881a3333406980cf0a761b64426806700ca0084620878501a221240808781026e1e640d684c9033e130c6e0819b0ff2322c404419f80ca367c0cd88091a121fe2080c4f102fa36e2068cc41109a033c034806700ca008400b84ef1bca374c6dc857b01a206d40a381ad02ee37041e5866b1cce19b412180b5000a18ba068c84d09de019c6e980651b7201a46f2857b0f0a310466780d1019e008400b80230426051c0d681771b82074408083cb0cca19ac7478e67033e315c19f8ddb030a0a041718dde842704dc42684ef00ce374c0328db900d237942628c41038207246e08d8101be084c19b876c842713bc2fb8c050a8a11443798df504260e8c31047859882213403287d709de36e43dc87bd0f0a04dc66a47bd8f92033c01081b5035a37040cd8d090f79211622c820b0c391f061ff82dc8db31b643e08d63198a17f44228d7c8db3358c69c884d198a17843e085ed0b9e019c03284e709de13ec40b87690db21e441b487e506560db477246d98a3a1b626bec06700ca0caa6bbc22d108535ce0cd8e4e85d714741754d6d85da0d841a64d638f82333269cc84d0f821f142938cc509de019c032874506da0cac3dc4cd582fa1d62662ccc50fad333642685270a4a20aa665c5270ed133163e085e7109a019c0328cb90ff20cac1b6837510120d842f68ee49973149c41d44c98a4e3124293806900ce01946d98dcf0ff20cac19d836d06ea1a942e188091d4e3a443a483cb02e61abc2644ca78a4e1f923e0c5fb0ff21f042fd87b901a60cdc3ae85011c422b8a3e0c84d00ca018c0108017194e32e43eb87c109ea33143ac814d148133160328c6580c6008400b8c649973329c65c85fb00ca018c010801718ca1d7265cc3370bf61fe265bc14f03f20532653c5fb0ff217ec65387b8996b149456a4ca78bf60cdc282875c98cb31940ca4ca590860dac70d4ca189fe310a429c5fb0d1d213642985a5109931960fc814e9877029c1544c1f90ae09ec6fb48578b361b4a413c4bb102e209c274885685b70acc16d4c0b820630ea5eec5e3031910fe02e8eae887b10fc30b843c8f6715ec5ff87b3048918762bd861d18c52f5e2f183f6979f047c37d4bc98be613cc3004bc185f20b625d5c36507ed19d6245811f094619d431b4ba380f6059c28281948e8b1d1437c42df85520a9c16f8288973f021c046844293cb134c4f24b9d82be0cc2001c0e100052d9e2ed85cd065d2cfe12482288fa317bc3e84a8b9516372257cc1dd1c95244e711891317890a6601981a90531125e24b83a895d317ec755468d8d1a329a572c4fb167d2b6673b8a1a841339441044ab199960a0251cc08d14712aae0f78344953b2a746ea8d7d0526371a54eca9d051a0a546bb4a9d9ae60a446e14a959b96360414a8dde9517187c6e54a7185820a02522c1e502dd2906632818302f6346251ec1e71c9528e61cc803294470d9c1b089d68cd30d843344a1785920a22506c5dd05b1280e198832d03d605ba4fbc5e719411f462fb87d0826b176c2e68c55026a0b6426d81ed025e05b23fdc2f30ff50cce199832a821f0cc408785de93cb17ec65249cd825e00ca4e4c2f705f200ca422c5ef0df20db442244d385fa2722265c4d30996177a4e4c2ff0065244e2938b9c921317ec24c82ff0bbd240e28e8def006604c41a147e381461f8a47bc167065523d62ee832c8da3179c36848ef89ea2ac2465ced7120614ac47b4107820e04242ef48bb85fe0cb2341c3770d0521be1b38e588fa71f4c27584f911f9201e27988f08e97009c3a547d396de13cc47746c38d861b2a345c4e10d16136a3e8c5f517691dee514822d154d1de67788e2a8e9700640a68e2c8ddb28bc1168aac8d3f3a941f643df9cde210a1d8c48b1b2d) (ReplayFast.packedGroup 6 0x49e22a8027004201b407280db01ba0f346a880b91a96017c0858d470102043405a80fb024e35541ca816909aa0dfc6ae833f03aa3a140d24395824e3554072802f0339049e05c8d4b0af6009c010806d01ca036c06e80b91a9602d42288e5907e233ba072c0b91a9603942078d4d088e017c0858d47010202d41ca8d5508ce118c6ae8d5703aa143435c85831e0e18f409383dc872b02e46a580e5081e353410884470216351c05a8c630af61a1c1ca86c903aa19bc6ae838f08ca355a072c3cd1aa2396467780e50702353a207c4470172352c0858d47016a103c0ea8d5d08ce39646aa8c8f19dd103e22380b91a96017c0858d47010202d43678e6d1cce32ec20784631aaa15ec731866f888e0f1a207c10b1a8e020405a84470172352c02f806f0cde39b465d80fb005a355c34a8289067e069420746959aae111c04080b500be3c1c0938e6d05ae32ec2bf83dd0a1a103e6ae84671aaa15ec75643dd888e103c1c7838d1aaa354c1ee83d919de19e65ea8074879b0084013806d0cf2042c6a381d30172352c02f8081016a32bc3678e6d1cce32ec34a84bb199635542bd83cd00260252665c4d91d851a5676180b91a96017c0858d47010202d40e98caf1cda32ec3678e67005e1a546aa86778af619dc04a4caf821a042c22d845908aa35746aa8d5709aa1f2233cc0dd01ce19e406d40b98172355466583251aa20084013806d056219e455c80da8cf335642308ec28563095c67782550c8102e666583251aa205a4017819d08ce3b0a05ac02d05563ac41268eb1017202d407d82551a9e0ac46a883251a8a19e40be8cae873b00ec1ce81549d63352c1578d4f05770aec7394bd58312356a2d7c541089a039c2108ed508dd11d66778541089a039c1ed8d531d62191c2108ed50b5d1126034854101ce07540ed8d471aa202240c48eb10c8e1084224846317aa353c01e8541089a16c423a4eef80b6150422680e70b1e1b5c2d784491dab108c2714c3f857a131c2bd8c3e9cff017402f8e7f1a8903e6227845908aa35646aa8d57011a03e2657cedf02a931462bd8c508893039c2358d5717d611242374c5184aa352a1fcce6718ad073e1ed8d5280db0fe46ac80e700da352c0e78e5903be07846778d45195e3542073c0e71dd50fe662883f919dd314662881e11aa1314662881df1a893b1e1f08d5498a33b54763866b1cce01b46a581cf18a203ac0728d4904b6353a767c225051101b60368e5903be3b3c6774eed81ca3bae72c8cee8cf3095c677406d9cb233bc036824f1a9e039433c8ea71d8d01b66a4806d1d5d3b1e0ef81dd1a8a0f2c6a3406d9cb233bc01d81cf01ca3b1c31e86b303c2354407282b100da0dcc145828d1a9a0cfc1a44edf9c4a190c03a4edb84a6352276bc44d044d3b560ef8ecf82fa3512761c61f1ab93ae60f581749d5f09546a74ead871e0f1a72cc3e91cb23552007c1d700ba30bc73680af0ba6003c04a4c2f801600346174eab859639ac6a54ea585560b0c6a58211187f025473d8c3e98bb16c462e4e999a8a0c946a842ad855a0a340364e5b80f2037472d4e93830205f46ad83fb19dd3a3e77c8d4a9d17063c6ad4e8788b235524dfc39b137d39fe1928d4a9cb339641f9838b1aa539de07380709ce70e046a843a588ca0e921cac083072939be1fc8d589cd739ac34c82da9cd715ec22c8cbb0ba60f1c731c01318c5396e03a8cee8c83353c15980e91092352c2d882531a9200ec32080709cb3095c12e8d4b108a352272ac57b07160f22728c44f01ce16c434980749107220444184f5111936867158e3d00a605226b0c4f909f62dda6afc90f113e23ac48f84f5153919962af857c85271994149828d1ac119966af82911b41198e33186649c6b134c3964e2382d6386e2fd84de9c2b385470d8935024224b270dc11d023e26ca70ac89710ee04944474d998a3e10ea317c03d0c5d2fae5f58d99085235625f5c42b084a355a3e9c7d312522fac27b8b9085a3039c1688784856f020c15b4e1380aa053a3c2c4250f0911d607384751daa3b1a6fcc887130a04844aa4df79476271c1168aec835704440d54df3828620623d2c7a50f7e0d8c3cf482f824a129240cc51d1c59205640a84eb09ea20ba40ac81509de20626eac46d0a91373e1b38091024a06fa6c7c48909d6128a692c48b023e128a3b8c3370ee133de2368e148f4b0d841b387a48de31bc431b4cf5819603241bf8cf4887f021c045863e856f0adc21f47dd85260a446c741238e6e1f740914cf38e6e048a14ac29510cf219c679828d19ed219e14882931a49219643385a310c934b6045886c9a47023404582ee99eb021c0458e7502460b8c35f861105491cde04580890e6d0a5667a8d23052a34b26e5c12d02c214040ca469b9c061fd2077c27b18d20a9c07780a68c8b191434d82da9b93169445c4dc78b4a24626e2c3810659370e1f284e49b670f4c2704d9f955a16945534d7d862235f26cdc27b10d9358e45c85a51179185630a860f1ac6036a6cbca930b4a2a5a6c3cb930b4a2e326bec55f0626336a303c5b10c0d101620280729077205c41d4d638a5e30da69ccb7909f623b266ac4f509f224424c5c98b02422562667c4f509f22452665c02d0499331627a8988997313e447c4cb7924a0484553435185da09a41a843a5874a15da653c1070065))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ca02fc06700da01bc6ac8ebb1aae02cc02f8d54816701bc093405f80de3564033803f1cb233bc036805f1aba11841098d4d0b0602cc76d405f88a2021401f8eed1cb233bc159805f044e00ec76d405f9cb233bc007806d02b2076c0ec8d511a8a017c0b6863d0c5101be0378d55007e02c61678e590c8233ba037c03f1dda3964677825302ae35246ae803b089a16c40cf80b8807f01bc6ac8d4f033200fa037cd4f07c200fe6aa803f04aa352c1f58d530716211412d8d48807f01bc6aa80eb00da35640588d5701ce353404582190cb6352c0328d451cb233bc0d182bb007d068e0eb8e7281cf35540758e5919de35640588d57081a1b1c733825518ae352a058cd5900de01b4046865b1a96355415e8e5919de039c424406f81d6355406c80d3019a3964677806d04b609546a48d4b0076193c3438e910d9218f473b8d59016211746ae8d5708a62ffc0378d44833309546a581a3057a06620d2c46b17d60b441c68e770b4218f42c0840a834701a472c8cef04b6352401d82551a96082c03682191a9a0ad473b863d02bb3a4411f40eb84aa352c0ae8d591cb233bc12d8d49007639dc31e8e9101d639ca0cfc5410d2639da0ccc46708c635746ab808507b6354c1f28d5b1cb233bc2248eee82bb15ec763415b80660e5c1cf8d530f0a355a0acc1d903b63a620abc25507ca119c6a78159033a12ec26c8d45161e03e431e86471d4e10840ad80bb0b62055c0e74159872e354c01e839f1aae16c4168411381ba01c2085c2af05ae174c17240b79aa600f42d882d11aae02d632384210f920f6c6a985af1aba13646a285b1030a02ec0ab40b380760acc776884900e2352c31e80670d1201b4159826d109235341098d4a815f35345fa8d4680df003c03684bb097e3a2c0b7405f8d1201bc02f8d4c80df11547578223059602141678eed04a6091c1928e7f1a8a163c0e88d4706ae236414480618b360aa202fc5831d5e09b476d405d871e115474483c700c202146288d4f0c823bb46ac858f1d12076c6ae819f0976068a007c02f016e355402e8d47001e111c22b8451089635746ab8d5906ba11f4636400f801e01bc6ae80b71aaa042c6a580af0225003e0ac810b1a9602dc6aa805f1a8a02d4059857b001e354416282c91a9e35347558c571ab21a1c3648bff1caa355c29b8d52816705640858d4b016e355402f8d4501f602cc7768d4f058205746a6866b0af60fe20acc06f1aba02dc6aa805f1a8a01b425d84c31ab6056407380af1ab2036429a4159816e35540858d4b022702d40d2410b9cb233bc08582c300de357405b8d550c82381c6ac410b821602dc1588d548223119470b410b80de35740108027012e3562057c021004e01b406e80e701b611846ac406f80de352c08582cb00be35140ec80b71aaa131c02e8d470226044405a80fb005a30ac6148159015e020c0428d4d1aae0d5c64d824d0b1a0c9c2ef410b8c3e3542037c06f1a9e02dc6aa857b0216017c6a281d9098e02d407d8199185e02ba085c0b71aaa017c6a280fb0582353408580fc80df3bac776805f1a8a02d40ec8ef880bb01bc6a78eed00b901be0d880d9016e35540378d4b0af6017c6a2806d058235341088ea5187e12ec261805d1aba356c07385351ab106c605b8d5500de352c2bd819900bb02dc6aa845900be35140e880b50102017478386c90d9e399c03786771a95066605b8d5500be351407d8021004e01b406e80e701b63564230845d1aba1aac6ab406f80de05667768eae80df020402f8d4503a202d402e815900de389405b8d5501f601b415880af01fa356425d84c31aba356c230853482b302dc7434157807a039c16884711daa355a072cedf02ad02de02f8d45016a03ec05b844708ce118c22f8d5d1aae35640ec808501ce02bc26080b987ca356a05bc05f01ca389432183e919de02dc6a580b91a9e03e458783d90d52354a07cceed00e902e603680b9058603e205bc3e919de039471286430cd6399c05a82e502b2353c05b80b882b302d414e40e580be351401780e503b2357472c8cef033a017c6a280fb09761334587815881cb017c6a280fb1d26055205cc05f1a8a017405a80fb005e039416282c11aa235340eb8083017239b4073812787c23562085ce7b18ad0396010802700da100205cceb70cae057202fc0e50cfe02e402f8d4f0586352c1608d4d021616b46aa410b8172017c6a7810b058a354408680d9005e067426a8ec281cb042c6a380b900be353c1628d51058235341a382c31a96084406c80b5005e18ac138857f0b0615dc6ab405f80be352c0858d4701720b2c6a882c71a9a0d1c77681b11db5017e776805f1aba116c0728cef024e0fa46aa41279cd639ba072c0e50216351c04080b5024e35542bd8198824f03940858d47010202d4113803d039d017e657805f1dda039405c810b1a8e020405a802f0d9e399c0938d5101ca042c6a380810172036401786591aaa15ec637412781b20b246a6821118c619646aa40e5817203640858d47016a00bc05981d503a635746a88e59059633bc6a586591092355205cc10b1a8e00bc07280b91aaa049c0ea86591ab9049e05c8d55024e355c0858d470102043405a87c909a213541ed83e107d2356c6ae8d531ab23bbc67740b9804e008403680e501b602e46a580b501ba069672c884919dd) (ReplayFast.packedGroup 6 0x2c8c1a641d786d60d944f0410b88ca042a0eacd35084e34ca021c75f1b59010601b80410086349a0e7cdf9039e047c09288b8839f23b408e8a6e838b03b405541c38c4618620dbc4e307fa06c622e835c834b035c60041a3821233220cfc24b06f623da0ccc3650de1063e08281ac83070134675415d820a07740d6415b81da056602680a682af00c4635828682ab0efc63041278f8a1a5a089c5b90df504461798e4482170e642bb40fd805e007c0a340f981f2047c090895681f3262408e8a72816f20b405b84f909f62da207accd51a7103ae0468465173103a62918c0281cf26ac08e8aac817718441c340b7905a02dc5d340b988fa383a05bc82d09ee2dca05ac0b51b06060c68b40b582f605f468340b3972e149c5df40b197362f0a02fc36b0de500e605a891711e613a44804035832e0cac03380b30e5a077412982570496095412180350d2e05e40d68e81005e041405883870c22188c1038e2701ba334c076835d18d2108c22283ef0776001c46580b71a86360454a8596806b02cc195806716ce077412582430492095412b82530e5a065c04681b503fe07f40e181c5038238f463680db070e111c3088c9d00be00540d48417006600d402c83ef077a001c46580b71bd200e46ef40b78cc602dc05ac0b51dc623a205bc90d117e23cc1b3800e816b13d4473405f83ba0ffc7258349005e03ec1ac835b19ae0eac1f78e53016a001c6af805f153a1f4c3fa86fd08661af460d81d7052502d60038d5f00be2a743e987f50dfa10cc35e8c1b0526219c35882b681670bec17f8af881630bec39683870c46389c29d40af8b9e1774197405f9146168c452403981d20acc16d869905ae2a2c04f862d0072017a04fcd430c3e34c204ac2ed06d208b41a88269052e06dc18b408386d61a42038c3bb106501be246851480db13ac67340618bc21cec188870a80bb0d8c527403f8b32167400a403b8c26184421d844301e20292009c1dd15621ccc0828e48801f17946ff400d8b3a1f8a003ca410302062463b4005810e027c14c40018002001407a82b31a9d00060038d45000a037472c8cef000202ec55c8e8f001a355472c8cef089a01c2006c00508962ae2000c0071a8a3964677817d0001002e0308c9a8003001400980071a8a07446a38001001a352c0058d4f01ba3964677800f007635341568eda807707f45fa40138002004c0038d45000a037472c8cef00b63b2a009c00f00da020c0408d4d1a8e0d5c725400d9cb233bc0038d4502fa0004006863d1d223a9c0038d45000a003c0fe8173079602ba006ce5b0009002e07a80048003001401f800501ba3964677805b000e35146a881d7001639b42e9858f0c7a00041728d4a8003000472c8cef001a00ec6a4821b000a0314126400d800e35146a881d71cb233bc02d800501ba3b4c005cd51000e351400280c11cb233bc0078083010a002c6a68d57001a352410e83151aa6004c31e8ea702fa3252009c0051cb233bc0738ab8801b354472c8cef000e35140be8e5919de002c0038d4503ae001406e839c800335440068d4b002601746a9800f0106353411180851aae001406083151a92002c00080071a8a075c06e8e5919de0e74587805f0c7a3a9c61c84bb07b2355407e8d5d0a9e044202fce5919de044c002405d8026002c0038d4503ae001455c80071a8a3964677805d1d4e05f40aa405d9cb233bc31e80e68027001c6a281d71cb233bc12a8ecd1a9d0036003823d0655001e00280f5001a001c6aa84d91aba13446ad8e5919de353c02e8d4b000a037408586db00263564226854108de0f6c5908d531aae02d4073401381ee0012003cd4f00ba352c157800d0976001c31e8e891d2215ec04a80130791001e72c8cef1a9e01746a5800d0976001406e80071aba133c33c4007855e3964677800508ae2ae473b82e5000e1a8c343405d9a9e094c6a48e5919de00ec002805f157100fe07a8d4e801b003c036816f0402001672c8cef001e01b401f806f1aaa02e46ac800d000a119c6ae81d91a8a017405b80b11ab61504728405d801a01bc6aa800508ce35740ec8d451cb233bc007806d02ee06240b784d11ab5001600680b91ab201bc6aa806900ba352c01f8e5919de01b40028d4503ae354451286071a99001605b80b91ab202cc0378d55007e01746a582af1cb233bc007806d02de05dc075863d1d2208fc12280050f92197c6ab81a51aa503ae72c8cef01f200fa05bc00d017235640378d551cb233bc01f805d1a963bb40758d4503b235742668d5b161e01d41ed80b681d702e46ac80b300de355402e8d4b007e3bb472c8cef09a213646ad8d5d0312150423a810b1aae1b6c23783db1641003605c8d59016600fc02e8d4b055e39646778eed01d6354c01e80e7044e18f4006815c81d701bc1ed8d5481cf00f473b40b980de3b1a059c06f1aaa113c09340b1831e05ba037c03f00ba352c1578e5919de3bb4424405f9cb202cc677405d80be00fc02e8d590b62113c1638d4d01060b2c6a882ab0196019c7768e5919de01bc6a4821b016235540388e5919de016c00781db1dae163c01a86d702b502ce3228e7680e3055c6ae405d80be00fc1638d4d01060b2c6a882ab1dda396467783e107d635546a98459071600f403882270c7a076c744805d1aba0f146ab855109760442037c03b051a)) (q (ReplayFast.packedGroup 6 0x1a841fb836b0f5a210c3d744d98eaa1dd43b98ca50ea112865e487e488af047c06780c108ae0fac335869c88af047c33b884d00c6019c130822b08d61a3c22b8549109a15ec290854688af1bd437b86ff0dbe180427a881b1086208208fc4a10d2619dc034806700ca018c32f8261040607fc347822b09b21a4416c87330bba174432e86590c021ca437f834f0d42047c22b8843100919962cc85190e35047e3b9881b023e20c226cc623070e0db40ff85e100d2018c283864f07fa14841d586650f5a13643ca46658a423b842ba44a18d2619dc034806700c6213433283fd07560984115868f09420eec2e4869509f61a1a34ac6010e521cc437f84b70aea217c6ea880c8943213434a84a10eca206c27d8e030ae91286032806309ea180439486ff069e128425385bb022e15cc00387728d1f17b434786988d2b197c426806500c607e40ca81170d2a13d436286e3096610dc3988601182a16dc2b9885a8d2b206c3d388210f1a0dac37985f10af61484426870d09ea101440d88210f1a0dac323466587de139c349867700ce018c34a81f90a0a197c130822b0cca1e44418805f0f511996115850903f2139c2f986010e521bfc1a786a10d461a7c71e81171b1e1992351c1930e651a863ca88430f2d1a7e30087290dfe08ac34f88051086200a34fc4570fdd1a5634a8693019e030434ec657040d1a5627386930a16214c3f086770d261a5424588530fd11a662f887f28d2b213437c86950e5214841a786791d411a5637c8731096e1512349c6770d26019c03280630042005c130822b0f9a1f3c42185f1086e1cbc30084e70d2a1d6400384fb028e07fc42646938cee0cdc3494695840619ba349c69304061a1a349c66f0d0d19de33b88728d23008400b81ff04060522336c5010cda317a344c0650a0a3192343c77d0b4a1dd233fc827107519e6034806518b10b0e1b282c28583122c16046778b4a21a232fc06700c60b8c32f46598cb21da42758764879b0f3406842a981461674154466f80d201940688c45190519b609e83cc8cd7142409e8e948ccb20842d288248cbf08d4130465b89fe141c068465989f213cc4094657828628344cb464f8a2e1b52323c5e30a59143e70489bb06d6254a04ac6fd0e0e2c142878529012919164a08369138119062f987e48c7f0d8c1b289428c6f0e441ac46338a12172609e8e3d1d2a048c3a385dd0c6617221e4c2c907911726168876d076e1722319c2f70e8d18b628e8334823f047c6c7462b93de27fc27589f08017002c150456983361b42042ce830ad22a1203fc07f010a35aa2f2c5e30bca2e1a314c5070c4f145c19a42d39bde0c6a05bcae905a500e605b80388c332fcc2d18bf08c0f0e5c18f45c99bde19b22dfc4f512b9010e3af80431aca10ac6da40b98b3a02e22d9c10918f5078e0f1855a8b632a6412b8b2a8b5f0d941b089588b5b166c64e45979be22fb45dd84e91725163e5ef8527175905fe19b8a9e81cb05fc072458184f618fa2bfc23505a915ee2738ae3102d0d5627588068357079c1aa81aa81bf037c42445698a5629e22a7c5411cba185c24885e90c060d041128eb5072d15062b38569072d012e031804b194d14de1b089308a6b185c17845158002364c1488d9484430884517450d8c2e0d02276c0f91116049445e44d986d63b9226ac36b13a5134626884d511a613ac46344d589da13e457044d1918a2b142798ad2899f113c62e44cd8fba0002261c5df05b204244df440593e2086c4fc403d8cf600f420244c1875e33a460844418882319c21d44bf8146167466b447584f215a459f447184f208a2230c495028d0f7624a83dc88bf1424038445d8ad208a222dc5f50a4a188222bc5e31755114e2f18ed08817102c394445188da16ca226c4f50fed112e26980330ad2289a224c5311c4510ce04382a0881f045c5d141db8336076a065c0cb09a6103a210c231046e00ca207c5fb1cca38d2206c4910e81102e1a787f6880310044c5811f023a29d2200c8f3111a049445f40e781ce24aa1fcc4f915c90fc65f684f717250f76050814687b3095464d82a0879b1b6462143cb809209820fbc1f715210f262e885c90bae177476743c7993e0d841b48972878b0da41b28a4a821b043475c439d92d625444b58365149d0e5e096813b00650e562f886648007074c00142d18a120b4201bc03710710e3e2808c808427019c109415b8392056a0aec1c102b90e362488c0483cb079472f410f85fe043a1bfc5e10e750d4615e87b2869b17ac3fd431581da1ad2144c2bd05110b962e78c7e856f157c27582b685b70ebc27a89e485af148438642b7856e311a0a9c48702a602ba168c13b077a0c7a163c5e50df50b161db831c8587066c34f42c18bca2f3a15dcaa90b4a2a8a136c26d0e810ade661856e856b0dac1f142b1875e122408f87e6855b090c123828e853b15c43508256852f0a4c5fc85a917f50a4e2d185a517ed0a3603f805b01be313a144c4590af6189a138c51b063909b6702855a84d31384081868a84af0bb41b08316848b0984121c2cb049908fe31b873f0f31089e1ba82fb0e39044634b82530221086e10d84f504431694514421b8b4a27d210cc22d0dfe1a7471885708423179c27b81210422179c0908220842316fc37d420b9c361fb40b48b3083b739043a486af0dd2) (ReplayFast.packedGroup 6 0x13d426247699306363c4c7476586d225923b0c3bb08891d7e1de805306691d7609e82c5028e00cc1db82d2858b14241a18509058a0e5a34ccb950d311d6654884f514d91d5612382a28e7b13d42778b6e83d313ac56b401d803a08c461d416582ca07a464145f18b7217c474d873d157d0c0668f83008e7b1cf457b46f78be21bda3a8c8c909f22b22059c0b30a4a328a3a3c4fb12311cfe39f893d06ca276a39fc36b06c625ba350cd6714dd079e57784f5159906ae6b086a082a306ac0f3815105b11cee55b84ef1565195e0a1865705b21c761de83b7089d1a2e2ee82f90d151c6671582d5027e113a383c4f913010a0e06a82830d970de4365470586d60d944d746fb86ce0dac4a246f78be62b6a378c33711990a9615282a28a63290c19b88d084db14c413646e381e233f2322c9cf06c62af2295c6450a560dac4ab46c381aa0de436146db86d60d9c4a346d986d6361236bc1070291030606083e28a570c141b3864481632e6c058852b17491b566678b7d09f623c2368ca630576100c54646cf97a22f92364c0c501b21212363c617066913f607b84848893124427e84488d8b13fc26f81ef1d791ae62828db282c70df40b146b7962613bc58a46b5931a2602152ccfd05491abe58d84f311a919ae3358cb916d51aae44288df0122227a354c6a916da13cc47646a989f213ac47d46a389f613bc47d41b986d606e2350c90f09ea23aa34fc3b708ad1a763ff832a8d3337ec5de469598160caa349c10105e11a464658337010919de1de805886030c045bb416382c60caa0a2c1450ced1a3e28d83bf06860c741dc8396877f146c249813d072e0efc19a40998132036a344ca4506851a1e34388af09e6299a343c4eb09f222c2341c20501b519fe17d8375197e342233cc679174a13cc48a467989f613bc47f444b8c06112a33bc133006519be246852b058519b619b88ea8cd713cc27588ea8cc30cdc44242ff85fe2e720bfc17f1239197e47c833714f5197609882d2821f043c501465b87661a5a32cc2f51c5608e42d387330ca304140a446418756045c4cb461d88de136230ac36d02f1181e0f085d38e32081a136c4910a2e09b2206c4fd081909b661084fd04d9172611682568b830ba417080da88570a9c15044258a3a0d0c24a85b6842b010c0be802180420854212842b19f516de57c81cc83d707ac272454f8456210a00bc0170a9d0b4e00b82d2816f005c05b457b802e181a2a0c0170a81112e00b844a8987005c2614421802e10821cbc017072d032e00b80ca81d7005c07541a3802e068a105c0170415001600b80048aab005c75d453f802e38d229dc0170c29132600b84c889b3005c74b44d3802e1db214cc0170531120e00b8a3888df005c3414457802e240a227c01713910f7e00b84d2879b005c32843b3802e3bc21c5c0171cd10b6e00b8c90857b005c3f842b5802e2eda153c0170d6d025e00b809683ab005c33040db802e036a0e3c017090500ce00b8032827b005c6f7411f8abe17e41ef40e3845a0a72069c5bb182103461d782db0b6e16e4382856e819f35ec61140c19c72095a05ac59d01460a9a034c5df00cf005c0e340658256018e00b877880bf0ee41384041802e04fc4e64023820605ba010c1d519f1005e02f825b0046019c00b80b5027a0084020814d01a601a403280631c5603042ee85d107de034427081ff1c2e33346dc817d1a85010602f8c170081019e22b8041076602d43fc87e109f2019c02f82e30ff21fbc3d080cf0fb60d8c37940cf80be010412d826680cf010405a813d045638ac34b85dd0ba2034403380cf109a142c33c85210ff21a3c38640cf83fe008a033c041045638ac2ee85d101820344033802301a6033c034806509c207fc29d8ccd1892374c30e8de281a302d4011806900ca139c27081ff0cfd030671585d10bba099c05a805f05c604f403480650f021d543b0868f06c61b3427384e10cb102d601180b50cb607fc1e640b580be008c0a18c168047017c12d8041004604f4010801705aa38ac0a485d11941010633b8457066e017c0338065056a1ee2011c05f05c60e2c33b845700460cdc3ce4023802e008409e838b028e115c0328063000e196c032806700be005c010813d0716051c22b83810656018c003811f016a034429f80c105c60294616800101c6136401183ef0082113c23785c10db6341468185d3057a316a26cc0910f11128619b82ba88af04f4343402380be0b8c00b802304750e2e1c583b380be096c34b438b827a0e2c3ae40df857a037a1c5c7f90c82017c17187890f421f941b584f30d990b5e1c583b2856b0e04195413d84060b5c33b805f04b60ad40fc84a1027a115a250c20305ae139c33f85c901a104f637c87290bc2128409e80d08943008400b878d029e099c5d587fc856b017c12d82e304060b5c33b81f9109a13d437c8729069e1b7c15a811708af0b5406842b58bc221043d482b50f210b5e101866d05ae1a2433688530fc10b5e426867700d2019427a866f08ae0b5c641445790a61a6202fc05f0d25047e06780c10aae081a02fc11f00ce0194031865f04c208ac22b81ff0406155c2a88ae309421a4400387810eaa1dcc3a8865900bd128608f84570aae15445718555040607fc031806704c208ac32f80650cee0fac2f0831d05ca136425087290dfe))) (q (q (ReplayFast.packedGroup 6 0xf541b18aaf1baa2ada0d2c3ff0072045c1c28415052e1be4394834f0fc20ad40d283630f650e1601c850b01522a740d2880886b738ac34b812300c601dc1fd85e684bf38ac04f82d50d2e048c03180770bba099c22486810c261c741fd831c827f04fc20185a117a504fe5c88bf709822fc204fc25f00c738ac34b812305ee0be416a811700c6098412182470c72093405d82a30cae1c6409f80d501b211cc0e48631013e142c01c8a9d052e069637b89c30e1212241d889fc813f17442ee83d10ff1024e5f38b3514520d8c0c640638d2e048c17082e900c61c6404f83cf0125027e03186571c56027c34b82d502460be413382f70e3204fc2f5850b05c20b8c17485db0bae17740d2835b07520ed42cf838486b70e641fe81f10aa9069614085db06b216640d2848305dd06962ed85dd07fa0ea40d28554813f1a5c17082d51c56048c0318719027e0ba42e885db0bba0f442f383ef0752027c04982e788220d6a15ac80d15e62b441b1844d1649027e20b809383e2036a031c2671c560bdc17082e305020ba416785d10d2e048c2ed85dd05aa045c7148e27040e07ec15a8093047e018c3e483db07c210f404f80e90ffa0a5c2f086790c76169434540e9887a085414b84f309f62d2a04fc2e7055d018e71585d104ce0b5434b812305c2389c15a81170bba176c17182f705020ba410381fb012608fc074824d07020be404f8039028a1c7403183a91d520ff204fc2e305aa38a434b809f00fe1f92074c26705c638ac34b812305ee0be42ed85dd05aa139c28584ad07ca05141d483ff100e234c40381d701d108fe2e885dd1009024e4f582ef034a0ffc271809307fa1394273860b03ae03a4480888d11b6245c11f890c81d303a4409c9130b4a2fbc5ee8be681d32eec5f680e917b1203650c89f90e06283a404ca1b14221c0c4fd48078ffa1f82305c7e10f12169439f42e785c6178437c87e10e52182c17348059b86137a401c37f052d1ff63c482e70b421cfa0e5c1cb07051fee2e885dd0ff314e4272463f91d608545a042178b36085a0ebc63f03ae25d23f9c5ef06a70d4c36647f1887610f42ce8e708fdf02ec73884448d970f542f783528c731f6c126447383f62f040b6435b88e600bc1ad44c781260b72213c4170751063e14186050bd6089460386cb031d0d4e1738ee90f210d460ae86ac85070bd47058283031d0d0647f85a311f90ace59b83411d3e02ea157c43d1586085446942178176056c1a982a0831309c471382168303023420a84d281c311bc1c882ee81bf01fc06f81890302344468a8d0b1a26346c67882af01c218e20c4cd371a32350c69e84c706a1037e69481811a1901fe03f818902fa36c406f8d6880ff06240be8da280eb1ac403a405b80fe37346e88d2b1aea36ec6d2842700b6074415947e99a8237846df8db70d6218ba3f3c41705b918c61ac82f1011a019a02ac0550dad15662ac86308fcb234c43d889106d60dfa3f1ce2b05ee09123f0c6f70d991f7649385a512411946173837e824f38f409386511a111f6e06280d5040d182e17183f70e7e16843c4441f8672192c3528d0f0c1634720bac2d9032a0be40f98174867b107c19e47d38dfe0d3c60c84a31039160e69785831a79091612283868f9f17ac0a4868105f2042471b825b0bbe181e10483868893181c1c340638a361ea41388343077204cc22480628e27154c38d46c181b21c4a35ece2b05b2014c70846b99c7a045c4d48b91099e12240828d0916720d9416344c18abe1302247c07b08fa123a089c1130d9917ce2f984ef0d9917c60d186b8891f0ff42ce87c908750f562f886cc850b35c456540d381a60a1215cc48f0d821af415c83d48ee71dcc53384ef14d51f363e483fc8f8b0d7c6d7818e8f5f0eac08b862c8db722bc27a88b48d17244423688e08ce32c2c2368b148ccb270c3fb89c489db2b24566845b158d06ce0d9899a81f313b407c88f08bcf174434583d1089d09de09e82770ce111262ee87ae80cb0bd403240d189ea034210cc367043109b6224826c8bcb0d8c36d40818c06199203fc08100fd0f262f085e486a70d4c1e4410d86460432142c5e7050916d62f38d7c822716d408944cf85e63682159c2b3099d04d62ec813481df166c07747bd8d5223d23dcce611011136673a84d88d6b1ad427a84ef12fd13563dc836509a91ee64b48363126905c63de8bc102e10b9e173836b06c625c2173c9dd06ca24fa0d9c979019e261a0c8c57f0dde08d417181b319360644130409b8b3a026c17347b38b462aea1d9c7a7192505160a283b305a91ebe17b814502aa113a3d6c55d0bb63b642b845b98d9a16e43d644d3889e134a3d6ce2b05b208ac08b86f3058e2b2a32bcdf30cad1ea62ee84950926018a3d3c3bd076e051409e820c8f430d8c1b38a548f3b0d8419b88928f2f25ec1b589ec8f2b26241b589f88f231e444b6836b13b11e461b1836512751e3637780148f131e244b9836312811e261b2836b13bd0c2e4648337147503fe18580fe8f0b23742798b3c8f0313d450c44d389a600b4031406580ca1cca09cc23902710d561aa8b7109f223fa382c705125a0d8c4a347518ea213d427d88c483d31e040f48ac88f0313d42778ac48efb2bcc27a8ad08ef328ec27a8a348eeb25541b589bc8df71bec4d6477389ea13ac53c476d930a) (ReplayFast.packedGroup 6 0x4fe3a68bec826b00542b383d107de125c20b81fd08dd040634588430d9e1882062cb2d06c6287a061c04b047208d46798233034600ec02083d1028610440618135027e051405d8c871c42031406c846507e204041ac8292818b031414b41458c9a1b040a240c58456075415980c501b2038405d82dc83ab045c1ea414598fa137209fc0c30076050c0258239046a33cc11981a300820f4409a822b028a1d441e881170df21ca437f834f027e125c1d58575094e2bec5c085a1170504fe64384651c41030e0258239046a33cc119803b0082050c2088319022e08ac2f584e7018604fc1c882970ace0f54177413f89ce068c1e8811704560e1c05d8609039207ec0ea85cd07ca2c242608497076a0a0c09f8ac2898305e4273811707fe0e6414183f50fdd0f9611582dd07ab0ffc20a828317da2e4c5f98b6517b20ebc3464283856a0f546ea86f50dfe0d3c14143d596a61c0c5a442b596fe2d6c5f084c117cd0a0e1c282831086247a141c38510862f345f08c0f170d07561cd8c3d09ca381c12e82ae8187139c025823519e608cc01d804107a2050c20881170456051437c87290dfe07542e680c306da0a0c1ff83ef092d0a0e37c87271bea1ca41a786ff0bde1b342bb82b48187139c37c8731096e1ca41a786ff07a2045c11580bb02f20724061849707560ed42ba84a715f62bb46ea8b4081871be439884b70732030c222846b0a9232b457840c387fe030a0eac04b046a08cc2f7823919e6068c01d804107a2104418c81d50c9a1b0463e84e483ab17ac1c3860903f6177c27287ad0a421c345764145809608e40918233034600ec097806703aa0f4432b8411022e08d4115814506da1934360839105de27ac1ff8e2109ba139c37c83d50e521c9c37f834f1bea1b2c406868b06c6210c599414587a202ec0fd814509ba1f9c710414587a20512061c6f907aa1ca40618730828b139c0bc811707de0fd437c83a90fde1ca439883ff07aa030e1a784b70c8a199406183630a922ada061c66506c619c455b8701156900ee01d804b063208e40a28149020a17f401c8123046608d42f580c30c0a0d44141835f0dae0db42c683e50daa08821f2c149020a0d441bb836d034a00e408b83e507561be43948727069e37d425384ec87cb0f2401c83e50a470f340c7ce710879030e01d81450096104411c85fd0bd6112430486d7009600e4061414580761044091804b063208cc11a85eb0f5204cc0a283b70a460c742fe86130c1a11242ef8567031d148e0998123009608cc0a287a90076104411a82390a4617f418c85eb0aaa17f422486090bbe159c14b4523807617f427381330246012c11981450f52104418c8235047208ac2f585230aab1814034818e8a47112430485df0ace1fca031c5a3177100ee091804b063208cc11a8239034600ec29181490d7a196408286ad034a0db4031855504421b5427bc3f10b4a24945c684f717cd0fc61f8892a8dab0b041e486d88aab0f242aa84ad895a1b522aac5ef022e08ac37c87290e4e1bfc1a78df507ca166475e85cd05ba0ffc36585548d172e143fb8bca87cb1be43938df50e520d3c37f85ef022e08ac365863880c7148c02583c909ce00ec11c8149020a1ab41b682350cb20c6435e81230466068c08b822b07ca018c2cc868b04421b64160c5a5134a24945c68bd306d60b0236cc9ab17f22f645f6836b0bea390a345c6f90e521c9c37f834f1bea1a2c365c5ef0aed1a2e37c87290bde0d3c3a2852109ca173416e83ff0aab20342aa86cc8d032d945f98bf909822e4a31cc6cd0f2a1e5c0678a210f762672031c04b046a013c1f283f507de0fec29183c909ce00ec11c8149020a1ab41b6831906be098c0d2802f0d7a048c11981a3022e08ac713835d0a7213942f686390442018c31dc5a516c2020c4d246398df21ca439386ff069e37d42bb86cd0f2e155410a88a480c72d940318bf30c6f0ebc5c945778b4a13b438487f70b7615c45e3455586d61e543fb89928a47012c11c81230466068c099814509fe0f4471384839c42321a01dc04b047208cc09184110892184c226823506321af4241803a895b169407a410b83ae3b92061c3c9046a097c3c8837f15f900ee2248e27029200bc309861104ba030c29c84dd1b3a0f6c1f0810b00761fbc31b8576821700bc1e4822b009e0d7416e84ac818700bc11580d50186302459b85230aaa0f6c1f58c5509ba11041ac810a8aab335c222835907c23152291c02f07920454242835d05e212b625687fd07c6164c2918b0718322bf2291c1ab108603d2256c6cb055d120e2088449009608cc0918613089a08e411a8e27089218443098149005e1f6c1158b371ce2139c1f783f5088a0d7417886cb08e7075c5838cdd15f911360998145076e3972208c25b00950fa60d381a4876314cc4658ddb0c96374a1c2cbd30fee2e321adcee91086248212fc2350f5a10dc04f41a586f21ab204fc72f07ce1be40eb406393562e4c36c8bd88097012c04f82d51c561a5c03180770bba099c1fd83f3034a0aa410b81c91939069622486810c260c72025c25f0cae38ac2e8835b0d2e048c04f85eb05aa175c2ed82f700c6012c03b80790bba099c1f983e9075200e428581170a6606940ab80a9070a27445708aeb15ea148c54a43858a661be43948731069e12dc3328a950162)) (q (ReplayFast.packedGroup 6 0x12a04cc5170f4e1ea4390404b8006188c2f58e2b0d2e099c2ee85d70ba2176c17b8cf5076607fc36b807700aa0b8c02540558d2e1f8a025c5eb1c56176c00185dd05ee099c34b8cf5076617442eb81ff0dae01dc026805505c2012c05482e119ea045c10281f501b6071c1fe846309a20262080c4f90f09026621e80988153139c34b800304ce33d471585dd05ee0ecc0ff82e10096045c00180a9018b201c0eb88028153020404cc60b07921a040eb8407096616941c2404b9c5617442ee8697040a140c13483d303ea036a01fc5030bcd00ee28a817b1ad236ac1488da68007000c16c82f9009608d471e8cf30472113c2ed8733046600ec0b8809906da0e44054803f0cae031206ec4850265031601c850b04ba001c08088d28153000c16c80990e6638f4025823519e608e41198391048600ec0b885dd060a1044224861301ba142c1f782d28133000c71e803b05b20be4025823519e608e422787330466031432b825b017605e40f881fd025e0a1c087850b013202a2097c289082a02a605485b6818b000c71e803b02e20b6402582350bba1ccc11983050fb60a04062824d04b605e406ec34300720ec412e8006818b000c025823500760b6471e8cf30bba142c38e831b04b605e201dc00305b20be402582351c7a33cc11c844f0e660f4401d86c1018a17442ee81ef03d500fe1418631147a3a8a01dc04b046608d411c80031c7a0b643998cf3089e0be42f3803b0ba20f442ed85dd007e0a1c06e82e1021f094c16640dd87a20fbc0f881fd092e0b9c06d403f8bb600fc06a80d9018b05b43fd403f85020a0c1ac86171d3a07c4725403b8ba20f442ed85dd00761b0463e81eb0ba500ee273822b00761fcc14b403b8fb60f44140835901760ba471381a101e61392001c00301ba012c08b8003007e04bc0a1803b0a1600e40da837d02de031204cc3b5079a04cc3e483cf013210f2080c5ef0c021c9c6fa80c30b860d02062c36d045614cc51e805b122636e46e0825b04a609740e88ddf1ba606146a1405b8bde18043938df50e520d3c37f81010e8a1694059403b818a012c1198239000600fc02d836d028600ec08785d90ad600ac105852102a212b414b41518e8a0a5a099c25d07f9043e01d804b00b608cc11c8003007e03a40a183190bd602dc08784ad07e2168c438410f846608e4074823502860c6408b822b026500ee025805b046608e4001803f025e03a411a839106da050c18c8117045617ac09a8067021e00ec27b814589f613d43b341359a4602da062c04b046608e4001803f025e016c11a85fb02860c6408b822b01d2031409a413f9c3e14e2099c5eb069a02dc2438d23026620a43db880b06c60b1a099c6f90e520d3c3e984a310450316273839106da17ac265810f052e17bc30086cd0e521c9c37f834f1bea1eb408085a30189043e03386310b3200ec08788291022212c2a68862821f17bc30087290e4e1cc437f834f1bea12dc3d681010a9211b440740e984b6002202dc0030bf6012c18c8253065900fe02582350006016c09383190d7a00fc0748039021e0cc42f6813e821f094c02540e982fa012a02dc05b000603761ba835080b7000c01f804b063217ac120805b1c8e173c2ea85d904a6043a02dc2410266000c01f804b047208d411980ad028a173c2e585cd02ae0a7c1be839102a20ca419382ad0c2e12bc1ac85330c2e012c2f5830504b606242d5855901ba01e407488cb0fd2016c325841f1bb236a43178dbc855b0c741d583b70066348c43282ad03ae191c43142ad8b4a19e214fc133009630cc32d83b7063a05e41278694850710543424145828a012a120c4e702af04cc001803f009608d40ab85ed036a04fe1b6822b03aa244c0eb8813027d075630087290dfe1b340e5c79110861cfa0dacc0b02fb094c19541578096000c01f8145863205141be816f02690516605832e807f000c02583190bf600fc35e813584a60cc2061c9150b4a244201fc003009608e411984ff0922389c01f837d040e010605f8539041500fe02583190bf600fc119832f02f2077c618844c807f093c6e2403b909e169442a4003809608d467982330076010400183e906320ab40618171028617ac1a883770c0a0e242fe83a107360e9c09a803f079a366209ac0390a160db42998117045604d40a281d51bc9051601c81ca826b14cc05881451b71000e06181710076050c025823519e608cc02081b508220c6408b822b0bd614cc09a80390bfa0a0c00183b502ae05f41b68009074e072412081cb922617bc0e542419bbe379c6c0829f1bb5072e48986f90e521c9c37f834f1bea15da0bec38702fa18241d340038bd6012c11983190076104411a8cf30082050c0618171026a0a0c2fe80390482000c1c880090526167c0e542938ace0bba001c143007233cc02081b5017607040e48289050e000c6ee8dd71afe168c2bc4003807214cc30f8ddb1bbe37040018d808513159c16e4241874e097412042838bfa00e42998389016236e467683a1073637940a283a702fa090c0eac2891ba505f628f80bb0392110a0a2cde318ea05f412e8d42826b030c01d81430a15030e01d80c30c0a012c11a8cf3063208cc02080150ace17ac11c81a30bbe17b409783e902da0f440a1811706a20db409a84dd0a4231ac0a284ad09ed05163a2874d0569) (ReplayFast.packedGroup 6 0x24399811704ce08ac00186ef0c6601ec0bb83050a66004c7388055122636046a1833d006d016e1da852280ab0db402d401385ea0a3c1a2827d002500fe004800305ea1cdc03283d102ca00bc3998eb30dde04e40d6835f068a0b2401f8043876a0604291403f80120bd40018eb30e6e019401783d102ca06b41a2836d06be098c31983c904ce08ac37780210006002475986ef02720bd439b8065005e0f440b281ad068a0db42f585670c061ccc01881a30bbe17b431983c9022e099c11586010e521c9c37f834f0c7237d4365402b801200fc3994021844218ec36c40098006002471e812b0d2e08cc1798139004200ac019825318160152015c02100121a5c1198e3d0dca00ac1c881b48057000c004869704b607cc0158063017608041bd804301b5018e2b3835880ab0cc42e68d228043000c004869704660bcc30181390bd617ec282816703e604d42ec8ebc8013000c0fc800300f60084004817509ce008400480030c660b542bf83c90456027c21b80e51226024c4218afc80130b642e885dd05aa000c09c812309a60f4428284db04b600241c386c118f9002630880088043000c09c812309a6159c018807b004208d402a820104b60e1c1c886c103260a0c27e80e1073e338a02ac02100aa0c6400181390246134c30185eb0c220a242fe83a680ab000c09c812309a600c41e881a30a0a002412d80bb0d82120a004c235000604e409184d30ace00c403d828903020e640044021800601ec01082e30b36012e3aa82608043000c09c812309a600c403d8021040201541708a7103e6036c00181390246134c021c417052500fe0c98002807707ec2704021800604e42698567006201ec30882dd03020e7c1cc819300130ff4364800785020d62001c0090afe000c10282d5047238f439982d903fe02941198123013200fc0b880430042012c1c8822111a6001c12c84d10075008603a80208087139c01080430441012e3118264804317bc11581d48013000c0ff802100960c6411a82330456000c10286230bd639c406f808100d6133c1e486bd004e01fc1b6837d06f6036c0e380a90a32018c39283810a4203ac2978009087a38dc26185ed021601d43f94063804201ac001804b0466037c04082350456139c28187f301d2018c2d186b881d32e4c49589ab17b219d459d40a9804201ac26780270006188c02583190d7a01fc1bd837d038e081406d823301be020411a822b022a02a409983d3052e01d407240a98006012c119802101be020411a859f0c460c6403586bd00fe02a4004871280d7000c02582330042037c04082350a2e0264046806b0e36167c1dd847d0fe101ae074806a81bf1cdc04c81268103000c040802100960c6411a8233040a188c07d80df099e1af4013811500fe0df41bd839101b6071c099846708c614d42ad40df8006012c11a86230466026412d838706da348c2ec8c9301be21d42d2886a81bf08ac06f852107d6193a06fce411dce037c3a440fb809608d400180810456045c27385070a060f24072822101f60b045b28b9313562fcc1588bba81f7223446d8199121903962f781d481bf1bfc0e5407f870e093c1954021800607fc025825d0041010e27382c116110086001804b0466048c04c82350042196411c8149020a081418c834508de020408a835f04fa06940e38605005e188c73886bd0bd6010c06f807f055d037e2c480df020e14bc2fe407f8bde17ac001804b047208cc0918099029200bc01082350cb2041418c835f01020454102834508de010c1e4822b04fa06940e382631ce21af408b81c30aa604cc1e982dd00fe01d430087290dfe0d3c3d6876911be020c44f40df8c2e162461b85fd020d01fe10a8233013208d432c80810bd6070c2a9813307a60b7408086010e521bfc1a787ad0ed218fc6928b508087162c0db8553038500860978003009608cc09180990152188c1c382390292041418c82350722078463882cb07921b041b68e710412042401786bd0bd60084290853d01ca0f041ed8435010209a42f6810b070e0db402187dd0b46037a021c07f0086160c32840e58006081431180a9070e012c11a8e71041217ac010854b0d82078429e85510a4204bc11c8233024602640a4831906da042435e813309ae1f3c2ef8587055e000c119812301320f2411a85ef01ca3b843d640e58f223b9206fc7891dcd010e27c84d51dcd008609780a90006188c1c3804b047208cc09180990292041418c82350722078463882cb040a1b047388209005e1af42f5802108fa0fac2ac81b107c2167c070804301be234a021c4dd000608cc09180990792010c03ac7bd0b4a0d52021c5ef046a043c3664021825e02a40018623070e012c11c8233024602640a48105063208d41c881e118e20b2c36080fb005e39c435e822b0ab6185c28c811506ba04cc178819d0f9e12ec2f682af02860d4c01088e10b4a2392010c02100861ac403a80e50c7a07440ec8e911b7a05cc6dd4143842a0d4c27c84d50c7e33745a2412f8006012c1198123013202a431183870472052418c8235079239c410481090d7a17ac273850307de155c2a985fd0e361f3c2ef8587010204bc469821504be2d72097c003009608e411981230132188c054838702920c6411a85030bfa17ac08482090bbe139c1e485b9021f097c3c840a984b6)))) (q (q (q (ReplayFast.packedGroup 6 0xc0c2f7806f052331a40c2426580921d441bf406f8bc2180439481731af603ba024c20300921a5c311806f05c61afc102836d06ea0dec1be828108f609940f0c1e1066e078410486230012309c327400980120dfc2d286a883c30784135ca9b0b4a2a7a0f0c5ef0c46178406581e10c9e085c76e41e18c46178406581d50c9e0aec2908ee702ea2f240f0872881971784065868702ea1be4394834f02e601b4077426588f6188c35f82e30a0614bc1e9855b09ba185c13583cb193901be037833704ca0a3e6e3891c850719bc482426580921a5c0378337026a09942f083e31c72164c13680ab0b4a2282136c22d1896004c1d585bd1b1618a2055c9231aee2292037c0ab00921a5c1368193026a0a0c17d8bc900de05ea136c0490d2e358c024869701561784203837f090213cc0c38a5b129a35e44da42658156012434b8265066e04d413682898cd60dfa136c0490d2e02ac13283370d2e04d413642658d0e0994065425984b204e2065c68706fd02ae02486970152052c065850f186a0a2419b86ab00020814055428994da22dc27c837e8197012434b80a9051204e40a181350a26032a144c0490d2e02a4081833704db17841f18593051209b444a8d7711c10a2644b8d7711d909b61d7810b18962282081c5e106fe101c2408103115a22bc08588b8820713e40c389b314b235e44a540cb866e04aa054c5070a2e188c2fd840d04da0e3439183b7028e00b401381030152032c2978682850f14ac1d183c6850726d41b5894c85030af42154269841a325a133c6c10579099609c850f04b3144c09540498c46000c12c82030a6208140248245830a0cdc46785a111990126171859b0b5a0074024824484bf231428988c284b3096410180030606093412f88d1049a17841f185931b9222446bb88cc84bf178419b8187128a26b46808a3284b3080c001837f049b04d419b86fa84970cdc27c8a34848700bc00f82da80bb288c02e42418ace0a0a02fc49300bd08e624886c4802f005c08a423587b60e3a119c0030ca9047e2f1811e8437094c1ec41db86ca076a097c12f0989085e43c8365115507ae0f58a6281df25245d58a46803709ec077801b10ae176c66f8714842b03b415e40d38dfe034a106c36906c225b2104c36906c221f20eac5e903a907ee5f48b6301a22e3a067ca6b019e22d20f7c6ff05761fd460c80470bc20eb40f0833f0b462a5c3ea82bb0e1e1ba43688a8d057214420f5ca9701a229ca0f0c5a3078e0fda067c4f9019d07664ce85a313350756301859b0e8507466348a50839729841d78a6e81a70ebc06941238246284a0dec5fb02d2126475e41b1969a13bc5ab41ad849211c20a8c2bb06d205444d341a583260dfa0d1c5171a1207d41378c790d1233420d0c60505f60dd471781a10b9a289a0d0c2fb06ea21b41c9809e83271c142f283690a6d064624885010bf6059c75e40b181623b9a0c4c5a514e506162d182ba830326c41b18a4680bb01744dc417d812226e20bdc9b706d6253a0bac3c5129905ce4a58bab149105c61b4836112b505b61b48367125d0596284857a82af168c0a8c5a5134105260978950828704d427c813982720da41b38934827326cc1b5894a82270494089412b8256252209ac13506d20d9c43b4135911e0dac43c412f86d60da44dc412b86d60da44d840b18166169405840698c0601a2093c3cd0889048e27a89f281e3056407883fc8203040456c41158a021caa088c88309f61c1a087c731096e3752085c3af0a590426246878a820f33845bd4101820213ec27788988203227427989fe81f7147c25f40e984f61f1206cc00701b2131a072c2490496001a070c63716c9037e5da8b8d09d22f9a062c5cf041902a601981a30206137a052c6010e520d3c37f8ee910862ec45af8ce71711027e34e83448133173c0de409387f60982040c7cd087501ae4778ab680cb1adc27584f51631018e1d08e1f1d7d016e3bf85a50eed01566558cb080870e7c16e403f88fa1664707403b8bb2348c09e402b8abe004a010c6030c91004e2f18cda801331d447f892311e20adc48e40038006080c001801300121bbc39b878d00ca099c361802f05ea06b42d340138026002414b40138056000c0098697045600243728e3f0c660082015c0030222004e001863303f20024009822b046a00ac23940218bde0d4c0108596805717bc0158352802738ac16a80030272048c26980310012004c1718191042e056c16f40138006002409c812309a6004c71585d10bba0b5431981f9007603142cb8021052d00ee1e8803a80571df4010c5a30b4a2f8c27a8b888027000c0fc80030c660024009823504560f2428284e7013e1fcc21b81d712262c1c60c818d17c1004e001819305a9002600181390bd6180c004873705ea019413387330062159c0098375016e06d2009c0030c6600ac010859700120f24133822b0e6e01943998eb30dde0bd4009837906ee08040ae846f06be105c131805b007e18ec110403f8bde00fa010c00900060bd439b806507a205942f585670c0604e439980310346177c0158267045600bc75986ef0c6606b41af834504c60b24021836d079200842f6803f879200fc2d2876d00aa086c50a405581060dac5ab8c25168500fe01b803f01061e04202403f998a131201bcb5909ea2d1a015c03f0056) (ReplayFast.packedGroup 6 0x4440b681710b360b8c13d82010549044600b822b0026157c4b040ef84923912067c2350819030e18480128107102c37c406f866e237a01bca3106ca251200dc39d09f6082410b4017802e000c01b850f05c6006c54f89530b460d940e882ba803708341b4801b03b101262d28ba8806f17bc0248017006e000c366806f010613bc06185a510ba2bdc0d98ba88187218457d81b31759020e5ed85a517bd01be0fb84fb051d005e04180c3002e0da44bd85a512ed005e0248037002e0b8c03780cf00f6098406185ef047a020c27380ef157e03c40d840c3802e020c061836106d204442d2896f0036168c4d0411184ca268c2d489a68187012400b82e3019e01ec130823d00de030c27780830bde139c01b85e1080e12dc077811108da168c08a81f3032202cc2a34115848e194c57f411196022ecc078c1f3032103be2f083e30b260fb4218852d072a210c1d583c306120ff43c58487063e0c740c186171939033e00b806f018613ec0418049006e033c1b482091116006c2d18888819f13ec17180cf0b461694490888718d2166c46b82a304c615a448340cf8bc20fb46fa84fb0cf2248c29683ab1216397430a845a8187020c024801705c601bc01b80c300f6098406184c506d217bc2f080cf0b4a2bbc0f98bbf03222e8405885a30cde0db45f18c1f1651033e2f083e30b260fb4218823d15e62f940f9839510860c240c8878b097a2e92061c3370185020e0378037002e000c04180ef0b4a25541b280cf14a503be0018265154a029e2d482ba810703bc27784fb0006139c08880830b46169415d8a7d0b5a12441688201014d020e171800300f6098411e85e107da10c45408aa50a5a16a41ca83ab05760f0c08a803d81e216b200bc003007a005c1b483670a56169449e4017807a01240378337002e020c0ac822d13da16944f441598bc20f8c0098e390b7a157c18b8abf081e06c2041c5e1112a0f8c11685931086238200bc083009217841f185931c72101c25b806f02b213bc01e84e7006e056c00b89cb14021ec40d9c4910bf60e3c0b382d107a208e429f40178a5a0eac2d289cf0f6a28142d485fb071e28ac271801682b708b4625801310860eac2de8317022e1cac5d98cf7172d020e0ac803d066e17841f18593080e12c405585a30b4a22844438921045a10b4041801307fe098c2ae82ee82b301240ac81b316b1056602484c5007a01bc27380370bc2056450c85a5142905661f185931c7208b47608c4b0106004c42183ab04c615742de831717c6045c3638358807b01bc01b800300aa000c01e8a630006048e2d28a60807b03bc27784fb0006048c01e8091938216944de403d800617841fb871702b20f8c2c9840709620fb42188091007a0b3c2288a81154a17841f18593080e120462983ab022a045c0df403d82b201ec130823d007a022c1238349044607cc1ba8d0902f209bc162403d8006178401e846d085a169421783ff14fa0eac72e86170b460bc415d403d80f6000c5528a8118a60e542488459007a0b44056829482b3000c095c9570b4a2552091c4fb0223000c6b140ef800601246cb40d3830e06fa037c37f006e0124037836106d20d9c26280d301de25ec4b385a3003625e2077c36906ce034c17186f90e4e1ca437f85ef0bc203bc08789a70222158434d8c1904c60eac18682a105460f5c30b848702b60c6a088c6f90e521c3c4d385610b0a100c4c940ef8df21cc425b8dd504c9034e37c8731096e000c2958dd5126501be37c872906fe000c2f0806f0256298c07780cf8b46006c15d406f8df21cc425b872906fe000c024806f05160b8c0f7826518d237541ce406f8006015629585a50ee900de01b80cf0006012402a84e7060201ec142899902b6002c287806e80170b8c1308c9d0542002c05d83571a1101be02a80370092048c00187590bc2102425c87d701a613d40378b5481a716945c2406f89ea373c4ca4055806e000c02a837f06d2143c10682e318d2076202ac0370092000c12f8a90806f01bc02480d302220b8c01b8369098a13d464c8c6900a900de02480d30bc20f9c20384b302b200dc0fd85a5168507ee27a81b38b4a2d5a0acc4370092034c088806f019e06cc12c84ef02b2169402a8acd16da16b40ad8ba282b301245688df117162e8c2d4820102b216b40fd425996fa16945bc41b389ea0ebc60884c50b7620ba088c0d300060124088813909ea04ba088c06f01a6012406785e107ce10dc08881b313c608b44218b42836713d44f3822d10862d5a088c5e100920f9c21b84090a520444202822d108615c45668b790b7a13bc18b840f16d904462f084f5075e042c6258a1481a701bc024800302220b8c1bf836106d213142f786f901a625ec4b38c690b4606ca069c731096e1ca40698dd5131104461bf836906ce04e4289893280df0124037800303d6000c2d286a080df17bc001804903d60dfc037825905c60a42067c049019e044414383690cc10a1e0d5837e8223033c024828706d2044419b887f0a262202143c049095a0dfa067c0030092033c548875904bf2a7c52f810f821e1be2067c0030092097c0f58287019e061600182590bde01bc6cd8184850f000c024837f019f17bc36d83f909f6033a132c003050d097e132804900060c0c19b875104bd0996001804904ca093417187510a62)) (q (ReplayFast.packedGroup 6 0x124477983f307b60edc09884db09c207b404c81c900150266118813e80c70044171804100b214740318099017a027604584328133092405f809904c1018e05c80110bde0b8c02080590a3a000c11880bd00c610fc71683ab0d2221940da8c5306da067202cc09d046e01dc1de814100b102fe01682fd0492280a05ec69f0991010628e807b1bfa14241758137077a0edc2ec85dd092a38b422b8421049208a4130827717fa05ea008c0110306167428d83bb173e19f42f780b905c6000c3488041193a023c05080b109ce0fec30082610e5209242c882d30eba045c0828d090e1a13141ce81be8163391c23080708083167428d83bb173e19f4118823705a604f40da827106da139c3a24011802e097411b823105c602e400180b1002217ec27f849100820c7477983db017a051a020c49109fe05e41be8e27008216aa008c0b9002e0974058822b000617bc348801109ce180477487290e621b7c25b86ff0bc6210c1f181511b3604441ce8543078d0046299801704ba00442f780b104a608dc118822b017e018c1d58575033a0db445381b5068502fe2f78017046e08c411582e30bd2185c0bc836d06f60df41ba8e27054e16ac2ac8c41017e285c09e81330756131c2ae8573033b1bf46fa86208267000c099831f01fa0672058c017046e08c4171850903e6064406e810d02ca06b46968865000602c42d283c6835b04f41624165807610fc162410d85c617a430b8179095212bc1008375032a0a94086832902be022c0348a1681bb142411b823105c6018c30b817904020dd4152808b142e0af409e81650ace010c21340b183e606442848017046e08c411580b1181a018e2f4831d0b9e17542ee8495092604f40318e1f017e0372058c2e302f20db405841838b3a146c1dd8b9f00f6142422f831d00be04b42ec85dd077e108412481ad04c20a6c66b40b98006141c0c181ff04060b8c31180b9034602a41c3836d03c106c62b0829c8173141c28b80030cfa0eec72380710172123c1ee41838a0e0fac23e8c930b9e17542ec85dd000607fc10181d5002e1b8c0d1821b155505ee2848137084905b62cc8e0d00d616641dc84151b3102d602f851f0776391c038816d028202d413c813c82db08c411b865d084100de0018036820f1cf40834161882a0ed42b38eb482b717bc37c86cd0e121ca418785bb106904561f18e33002500de01b81f90a6216943788a3e801b07f40f882e30fd609d406d841308ee0032074c3ef07ea3132061c6db09f213ec535406d86c20fda035c1d90531014e53c8a6b00da2972025c0c30f1500de01b80e900d6014c02581610cfa045427785a315b9045607480370b462bc2025c183006f000c029806b0bc6056c08a84e7006e166428d845f0776391c5cf85dd03a20efa01bc5e300a601ac074811502b600dc273805f0b3233d40b6845f009608c41cb416d82da178c20384b507c638e4273859908be19f472381170a821cec24382571bee08b40bd89c482db28ec2f9867d146d058657984ef0cfa2b7a0adc0e900d6014c2f1830b022a13ec277867d118d04561bf81f7036600da074c62300d6014c07481b1031d03a6029806b0bd2146c311802080d701ac0f7806b0006080c122853080d7014c08a820d09ce01ac0f4875100f6056c171827b18d210fc120823708420e2c0b080e90329056e00187790bc605b41fb83e70dea10dc0ad822d1086079a106c11500d6014c2cc80030df21ca437481b306fe05c40978139091605ec2ed8cb483671664171827b18d210fc12088e3046e187420982f0822b01ac02981b30406000c298820d04960452106c37f04060932035c0530b320834111806b000600dc3a8804b0456004c2af81e680d7000c0c985e307ce10dc204852917ae1bd40ad806b0ef2312c11682571086127c5664223800617bc01b86cc841b014c106800303f6092c0c985e3081214a4101819311522314460889110f60bb41168125062d083631185190b32180c35d86bf040a171436082bd13d507ee37c872903262f5a0f7c00303061de40f783690b7e257a0c1c0030bde1b340c185a305760da44b141f7800617bc37c86cd0e5205b44a287bb135907be2f7837f0efa168c5788c25159d076613f84d883a309fc3e241b1877606c20c7c47d0776193c6498629074a063a0d9c6030b3a146435d85c510ad06c631185c71925012e03d82e3009505ee3e0851082e305ec1b4817b06ce24e201bc171006d060e3b28a4282b7271c4e189c509ea1ce208ac5a51199014e0018052822325dc5d58b0c80a7014c56085a5157d025604a8c1880a7044400b822b00a604541b48cdd0026157c57f411580a6034665482ba80a7044400b822b0bc2014c1b486f31c3a004c1f184e707560ebc2de855f1c720c5c08b80d1159a1cac57785f315b503463138acc80a70444029811506ca0dac51f80d102b6166c00b822b108610dc39786f9046e0b8c21f8a3b09f613bc6b185a5150201ec6e58a5500ce1b4a0adc5a51381034600b822b02b62a4c0688a6e82b7210c21b872f0ef21be208ac0170456004c2af8a3e80a7014c08a80170eea166c311820505c61afc67e82a50b02099a08ac5a5040614c2029c01704561bcc70e801309ce0eac1d7855f14de145c19a874100a612541018146822304444b185a312c904464a2833710f6) (ReplayFast.packedGroup 6 0xf8c33e8593002e08ac42188b880bb016c00a80530012178c19b813500ba04041f185930cfa005c2a788a080bb0cdc273822d10de029c1d581170b6a1cac351891080b70054029800900b6017c02e89b70bde1494386405f82920dfa02ec0150012014c02d837f06d604aa02dc337026a0dfa00ac0530012147400a84e700b604042488723063a1a2409880650756014c0048101076e112c0d0805e80b70054029800900b6139c28e8e7d09221c8c18e868902620eac1db844b03420aec229836300ba13ec455405b89ce0d9c116886f0f5e029a00ac0530012016c0428091066e226c44e852506fe1d143ef879d06da11ac0b68014810b016c004808506ea21b46848015034e05b413983cc810b014c02d80850df21cc425b872900120dfc278805d01331ce452640858df21c9c37387290dfe17bc19b822d0cfa028c42186910e8a0db40a988fa80b7002404286f90e521cc437f84b7013226e44db89b10a4a016a04cc05300120cdc44e88951baa02aa042c51d0bd2014c004808505f60dd46848015034e06a437c83330e521bfc04c85fb09223804034855d028237b42b7409980a61ffc5b3803505ba095405d40858012282c37c837f0e6201741b18181096e293429285430f41019644784fb1371017e19b879d08a6228a02dc5431381014e001820300a5015611680a680a707e4004805300aa139c02d85fb02ce067c1008ba300f607cc75e81bd01b616cc70983d3002e0f341fe405b89ce016c03d80b51a11016e0c985e30c561ad43b98065045a0fb420483e7160a14a421b8c8d00b6108c04c405580a607e400486f906fe064c09c812f02e20bec1138deb15a9014e0fc805509ce014c1ba8d09197a02d4195824904a21a3c00b40538012017c0fc80550a66139c0bb85e30326014c059808500f60fb42038ee7016a38ec24080b7098a29e4527866f150902de15f84ef14ee292c4a6819b0e220dc46908455051a06ea029c53307da38ec02984c51412275c33789fe80a7139c0bb84ef025224dc4ea89fd03b601ec0cd82c30e220dbc1b880b51a42121c22a828d1c8e014c6b740b38bc608b405380130b6a16ec05984c5177e2ca43378ba0816713bc58e80b3172e0b0c4c840b5997a05740ca40558012017c0fc80b500aa0dfa05ac6f90e521ba40fd8d09032e282c1bf8369025e05c47278936814f178c08a40a59a7600fa020c38d1842051c016823b0081028e37f82190c82312a03ac2fd01dd017e06780f080a7013c00b40418cfa005a01cc0f70ec1004602c80bc80173b14020400980060044004800b0bf60b8c0ff81f90072147c05182a90fd61d2c118823704a600346458a17117605342db4039800612b437c8729007207ac05087350b4a072a01cc6ff00bd002e00480110006002c17181ff0bde00e437c87290dfe014c28f82a90e9608ac0068ee905760cdc1ad4053800600e437c8731096e1ca41a786ff00ea07ac0298dd5024501d601c805f866e0dfc18783111086056c476400b83f20026008800900ea002c00d805f0149006e2ce82050c46140c00d40a58006030c1bf80a5078e2a946cd80a6814b169400189550b4602e2050ca730b4a29ba02fc59d016a139c25682050c46006e28c847d0d7e156c0f1837b0a5e006a005c00b04a6017a005c19f1746059c17181f300f617ec0058261010e028415382490be1026e1bd80da80eb0044004809b014a188c35f837506fa0dec171847d0a3208142f780030bc601d43008729069e02dc1bf80cb02e605d410b83c704561cd43d182810756055c20981ae816f004404d8075016b17bc05b40a5800617bc01c86010e6212dc394834f06fe029407481890b4a03e445e86671501029618780b48137002410182e303e601ec0bb85ef0b3a108c00880030516178c05286010e521cbc39886ff08d212dc05b83390d4e1a9420d84191d12032c115809b05460984109823d088e03a42af8c530afa011c16b867b045e1224107871e81d32a4c72b8a7c8197180439486ff10862f5c774895501730d9415d8d9b14a502de3008729016a0c3c36640b5869e1bfc421857117ae16ec1b4831109462612052c0090406167421180110d6a37c4001877306d2178c1f183ed080e38e42c985a3160a12040838d9b00ca323402d822b062634ec64e405b8aea210c2b882570ac6159424f80450236207c312401b81d60a9c70c40098022000c2f18017046208dc12d825304ba00242fd805f1916006c10286230d7e181c1bd837d00c61e3c02d83370f7e1e1c0cc87ca80c7140c06d853b0a5e0f4c1058cc10bba02da00dc0630006006c05a83c680c7005c11584ad0de5002600180630406188c35f837501960cdc104800880c717bc00b822b017200e405286f31b36018a05cc5ef002e08ac001809900c6366c05286b506d21dca031c003078e018c05ac18519320c440ad409980061bcc3b98159002638742af83af16f217cc5b64063873a1ad427783c480bf17ec0018ba305fe31ea008c0110a3a018c2ce80e90776017c5cf80b501f5018e008805901720104171806309ce0fbc1fd84ff0df217bc39884b70132098404e82490a3a0b4c08281c90382342410d4105839216b204cc2e304563ba404c843f108e20dc3cc8850813308c428e800305a606d41b686910e89018e05c801100b2147403185fb190a))) (q (q (ReplayFast.packedGroup 6 0x4c41f7899680a3244c20384b7027a05041de862d09ce15145d38cd9178900ce2f183f70e92180c028805900a600ec019405385fa0172019c0bd07de265c08b813100a6019c0198079012a036a028c05105ca023404b85e9017e08cc04980bc808707c4038867d00e2166400683bb012202bc1958b670dba010c03580e480e3147403281f10bc6101c25b8913014202ec038805901220cac124809b0179024628e816f004612544cb83ef068501c60488d090ffe07040578071132d0246048805116ce0392050c5c1014234243ff80af16ce025c04a806a8143170417189130122092402880af16ce025404b84570137139c2a2809997da16945f3409782820ef44cb4095882e0edc76440518a3a07940b78023092a0142048c51d0656229c0f2802300a301444cb408d8bda188203ac00300e902162cc80c7082611e422040838c060bf4124821f044a1172021c599008610541d44081951e2f4c5938a110abe038a03ac1ff0151019627f84911cba1a241db853f02d2112a00ec003001200740328d2d03f216bc4054065803a02246848009101621ac00187d90bc601940fc8ba30f36045c0cc884a80cb20f4176884b0bf2042200ec2030039017e1168094803b0074001800900be012c03280731b360a5a039c0091b3e0d9c110406580060024032807314ae07e42d74073861e0d841838b35163e122408f406594ea0d8458b402b971a29d401589fa80bf007402580578012000c02b805f15322e9c5f384890bf2010202fc0030012367c00485e300be178c1f186e10abe004c18988410b4a2eea02fcbb501be339202bc0091b0d012e03d8003033e07e45d1850503e608040de80db1c260f4c663809707f900ae116802a808f178c0858a648083157c025403d80260c4c16340258bc60f9c1f184370dc2314c5c68439154d0076101801d001207e40128183052e07cc2a0805f0b360644284807b076e010c06e803c804b007c00e81f9004a166428d812d0276000c33e850900f6391c1dd875d0102173c2ee824908ee11fc1968163013500960fc801d027602b40048541025a045c0bb833b083a190c2f1850900f6019448980b50a6634240eb83ed1c760104023802500a6092407286170589014e001805304c10096284807b016a34242a080250c2e03941c08056808f045c0018493095606dc01f800f008e01cc67f84291a7d015e0c5832a804b075c28480710639007600e801f80120a5a00ec45f03f2007c171859b0a1201ec5d1819504020074012823701ba04340b2402585c616b41308315064a05e419a401f83f20024284807b016a34240e281d70a1201ec0ca815f0006009400f823b00ce00c410e805707560cd40db850c80af000c007401f80f6142400f82d10ebe015c0db85d90c2e0b72012c67700ce01c419a80250c2e06dc16e407180060082032c075071e0f44019405f825a04ec1cb842107be11d202ec23108e9016e2f18e1d0a5a0c4c5534053845600fa020cb4f16b62c444be8d7316a500fe2f183e7086e210c0538aa680430eac007c5e3001e14b4514401595061bac547400f8bc621bc2968aa680130084004800f000600540448d090f4a0dfc01f875b09f21f0a01fc009001e0054001803f011234243d2802106fe0cdc02e40218042003c0048003002a07fc0448d090bc6010402983370f0e1efc3e5866f0f8d014e3b5876f0ec619bc3a940218012003c00a8003011234243d2802106fe05143b880c28043002400780150006022468487a5003200a411d80270042051c00b837f09ce01c2010c00f010e022428e8021039900fe31a879e8043003c04480150006342400487a50032033406480270a720084248837f09ce1fb41ed861a8043003c00180150112342400487a50192008c348802109ce39f402d8100804300540078003011a022c004874506da2d9c17780d1066e282c3ab40158406003c00c8003004e00fc010881503f20052010c00f0012008201fc00f0012000c0448d090f4a0064014823b0bc607e400b851b0cfa0084273803f0f8e016c3d5403f89de200441f866f0f2500860448d0900061e941bf4015829e2e8a007c003007e00240108053002a07fc0a185e3001e0cdc0c384f91366252c5348407033212045248e4d0371003e00a803f09ce07fc01080530012050c31185e300be0ce443c88b3115e1a1c352848b02061acc28c847d0ab6078c10285210a5e036c773800f05860aac0e9837280bf005401f81ff0042014c00481430bfe178c20383e30966017444d8e15112e122c05384a5061215b42ca405d8bc60f9c21b822d10de029c421849f11d900fe0108053001200fc1bf81390a5605c42d281cf010500fe0ff80148043014c00a8009004207fc31184e700ba0eec0588071009a00fc0c7405d8082139c28b80170ebe08ec01680bf028e0312010c01500a600240ff8041034a145c2f4862305f6070c1ba81a1013e02ec010824f002d0056001801500a6002402e80c30cc60d9c11680a70b6a03d202ec05d1b2e005402e80090df21ca439884b706fe017c1b180991a12065c37480a118262a242d28a8c80bf1ce44db405d802a014c00483371416225c44d837f0622020a02dc22d10de29fc053401580a600242f1801500b6017473e805f0292254445a8407090219f4069817d14b9017e2f184fb026a) (ReplayFast.packedGroup 6 0x6400a800502fe001c2d1800c800f0014013800b000e00040298d9b001e09a408784e7002206aa007c37f0b4a1d1a006c4a11235002e0048005004e19f40d586f90e6212dc0064009801e080c002800900162f7c5f985970bde163c386400b80120014024800500162a445f08b7706020182005c00500160c042748b868017001400f80128013003c000800b0012003c00080050042005c00e40218a1201ec118823701ba04340d64009801e080c00781f9001e00040c1800500122eb454f899d17e62e14092870a801300140048baf16d629ec4c7830106d2044a004c00500120c0400940098bee0014009800500120082007c0230002001431186bf03fe07d41b6837b06ea071c1348029186a00945d78aa1001e247a014c2690c46075432785211dce1862013ca91121e0cdc5f04025800a197c38580268047001400e817f01fe1be439884b701fe0034010401d80262fca000c01d040600740ff8015004a007400b804f0c460014287837f004602a4013814b186a13e4355800080471784002865f00461abc2798283110900960148015003a07fc002849b0bc2143c61a802506fe197c27c85fb110a241433f819911a900a600a801d000a009c0ff8005004a01d432f40278cda29b2012c0050a1e188c25d828908fa1464283864f031e078c042853c804734241ba87ff00fd007600e800517be0014010c5a517b5007e2f785270e19007600a801d003200141358337051d007600a8005003a09ac1b385f300922eb200eca210b4a287200cc0f1009500560028bf3000a004e2d28bee801f32245c34007800e297a006c00d066e1ce4543400d8e722412004c6990e19001e0378b5c800b0024001801d000a022400c80270f061f64684880b000e07fc3cd8147023a0034171809d087e08ac0d88870801b021c00c808b0052022441587b7047636346c484cd068e0e046c840078006002400287d901120074684880b06c21e0c42c800710e2158400682e3013a08ac009400d8ac21f6441587b7053a017c08b81210f3620644144007800e0b8c21f400780061f643c1882b0f6e21d41b0874f00fa178c108886f00da029c00980450dea061c08c85630aca37543124005803e002400280031b3d001600480071b3600141b08022800f00140018072800b00140ff80050c46007400180090bc6001c35f836d06ea003420080e700ea07541f68b050042003c52b801503362a3a007c11d11b624340cd8d6c801b002400280070c461afc1ba836d0006178c006840707c60fb42408e39160a00940078e78804b2cec2d18b38801f0b8c12b86690456098c150808f037e26ac2d289a4801b000c2f1800d12b2295c0cc8a8e801b0034115800f00472cec2d28b34801f178c060400d8b360b8c2f185ad0546023c131800d196625d2006c5e30695001e00e80030012001c0068e79001e039c08e80218b4626a2007c0090006001c51680551cf1001e004801d000a001c0018401022e00843144007800a188c0038375070e003c00e82fb04aa027a007c5fb0cfd001e0048003000a008c2f183e31c72001c2f184070902003c01f808107561dec2458025008e02944ac40258bea0102011c01d000a01d400180090a0e068c6cf85e307c6164c71c826d1422250c4f0866f140d003649485a31255001e53a8b170b9227ea002c01f000e00740018009000a13dc01280e10b4a31ca002c0070012007400185e3080e12dc002800d11e62dd45bf81870e71003665b855f0bc6101c25b805b093e127401e8a990e722a3a002c007004600b40048003003a003401580211a12069c436827f04fa0dd428f859902c20014093402d800e00740118009000610042fd867f0056166c171803f045616b415187db1c4e085435f860f0b36180c001803f045616b4076854b01e608fc396402b8056178c1f18e390062101c259803f01021fdc60e822d0cc5008e02b8007803e007400480330046166400383751a1232f40164007805e0df406a86030bd200d42fd849102d6020c5b389090b32146c001800705ba31ac16d842102aa01342d64035805e0df428d85e312260eec0ef80af063a139c0c6809880632a6450d822d0b6100be2cc851b0fb6389c10382a70071008e019801d004600bc0ee8d08805f0df406b8003005e166c171817903be02bc5b382dd098e0d7407e831a805f035c06a837d000600bc30b81df015e0cac5b3824906922b9c12182ee805f1a4c1ae80310ace001a011c033003a008c1ba8d09197a0144016cb67006a0b72011c033003a00240168023092217ec2f4802f05c613fc0de8ebd06460c94034823700ee0982017c4910bf6180c2f487b909fe06f475e83230ce601a42b3868900ee0ef430b81b705e100b6004801d0066008c02180648047244c011836d0bc60fdc3a487d10c41008e00185e307c6164c016859b00a6010c3ed8e27054e16b411582370eba00ec017835d05ba15745b38573004637b2016c00300a200b4021c04302f100b602c80e5114e0cac0b78023005a036418d40598bc60f8c2c985d90aba2d9c011831b075615cc37685a50ef5014605d80439c4e1702019c01d0012010c01985e90a3a180c2cc83828067002400e85e9006617ec248808309fe025c05e40338bd2010c1ba837d06f60db42f18913070200cc12483270642014404b8069017a)) (q (ReplayFast.packedGroup 2 0x2bea002c5a50009001e2d28af6800b00045814003806e0006000800510ba000400285a510c10006001800703fe002400380010c460b8c0fa8205070e0dec005800d002e33f411882371d1a018a006c00100360022005c009000e0004101807508020b8c311838706ea27dc002899f165e06645e640078012) (ReplayFast.packedGroup 0 0x1000e000c00240079612000e0008003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29518 : (runProg 6 (evenMask 217) (s29518,get4 s29518 0) p29518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h27 h28 h46 h54 h55 h63 h64 h80 h84 h94 h96 h100 h109 h116 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29518 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4396,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 (R u80 Z801 80) 96),(R Z5280 u115 115),(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨Z1876,Z5898,Z1876,Z1876⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4741,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R Z5387 u120 120),Z1070,Z1070⟩,⟨Z2071,Z6272,Z2071,Z2071⟩,Z3501⟩,⟨⟨(R u1 Z398 1),(R Z4874 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z5500 u27 27) u115 115) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2272,Z6731,Z2272,Z2272⟩,Z3778⟩,⟨⟨(R u28 Z556 28),Z5014,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z5774 u114 114) u115 115),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u55 Z2731 55),Z7031,(R u55 Z2731 55),(R u55 Z2731 55)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4570 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R (R Z5300 u114 114) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1923 u109 109),Z6008,(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z292,(R Z4779 u115 115),Z292,Z292⟩,⟨(R Z1123 u94 94),(R (R Z5406 u114 114) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2157 u46 46),Z6428,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3568⟩,⟨⟨Z456,(R Z4894 u115 115),Z456,Z456⟩,⟨Z1378,(R (R Z5561 u109 109) u115 115),Z1378,Z1378⟩,⟨Z2401,Z6776,Z2401,Z2401⟩,Z3837⟩,⟨⟨Z621,(R Z5047 u115 115),Z621,Z621⟩,⟨(R u65 Z1700 65),(R Z5797 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u55 Z2826 55),Z7204,(R u55 Z2826 55),(R u55 Z2826 55)⟩,(R Z4194 u27 27)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4630 u109 109) u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R Z5323 u27 27),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1974,Z6084,Z1974,Z1974⟩,Z3353⟩,⟨⟨(R u71 Z319 71),(R Z4799 u27 27),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R (R Z5461 u27 27) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,Z6516,Z2196,Z2196⟩,Z3644⟩,⟨⟨Z484,(R Z4934 u120 120),Z484,Z484⟩,⟨Z1450,(R Z5711 u114 114),Z1450,Z1450⟩,⟨Z2459,Z6875,Z2459,Z2459⟩,Z3878⟩,⟨⟨(R u80 Z679 80),(R Z5205 u120 120),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1763 u114 114),(R Z5819 u109 109),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7392,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4274⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4684 u114 114) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5368 u115 115),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2012 71),Z6188,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3413⟩,⟨⟨(R u7 Z337 7),(R Z4854 u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R (R Z5479 u27 27) u124 124),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2239,Z6644,Z2239,Z2239⟩,Z3710⟩,⟨⟨Z523,(R (R Z4961 u27 27) u115 115),Z523,Z523⟩,⟨(R u62 Z1507 62),(R (R Z5745 u115 115) u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u57 Z2512 57),Z6906,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3994⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5233 u124 124),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5841 u114 114) u124 124),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7809,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4330 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4414 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z811,(R Z5285 u109 109),Z811,Z811⟩,⟨Z1893,Z5926,Z1893,Z1893⟩,(R u126 Z3195 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4747,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1075,(R (R Z5392 u109 109) u115 115),Z1075,Z1075⟩,⟨(R u57 Z2086 57),Z6356,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3517⟩,⟨⟨(R u65 Z422 65),(R Z4879 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1290 28),(R (R (R Z5506 u27 27) u120 120) u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u100 Z2283 100),Z6744,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3784⟩,⟨⟨(R u28 Z566 28),(R Z5018 u120 120),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1659,(R Z5779 u115 115),Z1659,Z1659⟩,⟨Z2752,Z7054,Z2752,Z2752⟩,(R Z4062 u27 27)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4584 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,(R (R Z5305 u115 115) u124 124),Z859,Z859⟩,⟨Z1931,Z6030,Z1931,Z1931⟩,Z3319⟩,⟨⟨Z296,(R Z4784 u27 27),Z296,Z296⟩,⟨(R Z1128 u94 94),(R Z5412 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2167,Z6452,Z2167,Z2167⟩,Z3585⟩,⟨⟨Z462,(R Z4899 u124 124),Z462,Z462⟩,⟨Z1386,(R Z5567 u115 115),Z1386,Z1386⟩,⟨(R u63 Z2411 63),Z6814,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3859⟩,⟨⟨Z631,(R Z5052 u124 124),Z631,Z631⟩,⟨Z1706,(R (R Z5802 u114 114) u115 115),Z1706,Z1706⟩,⟨(R u63 (R u55 Z2836 55) 63),Z7235,(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩,Z4218⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4642 u109 109) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z945 84),Z5330,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1981 7),Z6116,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3372⟩,⟨⟨(R u71 Z324 71),(R Z4806 u27 27),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R Z5466 u27 27),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2212,Z6576,Z2212,Z2212⟩,Z3651⟩,⟨⟨Z488,Z4941,Z488,Z488⟩,⟨Z1464,(R Z5715 u124 124),Z1464,Z1464⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6887,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3882⟩,⟨⟨(R u80 Z689 80),(R (R Z5216 u27 27) u114 114),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1789 u36 36),(R (R Z5824 u109 109) u114 114),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2953 121),Z7535,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4282 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4702 u115 115) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,(R Z5374 u109 109),Z1032,Z1032⟩,⟨(R Z2024 u119 119),Z6212,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3427⟩,⟨⟨(R u7 Z344 7),Z4861,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R (R Z5484 u27 27) u109 109),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2243,Z6676,Z2243,Z2243⟩,Z3733⟩,⟨⟨Z535,Z4969,Z535,Z535⟩,⟨(R u62 Z1519 62),Z5754,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u121 Z2551 121),Z6913,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4014⟩,⟨⟨(R u71 Z746 71),(R Z5263 u115 115),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5847 u120 120),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7843,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4338 u27 27) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4548 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R (R Z5290 u109 109) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1898,Z5960,Z1898,Z1898⟩,(R u126 Z3201 126)⟩,⟨⟨Z267,(R Z4769 u27 27),Z267,Z267⟩,⟨Z1079,(R Z5397 u114 114),Z1079,Z1079⟩,⟨(R u121 Z2112 121),Z6380,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3531⟩,⟨⟨(R u65 Z430 65),(R Z4884 u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1300 28),(R Z5540 u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6753,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3806⟩,⟨⟨(R u80 Z583 80),(R Z5024 u115 115),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u1 Z1674 1),(R Z5784 u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2767 u119 119),Z7086,(R Z2767 u119 119),(R Z2767 u119 119)⟩,Z4086⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4598 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z891 84),(R Z5313 u27 27),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1951,Z6048,Z1951,Z1951⟩,Z3323⟩,⟨⟨(R u7 Z303 7),Z4790,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1137 7),(R Z5421 u27 27),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2183,Z6472,Z2183,Z2183⟩,Z3596⟩,⟨⟨Z473,Z4923,Z473,Z473⟩,⟨(R Z1391 u92 92),(R Z5577 u115 115),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2434,Z6852,Z2434,Z2434⟩,Z3863⟩,⟨⟨(R Z650 u109 109),Z5197,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1732,(R Z5807 u115 115),Z1732,Z1732⟩,⟨(R u55 Z2888 55),Z7274,(R u55 Z2888 55),(R u55 Z2888 55)⟩,(R Z4236 u115 115)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4660,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z999 84),(R Z5334 u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1990 7),Z6136,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3378⟩,⟨⟨(R u71 Z328 71),(R (R Z4810 u27 27) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1198,(R (R Z5470 u27 27) u120 120),Z1198,Z1198⟩,⟨Z2224,Z6592,Z2224,Z2224⟩,Z3670⟩,⟨⟨Z492,Z4945,Z492,Z492⟩,⟨(R Z1472 u61 61),(R (R Z5726 u109 109) u114 114),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u80 Z2489 80),Z6892,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3974⟩,⟨⟨(R u7 Z716 7),(R (R Z5220 u27 27) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1793 100),(R (R (R Z5829 u109 109) u115 115) u120 120),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 Z2957 121),Z7620,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4297⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4716 u124 124),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1049,Z5378,Z1049,Z1049⟩,⟨(R Z2053 u36 36),Z6240,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3447⟩,⟨⟨(R u71 Z364 71),(R Z4865 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1254 57),(R Z5490 u27 27),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2249,Z6714,Z2249,Z2249⟩,Z3756⟩,⟨⟨Z543,Z4975,Z543,Z543⟩,⟨(R u63 Z1569 63),(R Z5758 u120 120),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6950,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z4024⟩,⟨⟨(R u96 (R u80 Z787 80) 96),Z5270,(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨(R u100 Z1859 100),(R (R Z5858 u114 114) u124 124),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u57 Z3020 57),(R (R Z4348 u27 27) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4564,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z830 1),(R Z5295 u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1918 u109 109),Z5984,(R Z1918 u109 109),(R Z1918 u109 109)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z288,Z4775,Z288,Z288⟩,⟨Z1103,(R Z5401 u124 124),Z1103,Z1103⟩,⟨(R u121 Z2125 121),Z6408,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3547⟩,⟨⟨Z443,(R (R Z4889 u114 114) u115 115),Z443,Z443⟩,⟨Z1322,Z5552,Z1322,Z1322⟩,⟨(R u126 Z2388 126),Z6760,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3829⟩,⟨⟨Z606,(R Z5039 u120 120),Z606,Z606⟩,⟨(R u65 Z1692 65),(R Z5792 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2806 126),Z7158,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4610 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),(R (R Z5319 u27 27) u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1963,Z6068,Z1963,Z1963⟩,Z3328⟩,⟨⟨(R u7 Z314 7),(R Z4794 u115 115),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R (R Z5426 u27 27) u115 115),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨Z2188,Z6500,Z2188,Z2188⟩,Z3620⟩,⟨⟨Z480,(R Z4929 u109 109),Z480,Z480⟩,⟨(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R Z5582 u124 124),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6866,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3874⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z5201,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1743,(R Z5812 u124 124),Z1743,Z1743⟩,⟨(R u57 Z2940 57),Z7287,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4254 u27 27)⟩⟩,⟨⟨⟨Z87,(R Z4668 u124 124),Z87,Z87⟩,⟨(R u84 Z1008 84),Z5363,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u55 (R u7 Z1996 7) 55),Z6160,(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,Z3386⟩,⟨⟨(R u71 Z332 71),Z4822,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1206 u32 32),(R (R Z5475 u27 27) u114 114),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2233,Z6616,Z2233,Z2233⟩,Z3690⟩,⟨⟨(R Z517 u27 27),(R Z4950 u124 124),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1495 u94 94),(R Z5735 u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u80 Z2500 80),Z6896,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3986⟩,⟨⟨(R u7 Z723 7),(R Z5229 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1846 100),(R (R (R Z5835 u109 109) u120 120) u124 124),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2961 121),Z7664,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4735,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1056,Z5383,Z1056,Z1056⟩,⟨Z2058,Z6252,Z2058,Z2058⟩,Z3458⟩,⟨⟨(R u71 Z370 71),(R Z4870 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1271 121),(R (R Z5495 u27 27) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2258,Z6723,Z2258,Z2258⟩,Z3762⟩,⟨⟨Z548,Z5008,Z548,Z548⟩,⟨(R u96 Z1582 96),(R Z5769 u115 115),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u55 Z2631 55),Z6983,(R u55 Z2631 55),(R u55 Z2631 55)⟩,Z4034⟩,⟨⟨(R u96 (R u80 Z796 80) 96),(R Z5274 u120 120),(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u57 Z3032 57),(R (R Z4362 u27 27) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4398 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 (R u80 Z803 80) 96),Z5281,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1879,Z5902,Z1879,Z1879⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4744,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,(R Z5388 u124 124),Z1072,Z1072⟩,⟨(R u100 Z2074 100),Z6276,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3503⟩,⟨⟨(R u65 Z415 65),(R Z4876 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5501 u27 27) u115 115) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z2273 100),Z6734,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3780⟩,⟨⟨(R u28 Z560 28),(R Z5015 u114 114),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 (R u80 Z1642 80) 96),(R Z5775 u114 114),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u55 Z2735 55),Z7048,(R u55 Z2735 55),(R u55 Z2735 55)⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4576,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R Z5301 u114 114) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z6012,Z1924,Z1924⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z293,Z4780,Z293,Z293⟩,⟨(R Z1124 u94 94),(R Z5408 u115 115),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2159 u46 46),Z6432,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3570⟩,⟨⟨Z458,(R (R Z4895 u115 115) u120 120),Z458,Z458⟩,⟨Z1379,(R Z5562 u109 109),Z1379,Z1379⟩,⟨Z2402,Z6794,Z2402,Z2402⟩,Z3840⟩,⟨⟨Z623,(R (R Z5048 u115 115) u120 120),Z623,Z623⟩,⟨(R u65 Z1701 65),Z5798,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 (R u55 Z2827 55) 63),Z7223,(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩,(R Z4196 u27 27)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4633 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z941 u20 20) u27 27),(R (R Z5324 u27 27) u120 120),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1975,Z6092,Z1975,Z1975⟩,Z3355⟩,⟨⟨(R u71 Z320 71),(R Z4802 u27 27),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R (R Z5462 u27 27) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,Z6520,Z2198,Z2198⟩,Z3645⟩,⟨⟨Z485,(R Z4935 u124 124),Z485,Z485⟩,⟨Z1455,(R Z5712 u115 115),Z1455,Z1455⟩,⟨(R (R Z2475 u46 46) u64 64),Z6878,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3879⟩,⟨⟨(R u80 Z680 80),(R Z5212 u27 27),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1765,(R (R Z5820 u109 109) u120 120),Z1765,Z1765⟩,⟨(R u121 Z2950 121),Z7508,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4276⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4688 u114 114) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R Z5370 u120 120),Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z6192,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3422⟩,⟨⟨(R u7 Z338 7),Z4855,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R (R Z5481 u27 27) u109 109),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2240,Z6656,Z2240,Z2240⟩,Z3712⟩,⟨⟨Z525,(R Z4962 u27 27),Z525,Z525⟩,⟨(R u62 Z1509 62),(R Z5747 u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2515 57),Z6909,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3996⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5258,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u100 Z1851 100),(R Z5843 u115 115),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7812,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4332 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4416 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R (R Z5287 u109 109) u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,Z5930,Z1894,Z1894⟩,(R u126 Z3197 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4748 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z5393 u109 109),Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z6360,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3519⟩,⟨⟨(R u65 Z424 65),(R (R Z4880 u109 109) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1291 28),Z5532,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2291 u124 124),Z6748,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3789⟩,⟨⟨(R u80 Z573 80),(R Z5019 u124 124),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u1 Z1663 1),(R (R Z5780 u115 115) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2755,Z7064,Z2755,Z2755⟩,(R Z4064 u27 27)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4590 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R Z5307 u120 120),Z864,Z864⟩,⟨Z1937,Z6032,Z1937,Z1937⟩,Z3320⟩,⟨⟨Z297,Z4785,Z297,Z297⟩,⟨Z1129,(R Z5413 u124 124),Z1129,Z1129⟩,⟨Z2171,Z6460,Z2171,Z2171⟩,Z3586⟩,⟨⟨Z469,(R (R Z4901 u120 120) u124 124),Z469,Z469⟩,⟨(R Z1388 u92 92),(R Z5570 u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 Z2413 63),Z6815,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3860⟩,⟨⟨Z646,(R (R Z5054 u120 120) u124 124),Z646,Z646⟩,⟨Z1712,(R Z5803 u114 114),Z1712,Z1712⟩,⟨(R u63 (R u55 Z2839 55) 63),Z7244,(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4644 u109 109) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z948 84),Z5331,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1984 7),Z6120,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3373⟩,⟨⟨(R u71 Z325 71),(R (R Z4807 u27 27) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R (R Z5467 u27 27) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2219,Z6580,Z2219,Z2219⟩,Z3661⟩,⟨⟨Z489,Z4942,Z489,Z489⟩,⟨(R Z1469 u61 61),Z5718,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u80 Z2484 80),Z6888,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3883⟩,⟨⟨(R u80 Z691 80),(R (R Z5217 u27 27) u115 115),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1790 u36 36),(R (R (R Z5825 u109 109) u114 114) u120 120),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2954 121),Z7561,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4284 u109 109)⟩⟩,⟨⟨⟨Z141,(R (R Z4704 u115 115) u124 124),Z141,Z141⟩,⟨Z1044,Z5375,Z1044,Z1044⟩,⟨Z2030,Z6216,Z2030,Z2030⟩,Z3428⟩,⟨⟨(R u71 Z361 71),(R Z4862 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R (R (R Z5486 u27 27) u109 109) u124 124),Z1235,Z1235⟩,⟨Z2245,Z6680,Z2245,Z2245⟩,Z3735⟩,⟨⟨Z538,Z4972,Z538,Z538⟩,⟨(R u62 Z1520 62),(R Z5755 u114 114),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2556 u114 114) u115 115),Z6926,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z4016⟩,⟨⟨(R u71 Z748 71),Z5264,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5848 u124 124),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4340 u27 27) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4554,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z825 1),(R Z5292 u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1900,Z5968,Z1900,Z1900⟩,(R u126 Z3202 126)⟩,⟨⟨Z268,Z4770,Z268,Z268⟩,⟨Z1082,(R Z5398 u115 115),Z1082,Z1082⟩,⟨(R u121 Z2117 121),Z6384,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3534⟩,⟨⟨(R u65 Z431 65),Z4885,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1302 28),Z5542,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6756,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3821⟩,⟨⟨(R u80 Z585 80),(R (R Z5033 u109 109) u120 120),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u1 Z1677 1),(R (R Z5786 u120 120) u124 124),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2769 u119 119),Z7114,(R Z2769 u119 119),(R Z2769 u119 119)⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4602 u115 115),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z892 84),(R Z5316 u27 27),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1954,Z6052,Z1954,Z1954⟩,Z3324⟩,⟨⟨(R u7 Z304 7),(R Z4791 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R Z5422 u27 27),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨Z2185,Z6476,Z2185,Z2185⟩,Z3606⟩,⟨⟨Z476,Z4926,Z476,Z476⟩,⟨(R Z1392 u92 92),(R (R Z5578 u115 115) u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6857,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3866⟩,⟨⟨(R Z651 u109 109),Z5198,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1734 u36 36),(R (R Z5808 u115 115) u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7275,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4662 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5335 u115 115),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1992 7),Z6144,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3382⟩,⟨⟨(R u71 Z329 71),(R (R Z4811 u27 27) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5471 u27 27) u124 124),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2225,Z6604,Z2225,Z2225⟩,Z3675⟩,⟨⟨Z493,(R Z4946 u114 114),Z493,Z493⟩,⟨Z1484,(R (R Z5730 u109 109) u124 124),Z1484,Z1484⟩,⟨(R u80 Z2493 80),Z6893,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3976⟩,⟨⟨(R u7 Z719 7),Z5225,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1796 100),(R (R (R Z5830 u109 109) u115 115) u124 124),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u121 Z2958 121),Z7627,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4299⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4722 u120 120) u124 124),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1051,(R Z5379 u120 120),Z1051,Z1051⟩,⟨Z2054,Z6244,Z2054,Z2054⟩,Z3452⟩,⟨⟨(R u71 Z366 71),(R Z4866 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1265 121),(R (R Z5491 u27 27) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2252,Z6717,Z2252,Z2252⟩,Z3758⟩,⟨⟨Z544,(R Z4976 u120 120),Z544,Z544⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5759 u124 124),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R Z2585 u54 54),Z6955,(R Z2585 u54 54),(R Z2585 u54 54)⟩,(R Z4026 u114 114)⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R Z5271 u114 114),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u57 Z3021 57),(R (R Z4350 u27 27) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4566 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z5296 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1919 u109 109),Z5988,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u63 (R u55 Z3228 55) 63)⟩,⟨⟨Z289,(R Z4776 u109 109),Z289,Z289⟩,⟨Z1105,(R (R Z5403 u114 114) u115 115),Z1105,Z1105⟩,⟨Z2136,Z6416,Z2136,Z2136⟩,Z3550⟩,⟨⟨Z446,(R Z4890 u114 114),Z446,Z446⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5553 u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u126 Z2391 126),Z6761,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3830⟩,⟨⟨Z609,(R Z5043 u114 114),Z609,Z609⟩,⟨(R u65 Z1694 65),(R (R Z5793 u109 109) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2807 126),Z7160,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4614 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z915 u114 114),(R Z5320 u27 27),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1971,Z6072,Z1971,Z1971⟩,Z3335⟩,⟨⟨(R u7 Z315 7),Z4795,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z5427 u27 27),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,Z6504,Z2189,Z2189⟩,Z3632⟩,⟨⟨Z481,(R Z4931 u114 114),Z481,Z481⟩,⟨(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R Z5584 u120 120) u124 124),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32)⟩,⟨(R Z2452 u127 127),Z6869,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3875⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z5202 u114 114),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u100 Z1749 100),(R (R Z5814 u120 120) u124 124),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2945 57),Z7329,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4256 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4674 u114 114) u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5364,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u55 (R u7 Z1997 7) 55),Z6172,(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,Z3388⟩,⟨⟨(R u71 Z333 71),(R Z4824 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5476 u27 27) u115 115),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2236,Z6620,Z2236,Z2236⟩,Z3691⟩,⟨⟨(R Z518 u27 27),(R Z4952 u27 27),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1496 u94 94),(R Z5736 u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2501,Z6897,Z2501,Z2501⟩,Z3988⟩,⟨⟨(R u7 Z725 7),(R Z5230 u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5838 u114 114) u115 115),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u121 Z2962 121),Z7682,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4314 u27 27)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4736 u27 27),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1058,(R Z5384 u114 114),Z1058,Z1058⟩,⟨(R u100 Z2061 100),Z6260,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3489⟩,⟨⟨Z387,(R Z4871 u115 115),Z387,Z387⟩,⟨(R u121 Z1274 121),(R (R (R Z5496 u27 27) u114 114) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2261,Z6725,Z2261,Z2261⟩,Z3763⟩,⟨⟨(R u28 Z549 28),(R Z5009 u120 120),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u96 Z1584 96),Z5770,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u55 Z2632 55),Z6987,(R u55 Z2632 55),(R u55 Z2632 55)⟩,Z4036⟩,⟨⟨(R u80 Z797 80),(R Z5275 u124 124),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5869 u120 120) u124 124),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u121 Z3060 121),(R (R Z4364 u27 27) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4402 u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 (R u80 Z804 80) 96),(R Z5282 u120 120),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1885,Z5906,Z1885,Z1885⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4745 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1073,(R Z5390 u109 109),Z1073,Z1073⟩,⟨(R Z2080 u120 120),Z6284,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3505⟩,⟨⟨(R u65 Z418 65),(R (R Z4877 u109 109) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,(R (R Z5503 u27 27) u120 120),Z1288,Z1288⟩,⟨(R u100 Z2277 100),Z6735,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3782⟩,⟨⟨Z561,(R Z5016 u115 115),Z561,Z561⟩,⟨(R u96 (R u80 Z1652 80) 96),(R (R Z5776 u114 114) u120 120),(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7049,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4578 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R Z5303 u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,Z6016,Z1925,Z1925⟩,Z3317⟩,⟨⟨Z294,(R Z4781 u120 120),Z294,Z294⟩,⟨(R Z1126 u94 94),(R (R Z5409 u115 115) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2161 u46 46),Z6436,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3581⟩,⟨⟨Z459,(R (R Z4896 u115 115) u124 124),Z459,Z459⟩,⟨Z1384,(R (R Z5563 u109 109) u120 120),Z1384,Z1384⟩,⟨(R u63 Z2404 63),Z6795,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3854⟩,⟨⟨Z625,(R (R Z5049 u115 115) u124 124),Z625,Z625⟩,⟨(R u65 Z1703 65),(R Z5799 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 (R u55 Z2830 55) 63),Z7224,(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩,Z4200⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4634 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R Z5325 u27 27) u124 124),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1976,Z6104,Z1976,Z1976⟩,Z3357⟩,⟨⟨(R u71 Z321 71),(R Z4803 u27 27),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R Z5464 u27 27),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2204,Z6524,Z2204,Z2204⟩,Z3647⟩,⟨⟨Z486,(R Z4937 u27 27),Z486,Z486⟩,⟨Z1459,Z5713,Z1459,Z1459⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6884,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3880⟩,⟨⟨(R u80 Z682 80),(R (R Z5214 u27 27) u109 109),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1787 u36 36),(R (R Z5821 u109 109) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2951 121),Z7513,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4278⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4696 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,(R Z5371 u124 124),Z1025,Z1025⟩,⟨(R u71 Z2018 71),Z6200,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3424⟩,⟨⟨(R u7 Z340 7),(R Z4856 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1220 84),(R (R (R Z5482 u27 27) u109 109) u114 114),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2241,Z6660,Z2241,Z2241⟩,Z3713⟩,⟨⟨Z526,(R (R Z4963 u27 27) u120 120),Z526,Z526⟩,⟨(R u62 Z1510 62),(R (R Z5750 u120 120) u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2516 57),Z6911,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z4010⟩,⟨⟨(R u71 Z742 71),Z5259,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R Z5844 u115 115) u120 120),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7827,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4334 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4530 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z5288 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1895,Z5942,Z1895,Z1895⟩,(R u126 Z3198 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4749 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R (R Z5394 u109 109) u120 120),Z1077,Z1077⟩,⟨(R u57 Z2095 57),Z6368,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3521⟩,⟨⟨(R u65 Z427 65),(R (R Z4881 u109 109) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1293,(R Z5537 u115 115),Z1293,Z1293⟩,⟨Z2310,Z6751,Z2310,Z2310⟩,Z3801⟩,⟨⟨(R u80 Z577 80),Z5022,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u1 Z1666 1),(R (R Z5781 u115 115) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2764,Z7083,Z2764,Z2764⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4594,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,(R Z5308 u124 124),Z882,Z882⟩,⟨(R (R Z1948 u46 46) u54 54),Z6036,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3321⟩,⟨⟨Z298,Z4788,Z298,Z298⟩,⟨(R u7 Z1132 7),(R (R Z5415 u120 120) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,Z6464,Z2177,Z2177⟩,Z3589⟩,⟨⟨Z470,Z4921,Z470,Z470⟩,⟨(R Z1389 u92 92),(R Z5573 u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 Z2417 63),Z6818,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3861⟩,⟨⟨(R Z647 u109 109),(R Z5193 u27 27),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1718,(R (R Z5804 u114 114) u120 120),Z1718,Z1718⟩,⟨(R u63 (R u55 Z2842 55) 63),Z7266,(R u63 (R u55 Z2842 55) 63),(R u63 (R u55 Z2842 55) 63)⟩,(R Z4230 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4654 u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z969 u115 115),(R Z5332 u109 109),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u7 Z1986 7),Z6124,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3375⟩,⟨⟨(R u71 Z326 71),(R (R Z4808 u27 27) u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1177 u119 119),(R (R Z5468 u27 27) u115 115),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2220,Z6584,Z2220,Z2220⟩,Z3663⟩,⟨⟨Z490,Z4943,Z490,Z490⟩,⟨(R Z1470 u61 61),(R Z5720 u115 115),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2485,Z6889,Z2485,Z2485⟩,Z3885⟩,⟨⟨(R Z703 u94 94),(R Z5218 u27 27),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1791,(R (R (R Z5826 u109 109) u114 114) u124 124),Z1791,Z1791⟩,⟨(R u121 Z2955 121),Z7585,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4709 u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1046,(R Z5376 u114 114),Z1046,Z1046⟩,⟨Z2044,Z6220,Z2044,Z2044⟩,Z3443⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4863 u115 115),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u57 Z1242 57),(R (R Z5488 u27 27) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2246,Z6692,Z2246,Z2246⟩,Z3737⟩,⟨⟨Z540,(R Z4973 u114 114),Z540,Z540⟩,⟨Z1553,(R Z5756 u115 115),Z1553,Z1553⟩,⟨Z2570,Z6928,Z2570,Z2570⟩,(R Z4018 u109 109)⟩,⟨⟨(R u71 Z749 71),(R Z5265 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1857 100),(R (R Z5850 u120 120) u124 124),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z3018,(R Z4344 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4556,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z827 1),(R Z5293 u115 115),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1903,Z5976,Z1903,Z1903⟩,(R u126 Z3205 126)⟩,⟨⟨Z269,Z4773,Z269,Z269⟩,⟨Z1088,Z5399,Z1088,Z1088⟩,⟨(R u121 Z2119 121),Z6392,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3545⟩,⟨⟨Z436,(R Z4886 u120 120),Z436,Z436⟩,⟨Z1305,Z5544,Z1305,Z1305⟩,⟨(R (R Z2319 u46 46) u61 61),Z6757,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3823⟩,⟨⟨(R Z596 u92 92),(R Z5036 u114 114),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u1 Z1678 1),(R (R Z5790 u109 109) u114 114),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2770,Z7124,Z2770,Z2770⟩,(R Z4098 u114 114)⟩⟩,⟨⟨⟨Z35,(R Z4603 u115 115),Z35,Z35⟩,⟨(R u84 Z901 84),(R Z5317 u27 27),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1956,Z6056,Z1956,Z1956⟩,Z3325⟩,⟨⟨(R u7 Z305 7),Z4792,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R (R Z5423 u27 27) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2186,Z6480,Z2186,Z2186⟩,Z3610⟩,⟨⟨Z478,Z4927,Z478,Z478⟩,⟨Z1393,(R (R Z5579 u115 115) u124 124),Z1393,Z1393⟩,⟨(R Z2449 u109 109),Z6858,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3868⟩,⟨⟨Z652,Z5199,Z652,Z652⟩,⟨(R u100 Z1739 100),(R (R Z5809 u115 115) u124 124),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2933 57),Z7278,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4244 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4664 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5337 u120 120),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u55 (R u7 Z1993 7) 55),Z6148,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,Z3384⟩,⟨⟨(R u71 Z330 71),(R Z4820 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z5473 u27 27) u109 109),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2226,Z6608,Z2226,Z2226⟩,Z3677⟩,⟨⟨(R Z514 u27 27),(R Z4947 u115 115),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1485,(R Z5732 u114 114),Z1485,Z1485⟩,⟨(R u80 Z2495 80),Z6894,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3982⟩,⟨⟨(R u7 Z720 7),Z5226,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1817 u115 115),(R (R Z5832 u109 109) u120 120),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u121 Z2959 121),Z7639,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4301 u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4724 u120 120) u124 124),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1053,(R Z5380 u124 124),Z1053,Z1053⟩,⟨(R Z2055 u36 36),Z6245,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3454⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4868 u109 109),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1268 121),(R (R Z5492 u27 27) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2254,Z6719,Z2254,Z2254⟩,Z3759⟩,⟨⟨Z545,(R Z4977 u124 124),Z545,Z545⟩,⟨(R u96 Z1580 96),(R (R Z5766 u109 109) u124 124),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6968,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,(R Z4030 u115 115)⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R Z5272 u115 115),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5863 u115 115) u120 120),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4352 u27 27) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4568 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R (R Z5298 u114 114) u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1921 u109 109),Z5996,(R Z1921 u109 109),(R Z1921 u109 109)⟩,(R u63 (R u55 Z3229 55) 63)⟩,⟨⟨Z290,Z4777,Z290,Z290⟩,⟨Z1108,(R Z5404 u114 114),Z1108,Z1108⟩,⟨Z2145,Z6420,Z2145,Z2145⟩,Z3564⟩,⟨⟨Z452,(R (R Z4891 u114 114) u120 120),Z452,Z452⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5554 u115 115),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u126 Z2393 126),Z6767,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3833⟩,⟨⟨Z615,(R (R Z5044 u114 114) u120 120),Z615,Z615⟩,⟨(R u65 Z1695 65),(R (R Z5794 u109 109) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2818 126),Z7167,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4190⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4616 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R (R Z5321 u27 27) u114 114),Z917,Z917⟩,⟨Z1972,Z6076,Z1972,Z1972⟩,Z3351⟩,⟨⟨(R u7 Z317 7),(R Z4796 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R (R Z5428 u27 27) u120 120),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨Z2191,Z6508,Z2191,Z2191⟩,Z3633⟩,⟨⟨Z482,(R Z4932 u115 115),Z482,Z482⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),Z5708,(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6870,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3876⟩,⟨⟨(R Z677 u46 46),(R Z5203 u115 115),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u100 Z1753 100),(R (R Z5817 u109 109) u114 114),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2946 57),Z7340,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4258⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4676 u114 114) u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5366,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u71 Z2007 71),Z6180,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3390⟩,⟨⟨Z334,Z4849,Z334,Z334⟩,⟨(R u84 Z1209 84),(R Z5477 u27 27),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2237,Z6632,Z2237,Z2237⟩,Z3696⟩,⟨⟨(R Z519 u27 27),(R Z4956 u27 27),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1497 u94 94),(R (R Z5741 u114 114) u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2507,Z6898,Z2507,Z2507⟩,(R Z3990 u27 27)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5231,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u100 Z1848 100),(R Z5839 u114 114),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2963 121),Z7701,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4316 u27 27)⟩⟩,⟨⟨⟨Z194,Z4737,Z194,Z194⟩,⟨Z1064,(R Z5385 u115 115),Z1064,Z1064⟩,⟨(R u100 Z2067 100),Z6264,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3498⟩,⟨⟨(R u1 Z389 1),Z4872,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R (R (R Z5497 u27 27) u114 114) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2269,Z6726,Z2269,Z2269⟩,Z3775⟩,⟨⟨(R u28 Z554 28),(R Z5010 u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u96 Z1585 96),(R Z5771 u120 120),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2637 u52 52),Z6988,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4038 u120 120)⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R Z5277 u109 109),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R u100 Z1866 100),Z5878,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R (R Z3069 u115 115) u124 124) u127 127),Z4382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4408,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z806 80),(R Z5283 u124 124),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1888,Z5918,Z1888,Z1888⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4746 u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1074,(R (R Z5391 u109 109) u114 114),Z1074,Z1074⟩,⟨Z2083,Z6352,Z2083,Z2083⟩,Z3506⟩,⟨⟨(R u65 Z421 65),(R (R Z4878 u109 109) u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1289 28),(R (R Z5504 u27 27) u124 124),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u100 Z2279 100),Z6743,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3783⟩,⟨⟨(R u28 Z562 28),Z5017,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R Z5777 u114 114) u124 124),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2751,Z7050,Z2751,Z2751⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4582 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R (R Z5304 u115 115) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,Z6020,Z1928,Z1928⟩,Z3318⟩,⟨⟨Z295,(R Z4782 u124 124),Z295,Z295⟩,⟨(R Z1127 u94 94),(R (R Z5410 u115 115) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2162 u46 46),Z6440,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3582⟩,⟨⟨Z461,(R Z4898 u120 120),Z461,Z461⟩,⟨Z1385,(R (R Z5564 u109 109) u124 124),Z1385,Z1385⟩,⟨(R u63 Z2407 63),Z6798,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3858⟩,⟨⟨Z628,(R Z5051 u120 120),Z628,Z628⟩,⟨(R u65 Z1704 65),(R Z5800 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 (R u55 Z2834 55) 63),Z7234,(R u63 (R u55 Z2834 55) 63),(R u63 (R u55 Z2834 55) 63)⟩,Z4214⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4636 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z943 u27 27),Z5329,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1977,Z6108,Z1977,Z1977⟩,Z3359⟩,⟨⟨(R u71 Z322 71),(R Z4804 u27 27),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R (R Z5465 u27 27) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,Z6572,Z2207,Z2207⟩,Z3649⟩,⟨⟨Z487,Z4938,Z487,Z487⟩,⟨Z1461,(R Z5714 u120 120),Z1461,Z1461⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6885,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3881⟩,⟨⟨Z683,(R Z5215 u27 27),Z683,Z683⟩,⟨(R Z1788 u36 36),(R (R (R Z5823 u109 109) u114 114) u115 115),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2952 121),Z7518,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4280⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4700 u115 115) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1028,Z5373,Z1028,Z1028⟩,⟨(R u71 Z2021 71),Z6208,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3425⟩,⟨⟨(R u7 Z341 7),Z4859,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1222 96),(R (R (R Z5483 u27 27) u109 109) u115 115),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2242,Z6664,Z2242,Z2242⟩,Z3716⟩,⟨⟨Z529,Z4968,Z529,Z529⟩,⟨(R u62 Z1518 62),(R Z5753 u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u121 Z2550 121),Z6912,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4012⟩,⟨⟨(R u71 Z745 71),Z5261,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1853 100),(R (R Z5845 u115 115) u124 124),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7837,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4336 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4532 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z819 1),(R (R Z5289 u109 109) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1897,Z5956,Z1897,Z1897⟩,(R u126 Z3200 126)⟩,⟨⟨Z247,Z4768,Z247,Z247⟩,⟨Z1078,(R (R Z5395 u109 109) u124 124),Z1078,Z1078⟩,⟨(R u57 Z2102 57),Z6376,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3524⟩,⟨⟨(R u65 Z428 65),(R Z4883 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1299 28),Z5538,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2313,Z6752,Z2313,Z2313⟩,Z3803⟩,⟨⟨(R u80 Z579 80),(R Z5023 u114 114),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u1 Z1672 1),(R Z5783 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2766 u119 119),Z7084,(R Z2766 u119 119),(R Z2766 u119 119)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z885 u20 20),(R (R Z5310 u120 120) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6040,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3322⟩,⟨⟨(R u7 Z302 7),Z4789,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),(R Z5420 u27 27),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,Z6468,Z2180,Z2180⟩,Z3591⟩,⟨⟨Z472,(R Z4922 u27 27),Z472,Z472⟩,⟨(R Z1390 u92 92),(R (R Z5575 u114 114) u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2432,Z6825,Z2432,Z2432⟩,Z3862⟩,⟨⟨(R Z649 u109 109),Z5194,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1729,(R (R Z5805 u114 114) u124 124),Z1729,Z1729⟩,⟨(R u55 Z2848 55),Z7267,(R u55 Z2848 55),(R u55 Z2848 55)⟩,(R Z4234 u115 115)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4656 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),Z5333,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u55 (R u7 Z1987 7) 55),Z6128,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,Z3376⟩,⟨⟨(R u71 Z327 71),(R Z4809 u27 27),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,(R Z5469 u27 27),Z1182,Z1182⟩,⟨Z2222,Z6588,Z2222,Z2222⟩,Z3668⟩,⟨⟨Z491,(R Z4944 u109 109),Z491,Z491⟩,⟨(R Z1471 u61 61),(R Z5723 u124 124),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u80 Z2487 80),Z6890,(R u80 Z2487 80),(R u80 Z2487 80)⟩,(R Z3966 u124 124)⟩,⟨⟨Z705,(R (R Z5219 u27 27) u120 120),Z705,Z705⟩,⟨(R u100 Z1792 100),(R (R Z5828 u109 109) u115 115),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 Z2956 121),Z7615,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4294 u115 115)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4714 u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1047,(R Z5377 u115 115),Z1047,Z1047⟩,⟨(R Z2052 u36 36),Z6224,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3446⟩,⟨⟨(R u71 Z363 71),Z4864,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1253 57),(R (R Z5489 u27 27) u115 115),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2248,Z6713,Z2248,Z2248⟩,Z3739⟩,⟨⟨Z541,(R Z4974 u115 115),Z541,Z541⟩,⟨(R u63 Z1568 63),Z5757,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6929,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,(R Z4020 u109 109)⟩,⟨⟨(R u71 Z751 71),Z5268,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4346 u27 27) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4562,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z828 1),Z5294,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1909,Z5980,Z1909,Z1909⟩,(R u126 Z3207 126)⟩,⟨⟨Z270,Z4774,Z270,Z270⟩,⟨(R Z1101 u54 54),(R Z5400 u120 120),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 Z2123 121),Z6404,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3546⟩,⟨⟨Z440,(R Z4887 u124 124),Z440,Z440⟩,⟨Z1313,(R Z5549 u124 124),Z1313,Z1313⟩,⟨(R u126 Z2386 126),Z6759,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3827⟩,⟨⟨Z599,(R Z5037 u115 115),Z599,Z599⟩,⟨(R u65 Z1689 65),(R (R Z5791 u109 109) u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2771 u119 119),Z7155,(R Z2771 u119 119),(R Z2771 u119 119)⟩,(R Z4102 u115 115)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4608,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z902 84),(R Z5318 u27 27),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1957,Z6060,Z1957,Z1957⟩,Z3326⟩,⟨⟨(R u7 Z306 7),(R Z4793 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R Z5424 u27 27),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2187,Z6484,Z2187,Z2187⟩,Z3613⟩,⟨⟨Z479,Z4928,Z479,Z479⟩,⟨(R u28 Z1410 28),(R Z5581 u120 120),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6865,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3873⟩,⟨⟨Z657,(R Z5200 u109 109),Z657,Z657⟩,⟨(R u100 Z1740 100),(R Z5811 u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2939 57),Z7284,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4666 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5338 u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u7 Z1995 7),Z6152,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3385⟩,⟨⟨(R u71 Z331 71),(R Z4821 u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1205 u20 20),(R Z5474 u27 27),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2232,Z6612,Z2232,Z2232⟩,Z3689⟩,⟨⟨Z515,(R Z4949 u120 120),Z515,Z515⟩,⟨Z1487,(R Z5733 u115 115),Z1487,Z1487⟩,⟨(R u80 Z2498 80),Z6895,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3984⟩,⟨⟨(R u7 Z722 7),Z5228,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1845 100),(R (R Z5833 u109 109) u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2960 121),Z7656,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4734,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1054,(R Z5382 u109 109),Z1054,Z1054⟩,⟨(R u100 Z2057 100),Z6248,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3456⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4869,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1270 121),(R (R (R Z5494 u27 27) u114 114) u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2255,Z6720,Z2255,Z2255⟩,Z3760⟩,⟨⟨Z546,(R Z5007 u115 115),Z546,Z546⟩,⟨(R u96 Z1581 96),(R Z5768 u114 114),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u55 Z2630 55),Z6978,(R u55 Z2630 55),(R u55 Z2630 55)⟩,(R Z4032 u115 115)⟩,⟨⟨(R u80 Z795 80),Z5273,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u100 Z1862 100),(R (R Z5864 u115 115) u124 124),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4356 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4569 u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z5299 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1922 u109 109),Z6004,(R Z1922 u109 109),(R Z1922 u109 109)⟩,(R u63 (R u55 Z3231 55) 63)⟩,⟨⟨Z291,(R Z4778 u114 114),Z291,Z291⟩,⟨Z1114,(R (R Z5405 u114 114) u120 120),Z1114,Z1114⟩,⟨Z2151,Z6424,Z2151,Z2151⟩,Z3566⟩,⟨⟨Z453,(R (R Z4892 u114 114) u124 124),Z453,Z453⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5557 u124 124),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u126 Z2394 126),Z6775,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3835⟩,⟨⟨Z620,(R (R Z5045 u114 114) u124 124),Z620,Z620⟩,⟨(R u65 Z1698 65),(R Z5796 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2821 u114 114) u120 120),Z7185,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,Z4192⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4624 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z5322 u27 27) u115 115),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1973,Z6080,Z1973,Z1973⟩,Z3352⟩,⟨⟨(R u71 Z318 71),(R Z4797 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u55 (R u7 Z1149 7) 55),(R (R Z5459 u27 27) u115 115),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨Z2194,Z6512,Z2194,Z2194⟩,Z3642⟩,⟨⟨Z483,Z4933,Z483,Z483⟩,⟨Z1447,Z5710,Z1447,Z1447⟩,⟨Z2454,Z6871,Z2454,Z2454⟩,Z3877⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z5204,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1756,(R (R Z5818 u109 109) u115 115),Z1756,Z1756⟩,⟨(R u57 Z2947 57),Z7389,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4260⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4682 u114 114) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5367 u114 114),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u71 Z2010 71),Z6184,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3412⟩,⟨⟨(R u7 Z335 7),(R Z4853 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u96 Z1210 96),(R (R Z5478 u27 27) u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2238,Z6636,Z2238,Z2238⟩,Z3708⟩,⟨⟨Z522,(R Z4959 u27 27),Z522,Z522⟩,⟨(R Z1498 u94 94),(R Z5743 u115 115),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2509 57),Z6903,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z3992 u27 27)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5232 u120 120),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u100 Z1849 100),(R (R Z5840 u114 114) u120 120),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2964 121),Z7727,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4328 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4740,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1067,Z5386,Z1067,Z1067⟩,⟨(R u100 Z2069 100),Z6268,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3500⟩,⟨⟨(R u1 Z392 1),(R Z4873 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R (R Z5499 u27 27) u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 Z2270 100),Z6728,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3776⟩,⟨⟨Z555,Z5012,Z555,Z555⟩,⟨(R Z1605 u127 127),(R Z5772 u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2719,Z7005,Z2719,Z2719⟩,(R Z4040 u120 120)⟩,⟨⟨(R u96 (R u80 Z800 80) 96),Z5278,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1871,Z5890,Z1871,Z1871⟩,(R u28 Z3081 28),Z4386⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29518 ok29518)
