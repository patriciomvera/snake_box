import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s37911 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 8191210140623480274976) (lf 90117)) (node (lf 837764100167843978) (lf 13422362664) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8781650092566125297862) (lf 8412670166292385923136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407076245678) (lf 114361021456464) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 95118293049477) (lf 12483387450) (lf 909831590145245246) (lf 95118293049477)) (node (lf 1396149973036711974) (lf 8265060173910305767468) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 1777877) (lf 981901274113589332) (lf 1777877) (lf 1777877)) (node (lf 1007723) (lf 5682263782215928414216) (lf 1007723) (lf 1007723))) (node (node (lf 1269787) (lf 9150359765465805717532) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 13690830900) (lf 1630403) (lf 1630403)) (node (lf 1585320401054597152) (lf 1130507969201946632) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490077) (lf 8191020978444014092300) (lf 3490077) (lf 3490077))) (node (node (lf 1008911880453062800) (lf 123155772080156) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14564270217) (lf 1117018059967332406) (lf 14564270217) (lf 14564270217)) (node (lf 9076870068535266164902) (lf 1103496268653133856) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178833) (lf 792724803814735892) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1089541) (lf 1035913685531148316) (lf 972874287541846052) (lf 1089541)) (node (lf 103915728511117) (lf 1035947767908483112) (lf 103915728511117) (lf 103915728511117)) (node (lf 8265082710607389065360) (lf 126456722931776) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811059) (lf 138002266783818) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 116557561544788) (lf 1071965575314260038) (lf 1695919)) (node (lf 9224227824150620029098) (lf 1008900881645305900) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 8486511200076538052698) (lf 1794139) (lf 1794139)) (node (lf 2007261) (lf 8781388844198808289288) (lf 2007261) (lf 2007261))) (node (node (lf 18143888236565) (lf 981870486713974812) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295834757) (lf 15301640244) (lf 14295834757) (lf 14295834757)) (node (lf 9445746397716005126304) (lf 1130496974353940492) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162411) (lf 828750301761896460) (lf 3162411) (lf 3162411))) (node (node (lf 8338730055520019054755) (lf 94565113888808) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 8043681238323460374586) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121032777) (lf 1130512369127571492) (lf 8121032777) (lf 8121032777)) (node (lf 3473755) (lf 7010483408616565243930) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1351813) (lf 94567328989228) (lf 891813892429758502) (lf 1351813)) (node (lf 11879702699) (lf 136347495776296) (lf 11879702699) (lf 11879702699)) (node (lf 12544308436063486623764) (lf 1008916274808094792) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1859763) (lf 1130531062570352702) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 1117018061242564708) (lf 8560199086184591867974) (lf 11879587985)) (node (lf 11732417495893935505438) (lf 125351036895284) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9224371956382669815962) (lf 1035951066711900256) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3416479) (lf 855785093397463048) (lf 3416479) (lf 3416479))) (node (node (lf 103914386137229) (lf 7379562406379015110684) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736546106338197510) (lf 12885426230) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 107598678076773038304280612) (lf 1130496974890811412) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424567) (lf 891809492638416908) (lf 3424567) (lf 3424567))) (node (node (lf 1368103) (lf 109955995058216) (lf 1368103) (lf 1368103)) (node (lf 121510062301387) (lf 8412670162993851039802) (lf 121510062301387) (lf 121510062301387)) (node (lf 61030211084331) (lf 1130512369261789222) (lf 61030211084331) (lf 61030211084331)) (node (lf 3506533) (lf 972874286870757402) (lf 3506533) (lf 3506533)))) (node (node (node (lf 221195) (lf 109960491499574) (lf 855780697632653354) (lf 221195)) (node (lf 864788446912544912) (lf 94565113970732) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728711) (lf 981896876067078220) (lf 1728711) (lf 1728711)) (node (lf 2040055) (lf 1130525566220091472) (lf 2040055) (lf 2040055))) (node (node (lf 1777813) (lf 837755296490520604) (lf 1777813) (lf 1777813)) (node (lf 106115691323553) (lf 1026926274868150324) (lf 106115691323553) (lf 106115691323553)) (node (lf 12913153249393756454942) (lf 138001460928574) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162383) (lf 8560226073697495678984) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293649) (lf 9150503880653881835548) (lf 53330676293649) (lf 53330676293649)) (node (lf 57729796874249) (lf 1008922871206674486) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029808365639) (lf 1130531060154433562) (lf 61029808365639) (lf 61029808365639)) (node (lf 3506497) (lf 6125012668180596998164) (lf 3506497) (lf 3506497))) (node (node (lf 57727112224777) (lf 12482723880) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302214727) (lf 1116994970223198266) (lf 5302214727) (lf 5302214727)) (node (lf 892973) (lf 1130517867088445482) (lf 892973) (lf 892973)) (node (lf 3457393) (lf 8781623041275036631066) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 155655) (lf 3441021) (lf 7969930276531855818784) (lf 155655)) (node (lf 59926403964941) (lf 112157300195368) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436448841) (lf 8265123235300205346880) (lf 5436448841) (lf 5436448841)) (node (lf 1657385143260479568) (lf 138003608895582) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7526974222789667537028) (lf 12886040640) (lf 1044949474571255888) (lf 7526974222789667537028)) (node (lf 1396180759832092710) (lf 9150503889449974857772) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 16711885001) (lf 1008922871877861460) (lf 16711885001) (lf 16711885001)) (node (lf 2056379) (lf 7969660047360073564168) (lf 2056379) (lf 2056379))) (node (node (lf 50031738724379) (lf 864776894657495068) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 14227767348) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490641) (lf 1103496267042521096) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244321) (lf 6125012663782550487052) (lf 3244321) (lf 3244321))) (node (node (lf 2886000675) (lf 125354795368476) (lf 2886000675) (lf 2886000675)) (node (lf 8560262142083443769480) (lf 16643981366) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500755045) (lf 1130525562998865952) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375445) (lf 936845489449074708) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409392645) (lf 10469212171) (lf 891813892295540772) (lf 1409392645)) (node (lf 8707709976289488486564) (lf 1026943867054456872) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229187940496) (lf 7822338331533634011208) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056437) (lf 134705074077790) (lf 2056437) (lf 2056437))) (node (node (lf 2214731789) (lf 1008926172627337306) (lf 1044949475108126800) (lf 2214731789)) (node (lf 9224227823600260169882) (lf 9150611975841031946284) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696389844703002650) (lf 1026940568922259546) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1810621) (lf 7305658325498614562824) (lf 1810621) (lf 1810621))) (node (node (lf 1279039888305635348) (lf 85769020948508) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15369609349) (lf 16643981364) (lf 15369609349) (lf 15369609349)) (node (lf 6913040483) (lf 1130507969470382092) (lf 6913040483) (lf 6913040483)) (node (lf 3391789) (lf 7969714092754625363980) (lf 3391789) (lf 3391789))) (node (node (lf 55528357437477) (lf 102258474123304) (lf 55528357437477) (lf 55528357437477)) (node (lf 927853687049044106) (lf 900822187169611834) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 108807751456828358694338600) (lf 1103500666968145956) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211615) (lf 7969714100451206758426) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1122313) (lf 9328574516) (lf 999900283486847014) (lf 1122313)) (node (lf 11745452199) (lf 864785690750517292) (lf 11745452199) (lf 11745452199)) (node (lf 14832836821) (lf 9150611991234194735176) (lf 14832836821) (lf 14832836821)) (node (lf 991349) (lf 1130522267014070342) (lf 991349) (lf 991349))) (node (node (lf 1220629) (lf 1117019160754192486) (lf 8781587036667273412678) (lf 1220629)) (node (lf 105565935583406) (lf 864793387331960884) (lf 105565935583406) (lf 105565935583406)) (node (lf 14832853149) (lf 15033253984) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 999900281473581064) (lf 3547567) (lf 3547567))) (node (node (lf 8117414157133615939724) (lf 864776897476165660) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15503777987) (lf 1008916274136809526) (lf 15503777987) (lf 15503777987)) (node (lf 15638241507) (lf 1130493676758532122) (lf 15638241507) (lf 15638241507)) (node (lf 3440955) (lf 936849886958714892) (lf 3440955) (lf 3440955))) (node (node (lf 56628540203047) (lf 125351036895272) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832771277) (lf 8412697184591615311930) (lf 14832771277) (lf 14832771277)) (node (lf 61030076604459) (lf 1130522264866586662) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457383) (lf 936849887898239002) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1269899) (lf 123154631229494) (lf 855785095679164458) (lf 1269899)) (node (lf 3691421747) (lf 8412580083304722071596) (lf 3691421747) (lf 3691421747)) (node (lf 2023623) (lf 123158993305676) (lf 2023623) (lf 2023623)) (node (lf 1693419988264583272) (lf 1130534362850115672) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1515657) (lf 981870486713860124) (lf 1515657) (lf 1515657)) (node (lf 106115557105825) (lf 918844280247222324) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025195727) (lf 1130488177992351752) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293455) (lf 5682263784414951669772) (lf 3293455) (lf 3293455))) (node (node (lf 87046201075363972919820304) (lf 9150539909450900865052) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14027399367) (lf 1117009263874179126) (lf 14027399367) (lf 14027399367)) (node (lf 108203214755541699262988326) (lf 1103473178908606496) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3211591) (lf 7453178241490100633620) (lf 3211591) (lf 3211591))) (node (node (lf 1400875) (lf 981890277923356712) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 7822320312737077985344) (lf 7449731143) (lf 7449731143)) (node (lf 15906676941) (lf 1130534359763107882) (lf 15906676941) (lf 15906676941)) (node (lf 3359091) (lf 8560036935707285307424) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 8781695102167609573408) (lf 77978150488493595035746308)) (node (lf 1351139264859242508) (lf 1008922871206674472) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 114912858317001) (lf 8412724209487914467392) (lf 114912858317001) (lf 114912858317001)) (node (lf 1007735) (lf 134706147754094) (lf 1007735) (lf 1007735))) (node (node (lf 253969) (lf 13422911560) (lf 891817192172601406) (lf 253969)) (node (lf 34638576050203) (lf 954857686116761644) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272277) (lf 9150611997831264501844) (lf 15101272277) (lf 15101272277)) (node (lf 2056429) (lf 792721504474497032) (lf 2056429) (lf 2056429))) (node (node (lf 85232590831888008332066826) (lf 1026906483658752028) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14295834819) (lf 1117012562409111604) (lf 14295834819) (lf 14295834819)) (node (lf 123709890896033) (lf 1130531058946473992) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162407) (lf 7305604284502109274124) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 1116978477548781596) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 8043645209526441345082) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047274569) (lf 134701986906148) (lf 7047274569) (lf 7047274569)) (node (lf 3490133) (lf 972878684514615316) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000343173) (lf 9329000488) (lf 8781695104366632828964) (lf 10000343173)) (node (lf 8707709976289488437388) (lf 15033172008) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698586323) (lf 9150503904843137646664) (lf 14698586323) (lf 14698586323)) (node (lf 2056439) (lf 891817187676307518) (lf 2056439) (lf 2056439))) (node (node (lf 5436088337) (lf 14630871130) (lf 7674737351848366751806) (lf 5436088337)) (node (lf 12953559213) (lf 1116987273641803820) (lf 12953559213) (lf 12953559213)) (node (lf 121510733373595) (lf 9150621008329054142554) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248821441) (lf 8781397851398063046664) (lf 17248821441) (lf 17248821441))) (node (node (lf 88521223397525) (lf 7379535384781250838556) (lf 88521223397525) (lf 88521223397525)) (node (lf 1026932878649868420) (lf 981886979388424246) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 15504023779) (lf 1130517865075179532) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 792724803277864972) (lf 3375413) (lf 3375413))) (node (node (lf 125905692565667) (lf 116553870114856) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 8265060181606887161914) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 1130534359360454692) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342687) (lf 828753601236353050) (lf 3342687) (lf 3342687)))) (node (node (node (lf 79791760605864921497911300) (lf 119856096297012) (lf 7969885243834116915238) (lf 79791760605864921497911300)) (node (lf 16040452263) (lf 1026915279751774252) (lf 16040452263) (lf 16040452263)) (node (lf 14564352199) (lf 1117002666804592712) (lf 14564352199) (lf 14564352199)) (node (lf 2040053) (lf 1130534361642156102) (lf 2040053) (lf 2040053))) (node (node (lf 10182981046450943836164) (lf 868359) (lf 8560226109981379395658) (lf 10182981046450943836164)) (node (lf 12819316910) (lf 1008908577555300404) (lf 12819316910) (lf 12819316910)) (node (lf 14832804045) (lf 126459138850916) (lf 14832804045) (lf 14832804045)) (node (lf 3227913) (lf 7969849198544423469064) (lf 3227913) (lf 3227913))) (node (node (lf 4228128799) (lf 8265042150715703230492) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852103) (lf 13422362678) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 134702523695130) (lf 15638241445) (lf 15638241445)) (node (lf 3162431) (lf 8560181039900245147660) (lf 3162431) (lf 3162431))) (node (node (lf 11678310562) (lf 442408) (lf 11678310562) (lf 11678310562)) (node (lf 14832738445) (lf 119859250413626) (lf 14832738445) (lf 14832738445)) (node (lf 109412288167125515646877738) (lf 1130531060959739942) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359083) (lf 7453340374375221149722) (lf 3359083) (lf 3359083)))) (node (node (node (lf 42334217805837) (lf 136348770959414) (lf 108864000622662) (lf 42334217805837)) (node (lf 12483715234) (lf 7527172396562072010796) (lf 12483715234) (lf 12483715234)) (node (lf 66526963769429) (lf 1035940071595622476) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956185305) (lf 1130534363923857512) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416458901) (lf 85769020833820) (lf 12416458901) (lf 12416458901)) (node (lf 7121298999747529801888) (lf 1026930672914726964) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1843297) (lf 1130493675550572552) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 6272559594774731063308) (lf 3227925) (lf 3227925))) (node (node (lf 12953329821) (lf 8486484144393913319452) (lf 12953329821) (lf 12953329821)) (node (lf 119311039013063) (lf 1117012562409111606) (lf 119311039013063) (lf 119311039013063)) (node (lf 135805324288199) (lf 138000521756704) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342663) (lf 6051252713483388846100) (lf 3342663) (lf 3342663))) (node (node (lf 90068884532267570048622602) (lf 12885426216) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966989007) (lf 9150485886046581620800) (lf 14966989007) (lf 14966989007)) (node (lf 1957999) (lf 16845832368) (lf 1957999) (lf 1957999)) (node (lf 3375481) (lf 1044931881311469600) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335435) (lf 864776899690758172) (lf 101166882258980) (lf 1335435)) (node (lf 95119232770189) (lf 1117009263874179112) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724066449) (lf 1026926275271098432) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007715) (lf 138001461477438) (lf 1007715) (lf 1007715))) (node (node (lf 1433745) (lf 13690830859) (lf 999903583229689918) (lf 1433745)) (node (lf 11585104749883086422042) (lf 8486484153190006341676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136904298930377) (lf 1117009263874359380) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105581) (lf 7969714090555602108424) (lf 2105581) (lf 2105581))) (node (node (lf 119857237680266) (lf 837755296490635292) (lf 119857237680266) (lf 119857237680266)) (node (lf 15369674947) (lf 1117015860944044084) (lf 15369674947) (lf 15369674947)) (node (lf 141302345375905) (lf 1130488178260787212) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309863) (lf 8781343810401557757964) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 864785690750451752) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385855918090) (lf 864793390150582330) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7047258185) (lf 138001058660388) (lf 7047258185) (lf 7047258185)) (node (lf 3277145) (lf 6051252716781923729434) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074117765) (lf 94567328546860) (lf 936845490657034278) (lf 11074117765)) (node (lf 7449468971) (lf 15301640232) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 9150539933640156676168) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 1130517868430622782) (lf 2056419) (lf 2056419))) (node (node (lf 14026940557) (lf 15033171979) (lf 7969930293024530235454) (lf 14026940557)) (node (lf 1564735) (lf 112155286749236) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 136354072559706) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3252619) (lf 101166882029576) (lf 3252619) (lf 3252619))) (node (node (lf 103914386186389) (lf 8412553052910864777244) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630279) (lf 900825483422728246) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 1130534357749841932) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 7453250294686092181516) (lf 3506485) (lf 3506485))) (node (node (lf 1026915284114751620) (lf 126450682724392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124497688531386380) (lf 9150503897146556252218) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1117020816129425608) (lf 138000521805862) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375461) (lf 7674611231267590848538) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13490069641) (lf 136348770959412) (lf 8560226090190170095654) (lf 13490069641)) (node (lf 106114751766673) (lf 900814488306368556) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577667271) (lf 8486457149184428113996) (lf 16577667271) (lf 16577667271)) (node (lf 8121147495) (lf 1130531063375659082) (lf 8121147495) (lf 8121147495))) (node (node (lf 116558702747780) (lf 16644137080) (lf 8560289163674697580624) (lf 116558702747780)) (node (lf 21475368992) (lf 918839882200645684) (lf 21475368992) (lf 21475368992)) (node (lf 53332690034767) (lf 15435907174) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195149) (lf 8560181037701221892104) (lf 3195149) (lf 3195149))) (node (node (lf 6375858207) (lf 109961632350236) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964745) (lf 112157300195382) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616163) (lf 1130514567479771162) (lf 61029942616163) (lf 61029942616163)) (node (lf 3350935) (lf 8560262104693537964044) (lf 3350935) (lf 3350935))) (node (node (lf 126455515504802) (lf 981886979388424232) (lf 126455515504802) (lf 126455515504802)) (node (lf 5436465227) (lf 1026922976736215098) (lf 5436465227) (lf 5436465227)) (node (lf 7315742797) (lf 138001058709546) (lf 7315742797) (lf 7315742797)) (node (lf 3285391) (lf 7674755346455666966554) (lf 3285391) (lf 3285391)))) (node (node (node (lf 81000834017453136398098442) (lf 102261695397895) (lf 122058140155998) (lf 81000834017453136398098442)) (node (lf 11363716796102272647188) (lf 900814490588217388) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1549304248956297288) (lf 136353133035596) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 9445854497302812360888) (lf 792710509358055432) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12416458889) (lf 774704901438930972) (lf 12416458889) (lf 12416458889)) (node (lf 9445602263833815416992) (lf 13422362676) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 53332287299617) (lf 134701986676744) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277083) (lf 7305577262904345001996) (lf 3277083) (lf 3277083))) (node (node (lf 123708011454621) (lf 8412724189696705167388) (lf 123708011454621) (lf 123708011454621)) (node (lf 14564335817) (lf 123152416636982) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266394310) (lf 1130507970812559392) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375437) (lf 7010483405318030360596) (lf 3375437) (lf 3375437))) (node (node (lf 102815948431523) (lf 1026930672914726952) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 8412634137495366893632) (lf 16040714443) (lf 16040714443)) (node (lf 13503516619794991923246) (lf 134703731834954) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3473785) (lf 936849888300892192) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 7674737335355692335136) (lf 155653)) (node (lf 837765199679471754) (lf 954875276826345512) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1712209) (lf 954868681233039424) (lf 1712209) (lf 1712209)) (node (lf 131407076245678) (lf 138002669371472) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479093893) (lf 981890281211904064) (lf 972881984928546878) (lf 112710479093893)) (node (lf 11437512784544503578662) (lf 8412634126500250615852) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272265) (lf 119860995244116) (lf 15101272265) (lf 15101272265)) (node (lf 1007707) (lf 5903624711100845686792) (lf 1007707) (lf 1007707))) (node (node (lf 32437673631771) (lf 94568469331996) (lf 32437673631771) (lf 32437673631771)) (node (lf 1663171) (lf 1008922871206674484) (lf 1663171) (lf 1663171)) (node (lf 123710025212113) (lf 891787500862357512) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522845) (lf 8559955859918876213260) (lf 3522845) (lf 3522845))) (node (node (lf 1335331) (lf 8486529180390187106332) (lf 1335331) (lf 1335331)) (node (lf 15638012041) (lf 15301640246) (lf 15638012041) (lf 15638012041)) (node (lf 9076870067985174806694) (lf 1130517866417356832) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211601) (lf 828753600833699860) (lf 3211601) (lf 3211601)))) (node (node (node (lf 872488965) (lf 85769020735499) (lf 1044931881579905060) (lf 872488965)) (node (lf 130304007577741) (lf 119853881704488) (lf 130304007577741) (lf 130304007577741)) (node (lf 941365585509941392) (lf 1116998268758081600) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 679987) (lf 134704134553680) (lf 679987) (lf 679987))) (node (node (lf 113261375783050) (lf 1117009265149542484) (lf 936859785516154954) (lf 113261375783050)) (node (lf 9224227824150620029082) (lf 9150593961442522431532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909905947) (lf 1008926170412744794) (lf 52232909905947) (lf 52232909905947)) (node (lf 2007229) (lf 6272640657369000624136) (lf 2007229) (lf 2007229))) (node (node (lf 18143888236557) (lf 1008892084880850972) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369576581) (lf 15435874356) (lf 15369576581) (lf 15369576581)) (node (lf 9445746397715736690848) (lf 134701986709516) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3195179) (lf 7010483400919983849484) (lf 3195179) (lf 3195179))) (node (node (lf 1351717) (lf 1116987273641295912) (lf 1351717) (lf 1351717)) (node (lf 120410416439491) (lf 8265042167208377647162) (lf 120410416439491) (lf 120410416439491)) (node (lf 8121032745) (lf 1130514568150859812) (lf 8121032745) (lf 8121032745)) (node (lf 3490139) (lf 7305631313796454940698) (lf 3490139) (lf 3490139)))) (node (node (node (lf 73735) (lf 1116987274916986924) (lf 909828290939273254) (lf 73735)) (node (lf 11879702695) (lf 868392) (lf 11879702695) (lf 11879702695)) (node (lf 1531287650685304852) (lf 9150593976835685220424) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1728691) (lf 1130534361105285182) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 15301640199) (lf 8781560015069509140550) (lf 14027071633)) (node (lf 11732417495893667069982) (lf 126450682740788) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305051) (lf 9150621011627589025888) (lf 15101305051) (lf 15101305051)) (node (lf 3449251) (lf 891813890416492552) (lf 3449251) (lf 3449251))) (node (node (lf 6936696433977169445004) (lf 8043645193033766928412) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13490512067) (lf 918844280247222326) (lf 13490512067) (lf 13490512067)) (node (lf 13134604255219359170596) (lf 134701986775060) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3522871) (lf 972874285931233292) (lf 3522871) (lf 3522871))) (node (node (lf 30239724216359) (lf 112155286749224) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724082829) (lf 9150539925943575281722) (lf 114912724082829) (lf 114912724082829)) (node (lf 59930565173291) (lf 1130514568285077542) (lf 59930565173291) (lf 59930565173291)) (node (lf 3539301) (lf 855785094605422618) (lf 3539301) (lf 3539301)))) (node (node (node (lf 352267) (lf 112159514787894) (lf 891809494651682858) (lf 352267)) (node (lf 105564995960976) (lf 11543167020) (lf 105564995960976) (lf 105564995960976)) (node (lf 16577716423) (lf 119860458373196) (lf 16577716423) (lf 16577716423)) (node (lf 2023655) (lf 1130534362313244752) (lf 2023655) (lf 2023655))) (node (node (lf 1319049) (lf 864776894657396764) (lf 1319049) (lf 1319049)) (node (lf 141300197744817) (lf 1035933474257109044) (lf 141300197744817) (lf 141300197744817)) (node (lf 1576312652513787934) (lf 138002266234954) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3211535) (lf 8781587002582412951560) (lf 3211535) (lf 3211535))) (node (node (lf 10625612834976808796176) (lf 112160655638556) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57730333745161) (lf 1026937269984591926) (lf 57730333745161) (lf 57730333745161)) (node (lf 65428391780423) (lf 1130534358689366042) (lf 65428391780423) (lf 65428391780423)) (node (lf 3522881) (lf 828747003763834900) (lf 3522881) (lf 3522881))) (node (node (lf 1333122667058085924) (lf 900825483422728232) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 6375989323) (lf 12483117114) (lf 6375989323) (lf 6375989323)) (node (lf 7315693645) (lf 1130522265135022122) (lf 7315693645) (lf 7315693645)) (node (lf 3482023) (lf 792723705108398112) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 3473789) (lf 8560226086891635212320) (lf 548875)) (node (lf 1351104630041640972) (lf 1117004865827602472) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6510223437) (lf 8412697187890150195264) (lf 6510223437) (lf 6510223437)) (node (lf 202317522370664) (lf 134705745100904) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 7527046280383705464964) (lf 1008916274136809483) (lf 1044953872617767000) (lf 7527046280383705464964)) (node (lf 16711688377) (lf 112161729380396) (lf 16711688377) (lf 16711688377)) (node (lf 1777865) (lf 9150593983432754987092) (lf 1777865) (lf 1777865)) (node (lf 1007725) (lf 5903651732698609958920) (lf 1007725) (lf 1007725))) (node (node (lf 50031738740763) (lf 900805692213329948) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 1008926169741606964) (lf 14161633475) (lf 14161633475)) (node (lf 123710025113761) (lf 1130517864806744072) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277089) (lf 6272586616372495335436) (lf 3277089) (lf 3277089))) (node (node (lf 3422871587) (lf 1035913683316555804) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 7379562422871689527354) (lf 1663051) (lf 1663051)) (node (lf 57731273498697) (lf 1103509462792863776) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391829) (lf 972874286468104212) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 10470121500) (lf 936849888569327652) (lf 2483134469)) (node (lf 8707655931444491223180) (lf 1035951066443415592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 8265060189303468556360) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 138003608961118) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 119856096428122) (lf 1071971072872398928) (lf 5435957261)) (node (lf 12953559227) (lf 125355869110316) (lf 12953559227) (lf 12953559227)) (node (lf 12765696389844702937114) (lf 9150612001129799385178) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9445858999802391134396) (lf 7453232278088559411208) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1279039888305635340) (lf 1116978477548355612) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15369674885) (lf 864793387331960886) (lf 15369674885) (lf 15369674885)) (node (lf 7181475939) (lf 1130512367516958732) (lf 7181475939) (lf 7181475939)) (node (lf 3440941) (lf 8560009903114404757516) (lf 3440941) (lf 3440941))) (node (node (lf 55528894308389) (lf 105557411659816) (lf 55528894308389) (lf 55528894308389)) (node (lf 981897982156300426) (lf 9150485882748046737466) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136904835916005) (lf 1130525563267301412) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244383) (lf 8781370839695903424538) (lf 3244383) (lf 3244383)))) (node (node (node (lf 40134926016521) (lf 105562444922932) (lf 1044936279760633894) (lf 40134926016521)) (node (lf 12819226795) (lf 918828887084269612) (lf 12819226795) (lf 12819226795)) (node (lf 14564368533) (lf 125357748158536) (lf 14564368533) (lf 14564368533)) (node (lf 958565) (lf 1130525565549002822) (lf 958565) (lf 958565))) (node (node (lf 46732801187861) (lf 15435874315) (lf 8560262136579375169606) (lf 46732801187861)) (node (lf 12886466746) (lf 900822184887795764) (lf 12886466746) (lf 12886466746)) (node (lf 15101305045) (lf 136354475212896) (lf 15101305045) (lf 15101305045)) (node (lf 3383707) (lf 1044936277747367944) (lf 3383707) (lf 3383707))) (node (node (lf 8117414155484147122316) (lf 9150449837458353291292) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15503843527) (lf 1035937872303685686) (lf 15503843527) (lf 15503843527)) (node (lf 15906676963) (lf 1130494776270176282) (lf 15906676963) (lf 15906676963)) (node (lf 3473723) (lf 972878683977744396) (lf 3473723) (lf 3473723))) (node (node (lf 88859811084653856798556166) (lf 126450682740776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906513101) (lf 8486484160886587736122) (lf 15906513101) (lf 15906513101)) (node (lf 109412288176133265261609034) (lf 1130525563401519142) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539303) (lf 972878684917268506) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1400971) (lf 125353654517814) (lf 936849888971980842) (lf 1400971)) (node (lf 3959857203) (lf 864785693569187884) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568621060294) (lf 1026932872340865100) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1693419988264583256) (lf 1103509466953613406) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1777801) (lf 1008892084880736284) (lf 1777801) (lf 1777801)) (node (lf 106115288670369) (lf 954873077803057204) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321423) (lf 1103469878763061256) (lf 15101321423) (lf 15101321423)) (node (lf 3326223) (lf 5903624713299868942348) (lf 3326223) (lf 3326223))) (node (node (lf 10625756967207516225552) (lf 116558702215196) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14564270279) (lf 14227767350) (lf 14564270279) (lf 14564270279)) (node (lf 128108608643271) (lf 1130494776672829472) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227975) (lf 7674539170375017906196) (lf 3227975) (lf 3227975))) (node (node (lf 58827831877675) (lf 1008911876090232872) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 8265042170506912530496) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 12349472885) (lf 15906676909) (lf 15906676909)) (node (lf 3391859) (lf 828755800662294560) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138821) (lf 85771235426332) (lf 792724804888477732) (lf 1138821)) (node (lf 97318390292645) (lf 1026937269984591912) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573325) (lf 1008911876761583680) (lf 123709085573325) (lf 123709085573325)) (node (lf 974947) (lf 138004682637422) (lf 974947) (lf 974947))) (node (node (lf 647185) (lf 112157300195339) (lf 909831590682116158) (lf 647185)) (node (lf 32439015923739) (lf 9150539918246993887276) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762026697) (lf 125358553464916) (lf 136903762026697) (lf 136903762026697)) (node (lf 2056413) (lf 828750301493461000) (lf 2056413) (lf 2056413))) (node (node (lf 85232590957989897410068490) (lf 1035913683047710748) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15369576643) (lf 14630469684) (lf 15369576643) (lf 15369576643)) (node (lf 141302345441489) (lf 1130534357481406472) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211559) (lf 7453178237092054122508) (lf 3211559) (lf 3211559))) (node (node (lf 12013838499) (lf 10469851164) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 8265006138411358617658) (lf 58829979607107) (lf 58829979607107)) (node (lf 7047274537) (lf 96768030105636) (lf 7047274537) (lf 7047274537)) (node (lf 3539285) (lf 7969930269934786052116) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074084997) (lf 136348770959400) (lf 828755801064947750) (lf 11074084997)) (node (lf 1433647) (lf 1035953265466703912) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 112163608428616) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 1130512370872401982) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 123152416636939) (lf 7969885257028256448574) (lf 9731940489)) (node (lf 12953559197) (lf 11543593004) (lf 12953559197) (lf 12953559197)) (node (lf 122610245066907) (lf 126458467762266) (lf 122610245066907) (lf 122610245066907)) (node (lf 141303889002688) (lf 792727002032717832) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 88521223397517) (lf 7822257242551085383708) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026937276696379524) (lf 1008908577555300406) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 15369789635) (lf 1130525561656688652) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 828753600296828940) (lf 3391797) (lf 3391797))) (node (node (lf 125905692565637) (lf 119852807651368) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921869) (lf 8412634134196832010298) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117020816129425608) (lf 1130496976098770982) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408225) (lf 828755800259641370) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740205152082650513412) (lf 123154631229492) (lf 8560199068592405823526) (lf 9740205152082650513412)) (node (lf 16040583343) (lf 94565113954348) (lf 16040583343) (lf 16040583343)) (node (lf 1777875) (lf 13422641224) (lf 1777875) (lf 1777875)) (node (lf 2007269) (lf 1130517869235929162) (lf 2007269) (lf 2007269))) (node (node (lf 10537312389) (lf 868363) (lf 8781695125257353756746) (lf 10537312389)) (node (lf 1581121) (lf 1026922976333217844) (lf 1581121) (lf 1581121)) (node (lf 14832803997) (lf 1117018059967381604) (lf 14832803997) (lf 14832803997)) (node (lf 3260681) (lf 8560145008904202862600) (lf 3260681) (lf 3260681))) (node (node (lf 6375612447) (lf 8412616103305648078876) (lf 6375612447) (lf 6375612447)) (node (lf 57729796874311) (lf 954875276826345526) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 138001058578458) (lf 15906676901) (lf 15906676901)) (node (lf 3244351) (lf 8781541968785162420236) (lf 3244351) (lf 3244351))) (node (node (lf 126455515504802) (lf 864793387331960872) (lf 126455515504802) (lf 126455515504802)) (node (lf 15906480269) (lf 8412724206189379584058) (lf 15906480269) (lf 15906480269)) (node (lf 1941613) (lf 1130534359494672422) (lf 1941613) (lf 1941613)) (node (lf 3391851) (lf 7969849208440028119066) (lf 3391851) (lf 3391851)))) (node (node (node (lf 80999653353768227677749252) (lf 442379) (lf 111063023878218) (lf 80999653353768227677749252)) (node (lf 29140480991253) (lf 7822320301741961707564) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426865737) (lf 126457528238156) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956185273) (lf 5460866824533992112136) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416360585) (lf 1116978477548240924) (lf 12416360585) (lf 12416360585)) (node (lf 9445602264933595545760) (lf 1035937872303685684) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 53332690018385) (lf 747672312786239496) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326229) (lf 792714907673067532) (lf 3326229) (lf 3326229))) (node (node (lf 15100813469) (lf 981870487788011548) (lf 15100813469) (lf 15100813469)) (node (lf 128107132035271) (lf 14630469686) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608413863) (lf 101165808181280) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457353) (lf 6125039689778361270292) (lf 3457353) (lf 3457353))) (node (node (lf 90068884532267569981440010) (lf 918844280247222312) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 109964048269376) (lf 16040730831) (lf 16040730831)) (node (lf 7449960551) (lf 138001461411902) (lf 7449960551) (lf 7449960551)) (node (lf 3408249) (lf 855785095008075808) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597579) (lf 954848892238331932) (lf 855780697230000164) (lf 1597579)) (node (lf 103915728511141) (lf 14227767336) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085556881) (lf 9150611986836148224064) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007699) (lf 134703463465030) (lf 1007699) (lf 1007699))) (node (node (lf 1695889) (lf 13691347020) (lf 936857586492899398) (lf 1695889)) (node (lf 105015911276699) (lf 981879283881033772) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272265) (lf 14227947604) (lf 15101272265) (lf 15101272265)) (node (lf 2105565) (lf 8560009900915381501960) (lf 2105565) (lf 2105565))) (node (node (lf 981886983818403978) (lf 900805692213346332) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 14295867593) (lf 15033172020) (lf 14295867593) (lf 14295867593)) (node (lf 9445746397716005191888) (lf 1130491476795719692) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3408169) (lf 6051252709085342334988) (lf 3408169) (lf 3408169))) (node (node (lf 15235080355) (lf 954857684640038952) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 9150449853951027707962) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047258153) (lf 1103486373316771876) (lf 7047258153) (lf 7047258153)) (node (lf 3342681) (lf 6125039693076896153626) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1155205) (lf 94567328563244) (lf 972874287676063782) (lf 1155205)) (node (lf 4228243495) (lf 126450951569448) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 116561655005256) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 972881980969123902) (lf 2056403) (lf 2056403))) (node (node (lf 10805715081) (lf 15033524320) (lf 8191291221909447508030) (lf 10805715081)) (node (lf 35738356244535) (lf 116553870131252) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956933029675162) (lf 1026943867457142880) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260675) (lf 855780695350951944) (lf 3260675) (lf 3260675))) (node (node (lf 88521223348365) (lf 837755299711893532) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027628456416746422278) (lf 918839882200645686) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1876069) (lf 1130488178797658132) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 7969759128750899150860) (lf 3522869) (lf 3522869))) (node (node (lf 125355399856260) (lf 136347495333928) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495254455082893324) (lf 112162668904506) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 136355080093896) (lf 134702523793446) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391845) (lf 7969759136447480545306) (lf 3391845) (lf 3391845)))) (node (node (node (lf 109960827576452) (lf 425995) (lf 8781587019075087368230) (lf 109960827576452)) (node (lf 864788446912544912) (lf 918828887084285996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1777863) (lf 954875278302806092) (lf 1777863) (lf 1777863)) (node (lf 8121147447) (lf 1130534361910591562) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319061) (lf 774704900767809564) (lf 8781695128555888640080) (lf 1319061)) (node (lf 106115691421873) (lf 954868679756480564) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690034719) (lf 136354877866086) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244301) (lf 8781541966586139164680) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 8265060165114212745244) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 1117004865827602486) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029942616135) (lf 1103496268250480666) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375425) (lf 8781695091172493295628) (lf 3375425) (lf 3375425))) (node (node (lf 22542605918217) (lf 1008908577555300392) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465223) (lf 125356808634426) (lf 5436465223) (lf 5436465223)) (node (lf 7315742765) (lf 1130507971483648042) (lf 7315742765) (lf 7315742765)) (node (lf 3309935) (lf 7969903251635556663322) (lf 3309935) (lf 3309935)))) (node (node (node (lf 95118293082253) (lf 102263910383674) (lf 127555698294888) (lf 95118293082253)) (node (lf 1387172460461588500) (lf 9150485875051465343020) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101272277) (lf 8265123246295321624660) (lf 15101272277) (lf 15101272277)) (node (lf 9445854497302812229816) (lf 7453115184498247565320) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14564139169) (lf 7822194192156302082076) (lf 14564139169) (lf 14564139169)) (node (lf 1597507) (lf 1008918473160097844) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 138000521560072) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375389) (lf 7453151215494289850380) (lf 3375389) (lf 3375389))) (node (node (lf 12953329809) (lf 8486511165991677591580) (lf 12953329809) (lf 12953329809)) (node (lf 15638077641) (lf 1117015860944044086) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394278) (lf 1103490771094913056) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391821) (lf 7305631310497920057364) (lf 3391821) (lf 3391821))) (node (node (lf 102816082649251) (lf 1035937872303685672) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972615) (lf 918839884214009920) (lf 14966972615) (lf 14966972615)) (node (lf 16040902862) (lf 138002266718282) (lf 16040902862) (lf 16040902862)) (node (lf 3506553) (lf 972878685319921696) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 7969885240535582031904) (lf 286725)) (node (lf 1417261) (lf 1008918473160097832) (lf 1417261) (lf 1417261)) (node (lf 6510223439) (lf 9150539929242110165056) (lf 6510223439) (lf 6510223439)) (node (lf 7449976913) (lf 134704671359064) (lf 7449976913) (lf 7449976913))) (node (node (lf 112711552966797) (lf 1116998270033264704) (lf 999903582692819006) (lf 112711552966797)) (node (lf 1396180759832092722) (lf 8486421102795223040044) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 16711950553) (lf 8412724220483030745172) (lf 16711950553) (lf 16711950553)) (node (lf 1007675) (lf 792714907404632072) (lf 1007675) (lf 1007675))) (node (node (lf 50029859676187) (lf 85765531271196) (lf 50029859676187) (lf 50029859676187)) (node (lf 1728707) (lf 1026937269984591924) (lf 1728707) (lf 1728707)) (node (lf 123710025179345) (lf 1130512367248523272) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178785) (lf 8781316788803793485836) (lf 3178785) (lf 3178785))) (node (node (lf 2617548835) (lf 1026906484061798428) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013001) (lf 15435874358) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 1103500666699710496) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 7969759133148945661972) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409359877) (lf 85771235967004) (lf 1071953479344177188) (lf 1409359877)) (node (lf 130303739076749) (lf 1117012562409111592) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322190992) (lf 12885770304) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 111830139851395718072385586) (lf 138002669437008) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 14227767307) (lf 972891881070067792) (lf 1187857)) (node (lf 9224227824150619963546) (lf 123156845821996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909840411) (lf 9150593986731289870426) (lf 52232909840411) (lf 52232909840411)) (node (lf 1941725) (lf 828753600028393480) (lf 1941725) (lf 1941725))) (node (node (lf 15944730714125) (lf 1026906483658768412) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369674957) (lf 136347495776308) (lf 15369674957) (lf 15369674957)) (node (lf 9445746396616225063072) (lf 138000521592844) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3244331) (lf 7305631306099873546252) (lf 3244331) (lf 3244331))) (node (node (lf 29139809902627) (lf 11543085096) (lf 29139809902627) (lf 29139809902627)) (node (lf 981897982156300482) (lf 8412616119798322495546) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7047028777) (lf 1103496268921569316) (lf 7047028777) (lf 7047028777)) (node (lf 3539291) (lf 7453205266386399789082) (lf 3539291) (lf 3539291)))) (node (node (node (lf 319495) (lf 11543085067) (lf 936849888703545382) (lf 319495)) (node (lf 12819243183) (lf 16643981352) (lf 12819243183) (lf 12819243183)) (node (lf 1531287650886656020) (lf 123158724870216) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 9224480056518695862450) (lf 1130514570432561222) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14027202705) (lf 15301640203) (lf 7969930297422576746566) (lf 14027202705)) (node (lf 11732412989545260630046) (lf 7113982004) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832853205) (lf 126458870415456) (lf 14832853205) (lf 14832853205)) (node (lf 3482023) (lf 936849886690279432) (lf 3482023) (lf 3482023))) (node (node (lf 8117288054694580748428) (lf 8265006121918684200988) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13893181639) (lf 954873077803057206) (lf 13893181639) (lf 13893181639)) (node (lf 13134604257418382426148) (lf 1130534358286712852) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3359035) (lf 1044931879969292300) (lf 3359035) (lf 3359035))) (node (node (lf 56628003282983) (lf 116553870131240) (lf 56628003282983) (lf 56628003282983)) (node (lf 14832738507) (lf 116560715481146) (lf 14832738507) (lf 14832738507)) (node (lf 59930564976683) (lf 1103496269055787046) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359079) (lf 891813891624452122) (lf 3359079) (lf 3359079)))) (node (node (node (lf 614411) (lf 116557561364534) (lf 972874287944499242) (lf 614411)) (node (lf 105564995944592) (lf 837764095804915756) (lf 105564995944592) (lf 105564995944592)) (node (lf 1827015) (lf 1008918473831350348) (lf 1827015) (lf 1827015)) (node (lf 2039929) (lf 1103503968992739416) (lf 2039929) (lf 2039929))) (node (node (lf 1515681) (lf 900805692213231644) (lf 1515681) (lf 1515681)) (node (lf 141300197744801) (lf 1116998268757737524) (lf 141300197744801) (lf 141300197744801)) (node (lf 1576312102422429726) (lf 134705744666728) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3244303) (lf 8560262102494514708488) (lf 3244303) (lf 3244303))) (node (node (lf 10625756950164884652048) (lf 8412670146501176623132) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12101532535098593321030) (lf 1035944469373550646) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 61029808136231) (lf 1103472079396962336) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 7010456383720266088468) (lf 3547567) (lf 3547567))) (node (node (lf 1333122667058085896) (lf 918839882200645672) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 7449731147) (lf 136351925076026) (lf 7449731147) (lf 7449731147)) (node (lf 7315693613) (lf 1130525563669954602) (lf 7315693613) (lf 7315693613)) (node (lf 3506545) (lf 792724804620042272) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 548883) (lf 3506557) (lf 8560262115688654241824) (lf 548883)) (node (lf 1351139264859291684) (lf 13690830888) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 6510223433) (lf 981890278997311552) (lf 6510223433) (lf 6510223433)) (node (lf 202317522370640) (lf 127555160989800) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 7527046286980976582794) (lf 1117002668079775816) (lf 1071975470382039128) (lf 7527046286980976582794)) (node (lf 16644571321) (lf 8265096202707324796972) (lf 16644571321) (lf 16644571321)) (node (lf 2040025) (lf 123159530176596) (lf 2040025) (lf 2040025)) (node (lf 208915397509228) (lf 828747002958528520) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 50031738707987) (lf 981870486713958428) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235375299) (lf 1026940568519524404) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490593) (lf 1130525561388253192) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326241) (lf 828747003226963980) (lf 3326241) (lf 3326241))) (node (node (lf 6644097059) (lf 9150620974244193681436) (lf 6644097059) (lf 6644097059)) (node (lf 58829174317131) (lf 7527136375461634375738) (lf 58829174317131) (lf 58829174317131)) (node (lf 57731273498665) (lf 1130534359092019232) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424597) (lf 1044931880506163220) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483200005) (lf 125353654517800) (lf 972878685588357156) (lf 2483200005)) (node (lf 8707709976289488486540) (lf 123152416636968) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107603027) (lf 8486421118188385828936) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 134705745166440) (lf 2007251) (lf 2007251))) (node (node (lf 2214731785) (lf 1117012563684425818) (lf 1044953873154637912) (lf 2214731785)) (node (lf 12685107373) (lf 1035922479409578028) (lf 12685107373) (lf 12685107373)) (node (lf 12765696388194831515674) (lf 125358956118106) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249018081) (lf 7969741112153366380552) (lf 17249018081) (lf 17249018081))) (node (node (lf 1279038238836817932) (lf 10469425180) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026937276964864194) (lf 900822184887795766) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 7181492323) (lf 1130514566540247052) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 7674584201973245181964) (lf 3457325) (lf 3457325))) (node (node (lf 55528894341157) (lf 109955995041832) (lf 55528894341157) (lf 55528894341157)) (node (lf 981896882577490058) (lf 109963645616186) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 128108608659657) (lf 1103509463061299236) (lf 128108608659657) (lf 128108608659657)) (node (lf 3277151) (lf 828752501724708890) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9740061023700435124228) (lf 112159514787892) (lf 1071957877524906022) (lf 9740061023700435124228)) (node (lf 16040452267) (lf 954857684640104492) (lf 16040452267) (lf 16040452267)) (node (lf 14832803989) (lf 9150620998433449492552) (lf 14832803989) (lf 14832803989)) (node (lf 958549) (lf 1103509465343000646) (lf 958549) (lf 958549))) (node (node (lf 46732801122309) (lf 15436177510) (lf 8781695123058330501190) (lf 46732801122309)) (node (lf 105565935583406) (lf 954865381221548084) (lf 105565935583406) (lf 105565935583406)) (node (lf 15101305037) (lf 1035953265735155812) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 7305766411889671651336) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615890572) (lf 105563585773596) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1035941177416278210) (lf 109958276907062) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 15369789605) (lf 1130496975293464602) (lf 15369789605) (lf 15369789605)) (node (lf 3506491) (lf 7969849200743446724620) (lf 3506491) (lf 3506491))) (node (node (lf 88859811120682653817520134) (lf 7113981992) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027432077) (lf 981886980462428218) (lf 14027432077) (lf 14027432077)) (node (lf 109412288176133265261609002) (lf 1103509463195516966) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3178857) (lf 1044936278955327514) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1663115) (lf 7113981963) (lf 972878685991010346) (lf 1663115)) (node (lf 3959873587) (lf 9150449846254446313516) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 9150611993433217990732) (lf 1777753) (lf 1777753)) (node (lf 1693419988130267224) (lf 1130534363252768862) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1777849) (lf 1026906483658653724) (lf 1777849) (lf 1777849)) (node (lf 141300197695665) (lf 981894675969933364) (lf 141300197695665) (lf 141300197695665)) (node (lf 14967070927) (lf 1130491476527284232) (lf 14967070927) (lf 14967070927)) (node (lf 3178773) (lf 6051198665889813790732) (lf 3178773) (lf 3178773))) (node (node (lf 10625756967207516209168) (lf 8265123215508996046876) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15638012103) (lf 1008926169741606966) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777095) (lf 1130496975696117792) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260743) (lf 7969687075554907602964) (lf 3260743) (lf 3260743))) (node (node (lf 90067113590792198824411146) (lf 1026926274868150312) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 8412616123096857378880) (lf 14027448523) (lf 14027448523)) (node (lf 15906480301) (lf 16443179184) (lf 15906480301) (lf 15906480301)) (node (lf 3424627) (lf 7010528447911373914144) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335429) (lf 85771235524636) (lf 828753601907441700) (lf 1335429)) (node (lf 97318390292621) (lf 1035944469373550632) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573321) (lf 9150593972437638709312) (lf 123709085573321) (lf 123709085573321)) (node (lf 974931) (lf 134702926594110) (lf 974931) (lf 974931))) (node (node (lf 81605370723245044590002182) (lf 112159515033676) (lf 936853188446388286) (lf 81605370723245044590002182)) (node (lf 11585104751532957909034) (lf 116559775957036) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14564368585) (lf 1035944469642133588) (lf 14564368585) (lf 14564368585)) (node (lf 2056381) (lf 7305631303900850290696) (lf 2056381) (lf 2056381))) (node (node (lf 120409073885339) (lf 1116978477548339228) (lf 120409073885339) (lf 120409073885339)) (node (lf 14295867587) (lf 1026943867054456884) (lf 14295867587) (lf 14295867587)) (node (lf 123709622460577) (lf 1103463281961631756) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227943) (lf 7674539165976971395084) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 136349911810076) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 8412580091001303466042) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500754985) (lf 138000521789476) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178841) (lf 8560226080294565445652) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1122437) (lf 327691) (lf 101166882275366) (lf 1122437)) (node (lf 3154468903) (lf 125351439925288) (lf 3154468903) (lf 3154468903)) (node (lf 1794259) (lf 8265096218100487585864) (lf 1794259) (lf 1794259)) (node (lf 2023635) (lf 1130514569895690302) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 123154631311456) (lf 8560181067388035842110) (lf 10805715085)) (node (lf 12684992669) (lf 136350985551916) (lf 12684992669) (lf 12684992669)) (node (lf 122610245001371) (lf 1117012562409242714) (lf 122610245001371) (lf 122610245001371)) (node (lf 3187075) (lf 828755799051681800) (lf 3187075) (lf 3187075))) (node (node (lf 103914654638235) (lf 8043618171436002656284) (lf 103914654638235) (lf 103914654638235)) (node (lf 1026937276964814980) (lf 1026922976333217846) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 15369789603) (lf 1103509461450686476) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 8781397853597086302220) (lf 3424565) (lf 3424565))) (node (node (lf 94569074278532) (lf 123151745187880) (lf 94569074278532) (lf 94569074278532)) (node (lf 59928551710733) (lf 8486421110491804434490) (lf 59928551710733) (lf 59928551710733)) (node (lf 136355080093924) (lf 134701986922534) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490145) (lf 7010528444612839030810) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740205152083120300038) (lf 125351036878859) (lf 8781559997477323096102) (lf 9740205152083120300038)) (node (lf 8781505959783715651750) (lf 1116987273641361452) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14967054535) (lf 136352864600136) (lf 14967054535) (lf 14967054535)) (node (lf 2007253) (lf 1130522267282505802) (lf 2007253) (lf 2007253))) (node (node (lf 14295474325) (lf 1138794) (lf 8560262142076933308496) (lf 14295474325)) (node (lf 21475369022) (lf 12482723892) (lf 21475369022) (lf 21475369022)) (node (lf 14832738461) (lf 15301689444) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 7674737322161552801800) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 8486403079600620503068) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 1008918473160097846) (lf 44535120453641) (lf 44535120453641)) (node (lf 9003074085041039229092) (lf 1130507970409906202) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277119) (lf 7969903243938975268876) (lf 3277119) (lf 3277119))) (node (node (lf 15436406946) (lf 900822184887795752) (lf 15436406946) (lf 15436406946)) (node (lf 8707854109071898132620) (lf 9150593969139103825978) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893035) (lf 134701986955306) (lf 893035) (lf 893035)) (node (lf 3441003) (lf 8191210137324945391642) (lf 3441003) (lf 3441003)))) (node (node (node (lf 81000833945388945089052676) (lf 1138742) (lf 114361558761552) (lf 81000833945388945089052676)) (node (lf 1387172460461703204) (lf 8265042159511796252716) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769417) (lf 1117004865827848268) (lf 66526963769417) (lf 66526963769417)) (node (lf 136904835801273) (lf 5682227753418909384712) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563844233) (lf 10469310492) (lf 14563844233) (lf 14563844233)) (node (lf 9445602264933595480224) (lf 109958276907060) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332690018337) (lf 1130494775062216712) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162395) (lf 828743704692031500) (lf 3162395) (lf 3162395))) (node (node (lf 106113677893777) (lf 9150566931048665137180) (lf 106113677893777) (lf 106113677893777)) (node (lf 114912455614601) (lf 1026943867054456886) (lf 114912455614601) (lf 114912455614601)) (node (lf 135805726941351) (lf 138001058627616) (lf 135805726941351) (lf 135805726941351)) (node (lf 3195211) (lf 792721505279803412) (lf 3195211) (lf 3195211))) (node (node (lf 96218878664867) (lf 954873077803057192) (lf 96218878664867) (lf 96218878664867)) (node (lf 13893198023) (lf 7822338327135587500096) (lf 13893198023) (lf 13893198023)) (node (lf 7449960495) (lf 134703463399494) (lf 7449960495) (lf 7449960495)) (node (lf 3424633) (lf 891813892027105312) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597603) (lf 981870490002604060) (lf 891809494249029668) (lf 1597603)) (node (lf 97318390243469) (lf 1008926169741606952) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085524113) (lf 125357211287616) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007667) (lf 138001998348358) (lf 1007667) (lf 1007667))) (node (node (lf 1433739) (lf 1008922874092453972) (lf 972886383511928902) (lf 1433739)) (node (lf 105015911211163) (lf 119858310889516) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711950553) (lf 136353669906516) (lf 16711950553) (lf 16711950553)) (node (lf 2105533) (lf 792723703497785352) (lf 2105533) (lf 2105533))) (node (node (lf 119859250946186) (lf 918820090991263772) (lf 119859250946186) (lf 119859250946186)) (node (lf 15369609417) (lf 1035953265466703924) (lf 15369609417) (lf 15369609417)) (node (lf 8302034753247350751392) (lf 1130493675819008012) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457321) (lf 6125039685380314759180) (lf 3457321) (lf 3457321))) (node (node (lf 12013887651) (lf 1008900880973791272) (lf 12013887651) (lf 12013887651)) (node (lf 113813212455107) (lf 105565599039546) (lf 113813212455107) (lf 113813212455107)) (node (lf 66527500738633) (lf 1130507971080994852) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359067) (lf 792721505682456602) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074183301) (lf 918828891312324652) (lf 1044931881714122790) (lf 11074183301)) (node (lf 7449468967) (lf 1117019159478976552) (lf 7449468967) (lf 7449468967)) (node (lf 48933972369429) (lf 981894677043822664) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056371) (lf 1130522266477199422) (lf 2056371) (lf 2056371))) (node (node (lf 11879456905) (lf 125351439925259) (lf 8191327250706466537534) (lf 11879456905)) (node (lf 35738356211759) (lf 119852807667764) (lf 35738356211759) (lf 35738356211759)) (node (lf 9224371956933029609626) (lf 9150612004428334268512) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3318163) (lf 972874285662797832) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638221) (lf 9150422815860589019164) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217785703672605851654) (lf 1008911876090232886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930430971941) (lf 1130491477332590612) (lf 59930430971941) (lf 59930430971941)) (node (lf 3359031) (lf 101166882062348) (lf 3359031) (lf 3359031))) (node (node (lf 1026915284114751620) (lf 426024) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495254455284244492) (lf 8043735281518988918842) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 136355080077512) (lf 138001058676774) (lf 136355080077512) (lf 136355080077512)) (node (lf 3424613) (lf 855780696558911514) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1138699) (lf 1138740) (lf 8781695105466144456742) (lf 1138699)) (node (lf 105564995961004) (lf 1008900880973873196) (lf 105564995961004) (lf 105564995961004)) (node (lf 14967005383) (lf 9150539935839179931724) (lf 14967005383) (lf 14967005383)) (node (lf 7986798647) (lf 972891876976427088) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220745) (lf 85765396955164) (lf 8560289168072744091736) (lf 1220745)) (node (lf 106115691389105) (lf 981890277923356724) (lf 106115691389105) (lf 106115691389105)) (node (lf 1576312652513886286) (lf 16643981418) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3260685) (lf 8560199052099731406856) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293663) (lf 8486421093999130017820) (lf 53330676293663) (lf 53330676293663)) (node (lf 57730333810761) (lf 13690830902) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616103) (lf 1130517866014703642) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408193) (lf 5903651739295679725588) (lf 3408193) (lf 3408193))) (node (node (lf 57727112241189) (lf 102261695397928) (lf 57727112241189) (lf 57727112241189)) (node (lf 6376005711) (lf 1035930175990972474) (lf 6376005711) (lf 6376005711)) (node (lf 893029) (lf 1130512369530224682) (lf 893029) (lf 893029)) (node (lf 3375473) (lf 7969930273233320935450) (lf 3375473) (lf 3375473)))) (node (node (node (lf 112710479126669) (lf 1116994971498381370) (lf 130854233178222) (lf 112710479126669)) (node (lf 34638307680295) (lf 109962706092076) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368585) (lf 8412697198885266473044) (lf 14564368585) (lf 14564368585)) (node (lf 9187586568371679461560) (lf 7969624018563054534664) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14564139145) (lf 8412490002516081475612) (lf 14564139145) (lf 14564139145)) (node (lf 5033746499) (lf 112157300195380) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315872) (lf 134702523547656) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391773) (lf 7674512144379207122956) (lf 3391773) (lf 3391773))) (node (node (lf 15100813457) (lf 1008892085552283676) (lf 15100813457) (lf 15100813457)) (node (lf 14027399305) (lf 15033172022) (lf 14027399305) (lf 14027399305)) (node (lf 8781695141208057757862) (lf 1130512368859136032) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457357) (lf 7674566191972782178324) (lf 3457357) (lf 3457357))) (node (node (lf 783720904639398026) (lf 109958276907048) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 9150503900445091135552) (lf 16040714439) (lf 16040714439)) (node (lf 16040902830) (lf 114361021407312) (lf 16040902830) (lf 16040902830)) (node (lf 3539321) (lf 7674701306558673305632) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 8560181050895361425440) (lf 548869)) (node (lf 24741897609229) (lf 1026932871938015272) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 116561118134336) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449944145) (lf 118759067967576) (lf 7449944145) (lf 7449944145))) (node (node (lf 6346382602072256233604) (lf 12885426187) (lf 1044939578966605886) (lf 6346382602072256233604)) (node (lf 1396180759362289702) (lf 918828889097732140) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1843417) (lf 8486511196778003169364) (lf 1843417) (lf 1843417)) (node (lf 2056411) (lf 7674512142180183867400) (lf 2056411) (lf 2056411))) (node (node (lf 50029725442067) (lf 837755296490618908) (lf 50029725442067) (lf 50029725442067)) (node (lf 1859779) (lf 1117009263874179124) (lf 1859779) (lf 1859779)) (node (lf 141302345490649) (lf 1130514566271811592) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211553) (lf 6051225687487578062860) (lf 3211553) (lf 3211553))) (node (node (lf 2885984291) (lf 9150611967044938924060) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035209) (lf 868406) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274597) (lf 1103503965234642976) (lf 7047274597) (lf 7047274597)) (node (lf 3342673) (lf 101166882127892) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483101701) (lf 1116978478823964700) (lf 855785095276511268) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 14630469672) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322158224) (lf 136352327729216) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023669) (lf 138003206307928) (lf 2023669) (lf 2023669))) (node (node (lf 1140957193) (lf 14228217940) (lf 999913478834339920) (lf 1140957193)) (node (lf 9224218816401005428890) (lf 1026915280154820652) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696389844703002698) (lf 123159932829786) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1941693) (lf 7010510420318724866056) (lf 1941693) (lf 1941693))) (node (node (lf 18143888187405) (lf 1035913683047727132) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295867525) (lf 868404) (lf 14295867525) (lf 14295867525)) (node (lf 1859683) (lf 134702523580428) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 7674566187574735667212) (lf 3309867) (lf 3309867))) (node (node (lf 29140078370853) (lf 3624304680) (lf 29140078370853) (lf 29140078370853)) (node (lf 8043708269824413548682) (lf 8486403096093294919738) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500509225) (lf 1130517866685792292) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162463) (lf 7674566195271317061658) (lf 3162463) (lf 3162463)))) (node (node (node (lf 581639) (lf 11543863340) (lf 972878685722574886) (lf 581639)) (node (lf 16040468655) (lf 94561624293420) (lf 16040468655) (lf 16040468655)) (node (lf 14295916693) (lf 8486529204579442917448) (lf 14295916693) (lf 14295916693)) (node (lf 2007157) (lf 1130517868967493702) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 126453166194790) (lf 8560226107782356140102) (lf 1812111379)) (node (lf 106115691405487) (lf 442420) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853197) (lf 1117015860944126048) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 972878683709308936) (lf 3514795) (lf 3514795))) (node (node (lf 8117414157133615939732) (lf 8412580074508629049372) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15503794375) (lf 981894675969933366) (lf 15503794375) (lf 15503794375)) (node (lf 13134604257418583777316) (lf 1130491477735243802) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3391803) (lf 855785093665898508) (lf 3391803) (lf 3391803))) (node (node (lf 56628540153895) (lf 123151745204264) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980237) (lf 8265123232001670463546) (lf 13758980237) (lf 13758980237)) (node (lf 61030076801067) (lf 1130517866820010022) (lf 61030076801067) (lf 61030076801067)) (node (lf 3408231) (lf 909828290133966874) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1155211) (lf 119856096297014) (lf 1044931881982558250) (lf 1155211)) (node (lf 1466419) (lf 102266124582956) (lf 1466419) (lf 1466419)) (node (lf 2023647) (lf 9150593979034708475980) (lf 2023647) (lf 2023647)) (node (lf 13872496543863466164312) (lf 1130525566756962392) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1777825) (lf 954848888546983964) (lf 1777825) (lf 1777825)) (node (lf 106115557171377) (lf 12885426228) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321435) (lf 1130480481410842632) (lf 15101321435) (lf 15101321435)) (node (lf 3260687) (lf 8781695088973470040072) (lf 3260687) (lf 3260687))) (node (node (lf 10625756967207516225564) (lf 8486457122796149047324) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12101532535098593320968) (lf 116555346772022) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 108203214782563847118798886) (lf 1130493677161185312) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162439) (lf 7305604288900155785236) (lf 3162439) (lf 3162439))) (node (node (lf 1333122667058069512) (lf 954868679756480552) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 6375989319) (lf 7527172407557188288576) (lf 6375989319) (lf 6375989319)) (node (lf 7315497005) (lf 1130531061228175402) (lf 7315497005) (lf 7315497005)) (node (lf 3539313) (lf 828753601639006240) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 548899) (lf 3539325) (lf 8560289137286418513952) (lf 548899)) (node (lf 1351139264859291660) (lf 981901273039798312) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 101553310987325458780586000) (lf 119859653066816) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 202317388120144) (lf 138004279984232) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 7527046286980775231620) (lf 13422362635) (lf 1071984266475061352) (lf 7527046286980775231620)) (node (lf 1531963) (lf 8412670155297269645356) (lf 1531963) (lf 1531963)) (node (lf 136904298930389) (lf 1026937270387376212) (lf 136904298930389) (lf 136904298930389)) (node (lf 2105595) (lf 7305604282303086018568) (lf 2105595) (lf 2105595))) (node (node (lf 85231410240267290920763402) (lf 1008892084880834588) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13758963907) (lf 119853881704500) (lf 13758963907) (lf 13758963907)) (node (lf 123709890961617) (lf 1103509461182251016) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195173) (lf 7010456379322219577356) (lf 3195173) (lf 3195173))) (node (node (lf 11208532131) (lf 126454307012636) (lf 11208532131) (lf 11208532131)) (node (lf 50032947060803) (lf 7822284280641524072506) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121032807) (lf 1130496975964553252) (lf 8121032807) (lf 8121032807)) (node (lf 3473749) (lf 855785094202769428) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9463472261) (lf 126453166161960) (lf 1044936279626416164) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 1117015860944044072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1745107) (lf 918844282260521032) (lf 1745107) (lf 1745107)) (node (lf 2007219) (lf 138004682702958) (lf 2007219) (lf 2007219))) (node (node (lf 5435957257) (lf 14630469643) (lf 1071984267011932264) (lf 5435957257)) (node (lf 12685107357) (lf 126455380754476) (lf 12685107357) (lf 12685107357)) (node (lf 122610379350219) (lf 1035947768177016922) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249018049) (lf 8560036922513145774088) (lf 17249018049) (lf 17249018049))) (node (node (lf 1279039888305586188) (lf 7084387479601361141788) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 954875284611940484) (lf 954865381221548086) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 7181459523) (lf 936825696159399948) (lf 7181459523) (lf 7181459523)) (node (lf 3522861) (lf 8560027917512914272268) (lf 3522861) (lf 3522861))) (node (node (lf 88255274378863047984037892) (lf 112155286732840) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981897982089117834) (lf 7822338323837052616762) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136904835915977) (lf 1044925281758674980) (lf 136904835915977) (lf 136904835915977)) (node (lf 3318163) (lf 7969732114849716273178) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 116557561364532) (lf 7453376409769309945894) (lf 9740205138888510980100)) (node (lf 12819226791) (lf 1008900880973856812) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406036) (lf 126457259802696) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 958517) (lf 1130531063107223622) (lf 958517) (lf 958517))) (node (node (lf 10182836931262867980292) (lf 136348770959466) (lf 8191291228506517274698) (lf 10182836931262867980292)) (node (lf 12886466734) (lf 981886979388424244) (lf 12886466734) (lf 12886466734)) (node (lf 15101304989) (lf 9150621013826612281444) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 7674701293364533772296) (lf 3211529) (lf 3211529))) (node (node (lf 2214846491) (lf 7822320292945868685340) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 1117002666804314166) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 138000521707546) (lf 15906709733) (lf 15906709733)) (node (lf 3522875) (lf 7453376395475658784780) (lf 3522875) (lf 3522875))) (node (node (lf 127005338427555) (lf 136347495350312) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306155323533) (lf 9150566947541339553850) (lf 130306155323533) (lf 130306155323533)) (node (lf 109412288176133265261412394) (lf 1044926381270302758) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3228009) (lf 1071957876719599642) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1155085) (lf 9329000502) (lf 104465954111550) (lf 1155085)) (node (lf 12550824099) (lf 105564659515436) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 125358016593996) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303956300009) (lf 1103512766159634536) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10805747849) (lf 1035913683047612444) (lf 10805747849) (lf 10805747849)) (node (lf 141300197630113) (lf 1008916274136809524) (lf 141300197630113) (lf 141300197630113)) (node (lf 123160269373646) (lf 1103472077786349576) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195157) (lf 6124985642184786214924) (lf 3195157) (lf 3195157))) (node (node (lf 10805813393) (lf 8412697168098940895260) (lf 10805813393) (lf 10805813393)) (node (lf 13490512009) (lf 1026940568519524406) (lf 13490512009) (lf 13490512009)) (node (lf 131407277777063) (lf 134701986873376) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293511) (lf 8781343814799604269076) (lf 3293511) (lf 3293511))) (node (node (lf 90068884478223274941366282) (lf 105560230330408) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448519) (lf 900825485704495168) (lf 14027448519) (lf 14027448519)) (node (lf 130307430383788) (lf 12349472891) (lf 130307430383788) (lf 130307430383788)) (node (lf 3252619) (lf 101166882226208) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 85771235541020) (lf 8781397866791225835556) (lf 1597573)) (node (lf 130304007577771) (lf 116555346772008) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085556937) (lf 123158187999296) (lf 123709085556937) (lf 123709085556937)) (node (lf 974899) (lf 104465953677374) (lf 974899) (lf 974899))) (node (node (lf 1187979) (lf 1117004867103031372) (lf 972881985465417790) (lf 1187979)) (node (lf 11585104751532957909018) (lf 8265123224305089069100) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711885013) (lf 126458065109076) (lf 16711885013) (lf 16711885013)) (node (lf 2105589) (lf 7674566185375712411656) (lf 2105589) (lf 2105589))) (node (node (lf 102265051635850) (lf 10469408796) (lf 102265051635850) (lf 102265051635850)) (node (lf 15369609411) (lf 1035951066443415604) (lf 15369609411) (lf 15369609411)) (node (lf 141302345441441) (lf 1130484879725854732) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260711) (lf 7969687071156861091852) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 94561490010152) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 8486367067296275890234) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032805) (lf 134702523777060) (lf 8121032805) (lf 8121032805)) (node (lf 3227993) (lf 8781695095570539806740) (lf 3227993) (lf 3227993)))) (node (node (node (lf 10000375941) (lf 1138728) (lf 855780697364217894) (lf 10000375941)) (node (lf 4228243499) (lf 1117018059967332392) (lf 4228243499) (lf 4228243499)) (node (lf 1728707) (lf 954873079279550536) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 936853183950094398) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 15033171975) (lf 7969903271426765963326) (lf 11879456909)) (node (lf 864795044787617948) (lf 109955995058228) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 120410684874907) (lf 14630600794) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 7305676339897124077576) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 8264979100320919928860) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276964864132) (lf 12482723894) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 15504007363) (lf 1044912087619141644) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 828755799320117260) (lf 3473717) (lf 3473717))) (node (node (lf 125355869642914) (lf 125351036878888) (lf 125355869642914) (lf 125355869642914)) (node (lf 1495254455284244554) (lf 918836585679126586) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 128108541542600) (lf 96768164323366) (lf 128108541542600) (lf 128108541542600)) (node (lf 3514795) (lf 7453250302382673575962) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13490004101) (lf 9329000500) (lf 7969930279830390702118) (lf 13490004101)) (node (lf 106114751783085) (lf 11543150636) (lf 106114751783085) (lf 106114751783085)) (node (lf 1827033) (lf 8265096220299510841420) (lf 1827033) (lf 1827033)) (node (lf 2023543) (lf 1130525565817438282) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 16643981323) (lf 8781623070961850581072) (lf 14295408773)) (node (lf 175926223028256) (lf 900825483422728244) (lf 175926223028256) (lf 175926223028256)) (node (lf 1826911) (lf 136354743648356) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 7969885227341442498568) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 9150485866255372320796) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745223) (lf 1026932871938015286) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 1130512368456482842) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 8560226075896518934540) (lf 3309887) (lf 3309887))) (node (node (lf 15436464295) (lf 954865381221548072) (lf 15436464295) (lf 15436464295)) (node (lf 1695823) (lf 123157785346106) (lf 1695823) (lf 1695823)) (node (lf 7315742821) (lf 138000521838634) (lf 7315742821) (lf 7315742821)) (node (lf 3457387) (lf 8781505947684724785178) (lf 3457387) (lf 3457387)))) (node (node (node (lf 81000834017446539126980612) (lf 981886982677020730) (lf 118759605272664) (lf 81000834017446539126980612)) (node (lf 1387172460461703188) (lf 8486403088396713525292) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1549291054346960968) (lf 13691076684) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 9445854497302812360920) (lf 5903588682303826657288) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14564139157) (lf 774704901304713244) (lf 14564139157) (lf 14564139157)) (node (lf 9445602264933327044768) (lf 1117002666804314164) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 53332689952801) (lf 1130496974085505032) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195163) (lf 7010429357724455305228) (lf 3195163) (lf 3195163))) (node (node (lf 123705863938193) (lf 119857237147676) (lf 123705863938193) (lf 123705863938193)) (node (lf 128106595147913) (lf 1035951066443415606) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407143297191) (lf 855771898385514528) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244363) (lf 828750302298767380) (lf 3244363) (lf 3244363))) (node (node (lf 102816082665643) (lf 1008916274136809512) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 8265060184905422045248) (lf 14966972619) (lf 14966972619)) (node (lf 7449927727) (lf 138001998282822) (lf 7449927727) (lf 7449927727)) (node (lf 3449251) (lf 909828290536620064) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 106663500660868) (lf 1008892087766876188) (lf 936845490522816548) (lf 106663500660868)) (node (lf 130304007577765) (lf 1026940568519524392) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322191048) (lf 9150620994035402981440) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 811091) (lf 134703731900490) (lf 811091) (lf 811091))) (node (node (lf 1695883) (lf 116555346771979) (lf 1044943977549987910) (lf 1695883)) (node (lf 102816351084699) (lf 8412724198492798189612) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885001) (lf 8412724223781565628506) (lf 16711885001) (lf 16711885001)) (node (lf 2007277) (lf 828752500516749320) (lf 2007277) (lf 2007277))) (node (node (lf 1286173) (lf 954848888547098652) (lf 1286173) (lf 1286173)) (node (lf 15369674953) (lf 1117018059967332404) (lf 15369674953) (lf 15369674953)) (node (lf 9445746397716005191840) (lf 1130494775330652172) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522857) (lf 792721504742932492) (lf 3522857) (lf 3522857))) (node (node (lf 15235113123) (lf 1026915279751708712) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 7822320309438543102010) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500738601) (lf 1103490771363348516) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440987) (lf 828750302701420570) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1220741) (lf 94565113888779) (lf 855785095410728998) (lf 1220741)) (node (lf 7449600047) (lf 15435874344) (lf 7449600047) (lf 7449600047)) (node (lf 1531287650886656082) (lf 119860189937736) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 1859795) (lf 1130525565012131902) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 125353654567012) (lf 8781695118660283990078) (lf 14026940553)) (node (lf 34638576148511) (lf 123151745204276) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224362949183415074970) (lf 125359358771296) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3350935) (lf 1071953477465128968) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682637) (lf 102265050841116) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736546106405347334) (lf 1026926274868150326) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13134604257418583777378) (lf 1103472078591655956) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3408183) (lf 855780695619387404) (lf 3408183) (lf 3408183))) (node (node (lf 125355869642884) (lf 102258474139688) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027432139) (lf 8265096210403906191418) (lf 14027432139) (lf 14027432139)) (node (lf 61030211084363) (lf 1130507971215212582) (lf 61030211084363) (lf 61030211084363)) (node (lf 3457381) (lf 936845489851727898) (lf 3457381) (lf 3457381)))) (node (node (node (lf 106507) (lf 105562444922934) (lf 101166882308138) (lf 106507)) (node (lf 97318457409680) (lf 1026915279751790636) (lf 97318457409680) (lf 97318457409680)) (node (lf 1827027) (lf 116561923440716) (lf 1827027) (lf 1827027)) (node (lf 16712130791) (lf 1103503968455868496) (lf 16712130791) (lf 16712130791))) (node (node (lf 1515669) (lf 85765531172892) (lf 1515669) (lf 1515669)) (node (lf 141300197744825) (lf 1008911876090232884) (lf 141300197744825) (lf 141300197744825)) (node (lf 12913153249393756454942) (lf 134701181263908) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326221) (lf 7969930263337716285448) (lf 3326221) (lf 3326221))) (node (node (lf 53330676293661) (lf 918820093004709916) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852041) (lf 981901273039798326) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273252903) (lf 1130525562596212762) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440961) (lf 6051225691885624573972) (lf 3440961) (lf 3440961))) (node (node (lf 57727112241161) (lf 1116994970222805032) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449747535) (lf 126456320278586) (lf 7449747535) (lf 7449747535)) (node (lf 893005) (lf 1130514568553513002) (lf 893005) (lf 893005)) (node (lf 3408241) (lf 8560226083593100328986) (lf 3408241) (lf 3408241)))) (node (node (node (lf 112711552868493) (lf 12482723851) (lf 891817191635730494) (lf 112711552868493)) (node (lf 65425170161703) (lf 7822338316140471222316) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711885013) (lf 8486484175180238897236) (lf 16711885013) (lf 16711885013)) (node (lf 2056315) (lf 8559919828922833928200) (lf 2056315) (lf 2056315))) (node (node (lf 972878685320413320) (lf 774704904928591900) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 5570617411) (lf 1117004865827602484) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401457250336) (lf 138001058430984) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440925) (lf 7969660049559096819724) (lf 3440925) (lf 3440925))) (node (node (lf 15101075617) (lf 9150593952646429409308) (lf 15101075617) (lf 15101075617)) (node (lf 15638143177) (lf 125351439925302) (lf 15638143177) (lf 15638143177)) (node (lf 9076843046387410583718) (lf 1130514567882424352) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490125) (lf 7969714097152671875092) (lf 3490125) (lf 3490125))) (node (node (lf 837765199746654346) (lf 1117002666804314152) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040845519) (lf 8265096213702441074752) (lf 16040845519) (lf 16040845519)) (node (lf 16040706222) (lf 134704134488144) (lf 16040706222) (lf 16040706222)) (node (lf 3187075) (lf 7969849211738563002400) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p37911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46e36088d5244a489c343868902361b0491a9225244e354c34986290c7605c44c980fb164e113c91cc0cb193548de318863b01ce11aa91ac6c10572489491392338d2a1a3c918c0df245f036c17946c78d8e1e42916c24322f51b063609124a2d7120422746c1970e09b4521867f22d63374324865b0d822c9a8b5d16b184a1a241458e1905a209146f8516b8cfe48b4136916aa45b19fc562826b22d71d6c14b4745a2d61d1208dc17102351fd63fb87f48dd31ba404a522b8e8635523c5c8070f1548a6327826b04ed489616992252249489e3448b99244b2e1c15d8c248eb70b543ad8744a447155c2fd522184d609d290fce3507ca390a90ec3f30bfd1bbe37788010d9d486e6a685c91ab1486621690faa42f094c1685115a22a33a290ac3ff0bfd484e1f980a2a4230bf4008520f84a617fa906c2532305482e0c781b49a7b34f49058d1702423462905c127024634ea69ecd3d1a8e049468d51fd8c9e47f2904c68905160b2a8fec26b23f9481e6b6814f0e8635328d1c09523461c8a390c7ff0e4145de0179176a40b1a1c6ef8ed71bb9480e3f78714a4031c24368c7ef0da147fe3438d071dae34128fec27522be0a5a8fdc8110e89393e2ae85651c9d47e66e185651c891b6640086d8a1f7189434690fb0fd147de72384651cc147d62f98cb6a3e700e404351f180c601140c491d703de1c4c8f7c8010e4547b60bc82f8a3d701148eb51e9829e048c04a807523cf1b843ff86d6a3cb1a245ef51e38d2a1a4c07191e181ba051a8e4c6950d2600bc018814a8d6b008c35e805103961b3400786b50ece0cf28c8c3ed23211c461f283e91c891afe3b880950d7e1baa35ec7110e321ad435e86cd0ede47228efc6e501291ae604a86e10dca1ad435c86cd0ed647268e48050a3bb1fbc3b551db8e321ebc3b751d9808a011c6e051d78312072a8eac56523a9464603386872321475617e8340a3a71a1c1f283e923a337ec76b8df6a39f3b5c72551278066449a8e6c06d23970fb405151c9800e0cf28e3c06100c635328e2c24f2305470e0d58a56a31b02548c686cca383093c0e846f98fb21be28dfc369066146f68d38704a3771a2416e82caa373092c16851b7848a0b428dac24f05a146568ca8710a36704cc8ce51b18ffe1c428d7c8010ded46b634a86910d1208b4118806b049646a28d5c2312353064410151a78ffe1d9a8d2c6b90ed60cea8d1c8010dc54686344824505c20b328cfc70502c946763448687233701a408d518ba316048c0338d38a3331a54347868905960b4412282f8a32f1ad4366804ca32b1ffc366519390021bba8c8c3c3075544be036912ea31f1af438c47d3900e1f4a0dfc719012a1af437441b7836e00540df518d8ffe1b828c5c11f0242048c6a28d39006e021a8c4c68707ce0f8c8c3ce511dae396a8c2d183048a384a8c1c68905a14606344917f81320b428bec24f22f7063c0e85179831e074a3f0c60b0d8b1b143f0510f806a443a8bbc0b300b5200e401868c8e871a2434386cb80d20472364c6c90e851b0614b87450e8e1b2c36087310fe21cfc13a866903ba0a0a8afd15f0e8945d632a847f0cf545ce0cc819b0c89452e15984d522951b1e36387faa2e30424094516f8fe61cce40387328d871fd4361875f05a9458e061818089ff1a3427f9163100945b60ca801e8eb71b2c3ad516b8d961d6c16b516985ae0a148b3c75b0e7b204439e51658f16458e40387b2a2c31954217848109a6035422747358e6a0b5c361875ea2bf2044398515d84ee44ce34691330e6919ae324866a8fdb1fb4312478d8fee1e328adc7a30f6e1d323c4c7890f3b20443ce51598f3a20443f8515782f214928aac6c30e820a128a9c68905460a9413781fca2a31bfc8a7c7f70e6901f626a807d02ee05228a6c19f049a07f28a5c17500fa05228a4c2b30d5510a612481fc883f107c04d8428a28f064c0c891429dbf0a8c8a1806b0322092c0fe45198612146276bc06d07ea0c241d74ed59daa3b7c1a98ed69dab0d7477083571da9451635685bc854f1a2415682a6a2871a241535141813613ba89fc6610cf91d463ff8750a27b0ac4355435d86ba0d4476c4571869a15ae2b585710c8944ee04f801ea273177489bc64b0a8e44d634687bd22671fdc404419583260654322513180da3434897c3f7075d44b63308676a2570ffc0515129899a0f525cdc65f0cf91e9e3ff87a694db29b41568b9aa24f0e1c02d51258d122f8a891c5bd0b6e197c33d868f0c89448605e805aa23f0e0c02d511d8182446e1758262a233103c3b387ff0f01445e12386008a3301b41fa83a68a231a3c34985248a13146428886aa8a07142428186aaa22b341c2528d0ca21301b41819108a2270fbc1b4911186020d32887c0bf06fa016a886c50b22170fc42775109877e0fb41d351078d1a0b5440288070eb9441626a82b50d55440e26a86aaa2031a0c1c885d921ff129c87ec68d0f3a43ee40888028b9f1a0c2ec83910b9d43e632486690a8243de3f987bb900e1eea87ac20d21e71a3439687e3101543c631d862d0bda43be26686aaa1db1a0c1c884aca1d7105420e80a2a1d319242d384750cd9439e324865b0cd510ce219801ea1cb178430742958d0a09b415d8294a1c7065c12481d8a1c3177c1db50df8bc20832333c6490ccd319e204840d18cd) (ReplayFast.packedGroup 6 0x10c72980af259608cc04a86e70fb21d549708ddf04fe4b9e71a82451bf509fe252827f25cb090c6fd427f894a09fc72d52e38b0647e45ef52e1848237ea965c4a51ca602bc0868e5b2312055c030868925964a0c6ef92dd0d120a4444080a325be03046fd52df9ca61a4c34786890a424a846bf52dd85a238d2941c0430d1201ac69d82031b8600740c18191047a368c04a81db004e1b840df87ff0aae4a0c8fc52cb894a394c057810d1cb646240ab806100861a2404d84010672465c6ef8239012a1b9c3ec875525960b4495552cb894a396c11c815705220b0416982631bf509fe0ab823904fd465e04f810d094a396c8c4815700c2010c3448d3b0406370c0c8823d1b4602540ed8027232e1b82086c6872596043296bc6d10e49043608692dd243a043496b92dd848e382296bd2d70bfd4b661ec804305fa4b6296dc04325b30d5419e52d7821a395c73092d7230638fa96bc10d07fa392c1aa82fd013e0f640578061008605549068de5046e4b5604a86e50fde1dac19e92c58aae17f2906c0430d1234ec1018dcb032208ec9628daaa3d3029c69251d7848e37ea086c10d048e028404e84a50d0e49c46fd410d8bfe043425283f925ad39668d08dfa821b487408647158d2a1a44344806b03fe080c051819125a9043608691e9046e4b64252815700c2010c72980af07ba025437287ef0ed61c5490686030aae4b4472285770ada370c72c81df23ad4b461ee92c980864a8e1aa833ea41b01842528e53015e055c02183dd012a1b943f7876b0dc6200439186f7013e026c1fe8e4506aa48440f6920d021e49be006833aa423010c0c1800f03120cf49378dc2a41b047c10292a30d261a4434483d51a5a01c45dd51e9894a055c03091e925a64b2490251e98d12394c6ef83dd00d634ec10192c703060644968410d821a042c8f49211241a38fa908c0610d120a446f2806b1a76093496982031b96395c0c18191047636ac0ed8027242248747305211808602bc1ec81bf012a155c371860310020ff435b92111c9547a625291e90d0e4b2c96b52d987f217fa96bd20d1c6947a6252810b00c21a2414891e9255201ac69d824d0406060c0c892d31c8a4b441f785fea5ab02e411852d38d1201ac1268203003a1a1c1fc83aea5a3010c7228e531b86368c1fe80af07ba08ec0ed86030aae06fa8f4c291094a0424085806100861a1c1f391e92592100c06183f3259e377c95f806d0756029c01180a3076201d41199262a5930f9c25280610d0e4b2c963c0430d12377c729806b1a76093405792c6a3d30f9c252806100861a1c964840307e64b3c6ef8d6d257e01b41d580ad00460ec48f482330bfd4b3e1f992cd849a17fa964c3e7094a018434392c9259701b41fc9270a593010c3448d7f1bbe394c056806b1a760934963c20306aa370c0c8823b1b464b1604a81db004e1b943688050a58734cc8c88e60a58334e48c88e62a52738fc71c8d29094a4a4a95fcde51a42378425291911bbd4af69438e34a5770a4408952b9800e013a95bd1bb1bb10dc637387d90f5a1b8c40087751bba48146b68de5072a0ec427084f109ee13d46f08de306e2108295ac6870d1248ce1488bd09a831a1c6b68d411bca13840af9233181d1bae3758094a5670a44344929aa56339b42529186a55b496c6ee857725594abe9578237047238cc2bb8e42a55f496c6ed8ddd0aee49d2956d20507ca37a2953d275254d461e3439186a5571a1c7198e3f1dae129471a52a9a40a12946f252a79bb608e472152a587620eaa951c03b010d35066b681211a814a8627b8bd6a53f046c90d8d62873717241cd529d8d0e12944bb5275846e49d2715d1bb1c554a6e2e48be2872708dc148800d001e044c1c981f28d73010c35c52998d7e0cfa94bced71cad1c463888e5107c2396a94ac6e101294a4e8c88e34a523383c2b68df6a51f4a3c11e823f1b7d4a3e6e9823b1c85473e8e78e56a5071b34941528d894a1392945c6871bbe1294659427f8d0e19fc344829117a20b145f184a50946171c2e08dc319c609f613f827d21f54a262e48bcc837f06fc0e552878b9232da6cccdd904023662942c5c91bb54a0e1a6834f00a11fae40387eb0c494a060c48291040a07b293fc04303b6009c026527d879a149293dcde9040236c293cc3c7075549de11b8df28aef15dc3015275847e37a2939c68724e30c0c1d7526f8aae074a912c2d304c546261f59188a35348945cc47278f5e1c9a6cac6891b2a375c03591a884030644100526d8142109a935c191045949a63ac8770a4cf019c344821503fd499612385fea4c7479c04a5261832206d292fc6e301291bbe0128043015a048402786ef019d49766eb82911be5496e0358d3aa4b345ac16c42018d1201ac1098200a4af48040b1520b807a482a92ac043014e01cc02792538da21b6a928c29103d9493e03181eca49b09041014d3b8d1234ea3a3c8070e8d492e2a881baa47b02dc91e52498182098a923c787248b1d6436f5243848a0b32920c24304c547ce03380b7043a47ca91fc171028d48d60bf8524a2d71fd43af4d3b832e0924101411b8d2a046c0ad8693246a1d0c0a389931a7618a431d8b27019645ac64d523d843a097a91dc24303a1489e334871d8d1a1fcc40388048d831cdc3f1871c8237046c3a18d46823748d408d87431a75)) (q (ReplayFast.packedGroup 6 0x141427752a180860cea93dc6e10ffe1b346f4806b1a76374c93f927a8b8f0ffc2e3929384a217fa2e3c10d0eaa171c2329267a44a39146ee83d9259e391a912c3e107b6377c9678e528eab08ec6dc45c7821a05540308043012a1b943f7876b0b8e18162328df68b8f1a1c1ff84ef008609fc17e83410676155c1ac83550c060934251cde10a0a378a13fcddf259e4b1a086c3ff24c901e6086807904fe128c2b086051c7d15862e3806102aa0a442b045c7814e02bc96145619c121a1c76b92671cda392c1f482390086025437287ef0ed6158437387d90eaa090c9768e610b8e36c66d892da8b8f090c036868705f60ebc04d92248ac339b472583e90086372c2b2833e8947043403c8e6d0d0e09fc76b8e4b07d201846f285c70ac238fc0aa84a28b8f01e46f2827f0b8e090470444a389463822933c6871dae392c1aa91091cc1128e3438ed71c9601b4120920d25da0d54730427f821a01e47368e5704fe02b40538d891c1234cc8d08e3f0ea6128a8cbcdcb1cda18e431886891c9638ae2c18ce18aca2f723a9c24124cd09fe03c8e5704fe38fc03c86059c5638222b0c689237109fe08680791cda09fc92d84a3a566379213fc10d00f239b41f2806102aa010c11f80950dc620043918dcb04fe37942e48291031207ca13fc079021a39b41f2806102aa010c11f809504fe38221c7c0950dca1fbc3b591d4858315941a0427f80d61b8c40086b70dc21ffc36b807900c2010c344824124ce07fc1018d33040a060c0118169a54a01cc1c78107820e004203cc10d04fe01e48cb82c102d2029c05791c5252505a603c810d04fe465c1608169092747146f94169821a4624030815700f209fc8cb82c11c8608e402180950dca1fbc3b5824325da05a424992ed0d0e3b5c349868f0d122f8c95082938be64b220b4c24325da01840ab8239094604241498169092738e48dd8e2482d3090c02180950dc21ffc38286871dae05a41aa92a90ac6158431486310cfe1a3c2f9860518a643ec324864d19c2337464d91bb092619ea160c15700c20a440368687257e08dc0f486871dae01b495180a5015e028c1f68e031c8e4b94960876b0fde1d4c16052e5815e029c03680a501460fb469886870aae074c00e92d1878e0eb2960d18900861a244f0804b067d4a8e11b81e90d0e462402180950dca1fbc3b592c11c264a8c8848e02a5471a245f186871dae462402185f3254637da960d1890086025437387d90eaa0b0616082d30d2a1a4413180b7245a08bc12e52a98086025437287ef0ed64b428cbc27f25ca09fc8cb92c1015a029c057929325524b8697691a11b054b0603c810d232e1a1c13f8ed725c237dc977910925814bbe8c4806102ae390c11c8043012a1b943f7876b1b72159496852e1821a462403c91971c8618c4343827f1dae18e42c1868925da4b0497792e0a54338cc8d08d7d0a424a82977c06102ae08e4021809502124bbc97852f39c660b3416e8e1ca5df1b843ff870525de05a67198169234213dc6be52f18d124bae6df92eb05994bbe37287ef0ed6159496452ed80da4bb2960c68905a238e20b4c6891c660b348d082d302d235f28cbc10d0c621a1c13f8ed70c72160c03c815700c21a2414892e1232e029c05792c0a32f374c11b86310d0e3b5c31c85832312010c04a86e70fb21d548cb52ed87da4b9e06280a2a32f1a245ef82c5038e278203cc68900f2465c92d91b51bb5465e13f806d0d0e4afc973810d00f2390c13f86890b8e465c947823d059a36e4975c2dd1b79465e343806d0d12080c00e83ad07620ebc1f6819103fe081476b918902ae018402180950dc21ffc36b92a5078e465a721d1851c854b9e03c8ddb230609fc972c06d0d0e4afa03cc27f00da1a1c03c92bf814249c2954d1e92322380a03cc27f021a1a1c2e3807924b64aa488492bea44b496c93a922505814afe92d8de1231201840ab804324ea025437287ef0ed64b246d8c55703ad171e03680a5014e02bc95f80a307da380c9338d3080f3043415c928f0c621a1c13f8ed70c72160c036918902ae01840218689012a1b843ff86d70b8e36c40ff8203003a06441d783ad07da01e408492e197c617cc5ef52a5804601da03cc3b1040a010c04a86e10ffe1b5c31886390b0601e48cb8085132617cc4c751979a62347c6958d1d06aa15940ed86b89b6304348c4806102ae0ae49478043012a1b943f7876b0dc21ffc36b86310d0e09fc76b86390b0601b434492a91b6615945ef81092592378495f83ed00464a9403a45c780da018434386891bd207fc1018205003a06441d68db107620f1c01380771a7109fe252827f25ce129413f92e5021a129472d91971bbe09fc119918902ae0184021827d012a02b4975427d894a370c344829117c6171c2e08ce30946055c33f86e70fb21d5413e82c4a32f09fc25292e084ff09fc2528689232e4bb497792dc9cb302b472c8d7ea5df377c34482911102028c0628dfaa5db04342528e5b232e377c11c918902ae0184021809b25da02540568d7f1bf6098c1758e20a5db043425291971bbe1a2496e86e70fb21d5472d823902ae0a4416082d325c637ea975cd7f25d3039471052e38136098a965ce5b0c7218c434492e2a32f04342528e5b2312055c03092cb232e4a0a965c0a71bf6499c696427f821a12948c4815700c2) (q (ReplayFast.packedGroup 6 0x8e411e8db31b8e01ac97342c187d21a1c277804306760d041ac8565058107c612a810724ca390c1f4868700f213bc278806100860d5489283a503e215949038dbf0472468404a814f1ad507c6021810700f21a1c27784f104aa0ce49328e4306aa44941d283e90c6218e42c1806103e24792903c3390d0e1a248fc856500da0ebc6d9801d24990e961f483390d0e1b8437287ff0fde1e043b5840f06760cfc1d882fb074a47e2892c35504aa041c9328e4307d21a1c03c84ef09e2018402182fd06761d9c3b587ff0fde1e04372840f072244940f8c10b012a08cc11e92f0820f01e41fd81071bee0284344825500f20fec979810780f20fc40838e0301421a2412a807907e2041c71c82cd05ba3892083c07907fe07c412a8e43020e08e41fb83d700c2010c3448dfb0b92475404a810b17c5475637287ef0ed646961aa8043240d07c612a807907ee07c471a91bb1c4107c691191d504aa01e41ff8e43020e08e41aa83d701360284030804305fa17240f881d3030607cc8d2872483e3155c96c876904be2004102872303e1488e03c83f70142095434492dd07ae018412a807907fe390c08382390086042c04a86e50fde1dac1aa920785fa0cea8eac25500f2041c1fb80a10d1247549038e35059a0b74710520780f20ffc31883fb0c72160c12a8e4301421a242e48bdd0aca4baa8eac25500f20ffc721810704720fdc1eb80a100c2010c344810b012a1b943f7876b25e2159496c92dc820f0954083925b238a376a083c07907fe041c12a8e4307ee0fec1eb86390c62160c0b4810b1a3747942b28db882d305a45ddc23d1b71041e12a810724b64adc6ed410784aa01e41ff8e4307ee0fec1f883d700c2010c31c86310b064bd49118bbb020e1d4c6ed8db3234208f48ea92070d7d041e12a8d29020e46840a78d1a97771a4c348806f07660f543448bbaa5eb09541eb80a100c21a24085810925ea49cc08387531bb60b3416e8dd8820f095403c83ff1c860fdc1eb8d21020e347a97ac25500f20ffc72183f707ae377c6e18107847a041a939c02305fa0ecc03a86db0fde1dac97a425580f21a1c12a80ad015e49cc985910d08ca35f2985c4d723ed49e61f883fb1c8d49ce03c8255015a029c057930700ce4afc9548291014a1a1c939930924f24c12984c243014549ce03c83f724e54c1e3438d31221a346a982c3390d0e18e4318868924ca160c97b910d1afe36346b585c919c14bde7298e630b9238aa95fc6871ae2443470152a98d0e4a448868d6d0ea6346a948cd310ea6378269ccde90ea634e2939c255015e029c03c83f125f2394c7018d310ea64acc6f04e2b867218e431886891c56371a12ac68700f24afc12a527180da49c28ebc06d24e5095603c825523ae4a4497b457784a215da948c07904aa475c1f283d70c0a499495151d786720f841ed87111ca6475c90e4ce3a40205aa12ad2a900f2095467192b325ed338e12a80790cfe4a8c9498ce2a423090c2ff4ce380f219fc954823700c2055497781892546338c87fc5fb0086155c0df81df2521338e123867f0bfe4a8a33fc3fb07fe394212ad2a9046e01840aa8043012a1b943f7876b0dc62004148807909ae1a1c33f82552566338c90884ef1caa43fc19d4e5586b20d5472a85051ca543fe3918061001e0bfc0f985c121fd4846954823700c2055402180950dc62004391825525661b943f7876b052201e405083f11ca60d5490881ed040a37ec981c09b2603028412f5223a3f2479212ac07904aa488c72d92fb87fe4a4a911d2a9046e01840aa8043012a1b943f7876b0dc6200439186f700f21a1c1c9930301420944277833b06b20d5497d4255a60237ec954823700c2055402180950dca1fbc3b586e310021c8c37b81e9057201e41c992f525f24bf412a922306814c0e954823700c2055402180950dca1fbc3b586e310021c8c37b807907264bd497e530180f24c040868e5aa6034aa411b806102aa010c04a86e50fde1dac37188010e461bdc03c868707264bd497c92fd09de091c731833b0a0a4bfe1ac8e68a5fb010c34392f909de0cec1a083590aae180c97dce630a0a39a297cc3f107fe398a97ac04325e94aa603c868725524afe03692bea5cb01b434392bf87ee49c2954c0790b8e4afc954823f02aa01e40308043012a1b943f7876b25ca496c6ef92c10947496c02182fd25f2010c34384ef06760d641aa84a2a5f30fc46f092f586aa0cea972d2a9047e055403c92c3020e4b9497a52f788ca391297ac60500f14bbe2328dc0a5cb08fc0aa81699bf601840b48db8858337242828dc682d30bf402180950dca1fbc3b582c0820f01ac0308043012a01e4344824104021d4c0ff8203040a060c08392cf02d23912967c6930d0e1a3c1fd84ef014611540628d1d818214920b4c6e310021adc37087ff0dae01840218da11a56009c0b4410780c2010c04a86e310021adc37087ff0dae347401392c71b86347c17e8106a58f010c2b281db037d347637188010d6e1b843ff86d700c2010c6d18d1d05fa008c083c10700e54b0e11f806102aa010c04a86e50fde1dac6ef8db323aa4b062328ddca3ab010c8ea52a980f2171c72d92a9257f119438852a99bd201ac69d82b9251e05540308043012a1b943f7876b25424a8e2328e50a5431a1c17e92a106b20d547348e6307e2) (ReplayFast.packedGroup 6 0x38d42b282fd25b24a043b48d9d90021dd213fc27f0d730f5c1ed83df07b249948c3427f800609fc932928f08ca1ae26ccc06b0482028a35cc68724ca01840aa8043012a1b943f7876b0cfe1b8c40087750e461bdc37087ff0f021b3427784f11b82394422b8e4906be103c1d886b91c8a0eae03683aa8d7301e4030912507660e6c69587531bb919fe021835510f509fe0aa800300c2010c1fd83ff07ee4a3c04a86e50fde1dac13f8dc1234a370a13fc06102aa010c04a86e310021dd439186e10ffe1b5c1fb83fb0142027c03c868904fe0d5433f8e4523aa0e641ca85c9000e479213fc06102aa010c04a86e310021dd439186f70dc21ffc36683ff07f60fdc03c827f1c8a4754892839484ff01840aa8043012a1b943f7876b0dc6200437b807904fe0a441c9d26f022509fe03081550086025437287ef0ed649ec961856504021ae496c81db1b45000e201807900c2010c343827f072634cc0018e3f1b7e38cc0ab8ed71c6a49949478e43012a1b8437187ff10021b3437b8775250236741af845b1c7934ce34383dd07b2473a001c155072609fc03c806100861a1c3449265251e025437387d90f5a47d40018dcb17a222c4270829109ee36cc6b5824105f7030405140038d0e3b5c03081550086025403c868900060d7c17d92330dce1f643d686e310021dd40aa807900c2483217dc34f00c2055402180950dce1f643d686e310021bdc03c82fb001a003c1a681130aae0a440df81db09ca36640768e6680071b8c40086f70dc21ffc366815500f2018402192451a660a440898003009d34ce3438ed70dce1f643d686e310021dd40aa807900c249ec69984e1187e13cc94c82412506102c1ca529986d6378a8fac6870c7218c4728858323ea32ca1c9c27f00f201840218687013e02841eb83931c7e38cc0ab8ed707fa38d49478e43012a1b8437187ff10021b5c3ba9281000e4a6495bd2871bb54a66344875303fe34a410283b300ed4a061cd83951bb60ecc3a98d289b3b1a1c76b807900c2010c349869105f6001c00680510222077c0ed811f1c8236741b68551008247cc1ea8330a41b100c34986870d2234cc2708407072a318c902875307a934ce72b8de5072a1d4c1d98d32872709fc021807907260f5c0308155251e02548fc86e70fb21eb4906835f02aa0f5c272845b1ccd49362728dcaa41b49143438ed70dce1f643d686e310021dd403c8689241a49ec1488345174148360aa83d70142027c03c806109ca483472b839b1bc9491637087ff0d9a488e02192b8a3f301e434386891b822f441488ddd040236840ed8a26872705541eb80a1013e018434483f907fa39146e0823b012a1b8437187ff10021b5c37b87230eea47541ca8007072647966ee875303fe34ac1028076a3ab08ec04d809f00c20ec41d98d2b0ea600ec6ee9281011544960aa80610086001c1c980511bba076c1008da084ff018402183db06aa09fc932928f23aa38fc0ab9124a3ab09fc932928f06aa0f6c030804302aa449604a86e50fde1dac43d4d1f9b661d4c68f487b86720cec19f82fb05fa481c8fc8e5a84ff0d541ed8061008609fc71f8dbf02ae21ec721928f0aca4a6243dc0a107b601e4030804307f238d417e887b258a4b6243dc7690ed620043f787750dca0e5404a83b3046a1dc669487531bb509fe1ed80610086055413f928f012a1b943f7876b0dc21ffc366835507b60e9602183a484ff0fe40aa80a1013e0d541ed806100861a2412a8095046e08ec13f8db305fa1d4c0ff833b1a3e08143b883b3248a4a9212ac0430dc61b9440087ef0dee1dac19d810582aa01e4030800d05fa044c148827e80f301e412a8105014a02b405380af10f64afc98382452342019c6c1860587e2028a249d20f1c850416082807909261814715c689236d124e082807904aa041e2328e32820b09540828493020d2ea604a86e10dca1ffc3f786cd0ed60e9602780070675041e1d28105020e095403c806100862ea472183e905822eec3b587ef0dca02540a792be9a3715948f2487b8d0e21ea5d4c107020a09543b3487b9c7244346bc43a5820a0954249835507b604143438079020e13bc278825500c2010c3b38e43177621ec085809523aa0e9243dc631067218e42c18d1a8ecf17fc1298df2820b0ce43438079020e13bc12a806100861a2408291d704861d9c49d92111c861c4443d82391a3a025496e85c917513476344814f05a235e25d4c2fd0486010c349868f0dc61b9440087ef0eea1dac1cb833b06820ec41a7855703a6005400c801d26120314292847b065d21ee92d868905a2376a3b3c1050486041c8eb82550d124b7412a8043020e01e434384ef09e2041412183550bfe390c1ed840300c21a4c347868905fa0cec3b3876b0ffe1fbc3c086e5081e0ecc1c88e2b012a042c43d8ba92612120c68e4e2ba4b608e469088d503e302dc9844105820e095403c80610086499472183e903e24494160876b0fde1b9404a814f020a24ec6bf8d79048a4b8249dc687221a468471c410584aa041c9328e4307d201840f89125008601e4160876b0fde1b9404a81050216053c3b387ff0dae040434a86930d0e1a241c59305255201bc0118075072238ac49d910d02910b061f483390d0e13bc02182c105f60bf490391f91caa0cfa903c687075f01b41d751258466)))) (q (q (ReplayFast.packedGroup 6 0x10c0019277012a1b943f7876b0dc6200437b81e900f249741c94103800637cc6eb92d3020504160018079020a496c8e282558d0e1a240b4d25d17a10416001810502aa09546f9410581421a241688003020a21dc0b4800300f222a695a8df290ef4a3c5dd918482d31a4434a80030142027c3448403020a375c0ff8203032208c400e833900c2010c04a86e50fde1dac43b840102d24a8472d48778d0e4b42082c0a10d120ffc08282d11b41041608282558142460a082c3f9000637cc081c35500060184021875504aa0252001c0790d0e000c92d824302060f5c0828d1d255a17fc43b8e4307ca22a449d4877a31201e434386891b960a4443d8877259d347608283d704860ce41f0893b25da4994388493ba3ae394a082c3d707b60f7c1ec91870aee475c72241038006090c081810502aa34748d0893b1b41041600182430d120b4408281030006090c92d80790ac217fc45592b51bb122ae71c8e43018a4bb445580a29bb31a1c6f088a9818a391a2b0c39b256a128e71c83ef1c650e6e6f083ef1bb9041600182430d120b4408180030486496c03c806100861a1c08285ff254e025437186e510021fbc3ba876b073622a4886856109de475c2518e5505fa044c97e48a980c2010c001925b048604142ff92a71b4d0416081800324b60184021810511524a9c04a8dd91c720fc471f4dd98dc620043ba81031152000c92d807900c238642b083f107ee4be40898e5291530ffc1f98e60820b040c001925b00f204149538dd88737376c71c8e4325da044c71a41058d0e1a241f98e3924663782081c003048601e403086870d1204141cd81551a3a46840608da101461194033806d10ee38cc6948e35020649ca1cdc39b0006090c8c144e189ee22a21cdc1050006090c03c8687073613849498e3d1c8638fc7198ed7259e22ae4558e349c7b090c92d80790d0e1a246e592a323ae4b041488bcd10ee17249678e449b971a1c3448e4b1bca39b476b82912512395a270c06100860414001824307364abc04a925b00f21a1c6e584e11c790e6e082800324b601e4030804306aa398c1cd92a7012a1b8c4008775221a376c721811323ae38d2886c6e50fde1dac37188010eea1bdc001925b00f20184021856123ae0cec251800d2575158603c80611cda37942b081131cad398e082800324b601e403080430d0e372c95380950dc620043ba84e11bb6390c08992711c6913860828003048601e434384e10182391e45880a289c31b9c3ec87ad0006496c03c86870d122f44270829109ee35b26e5c1050737484400141058006090c34482d10209044e17e839a820b044c08281551b420fec71941058226000c92d810500f21a1c6e58e3d9bb638cc7218ed72579372e001925b020a4a9c0308043012a1b9c3ec87ad022601e4343868909ca48cc6d8cde507f63772089c105000601e4030804306aa044c0aa8da11c860fdc71a82fd25021ddc3f7876b1b95044e001925b020a4a9c03c8061008602546ec86e310021dd40898e3f1c860fdc71a82fd2501044e001925b020a4a9c0308043012a1b943f7876b0dc6200437b8dd9048601e470c8291022600346d84e19a4b637941fb84a38dca1fbc3b5925b0946377a6ecc0610086369e04a86e70fb21eb46d34dcb8486075c2ab833e820b000c92d80790d0e1a241ff83fd1b42041471992331bb936860aa81571c7d041603080431b4202540828dcb046e38626e5c00324b604146ec4d7d88061a4c347815b09ee14846be4da1820a0fe41aa82551c3104161fc83ff0136000c121925b00c2010c6d08105012a446c6bc82371ad93686201800324b601e403080430d261a3c0ad8521020a02546be84f71c7e08dc6f24d7d8d0e329a082c00304864b1437287ef0ed61b8c40086f725b24b6c0828e3480071a248db80029a571a1c35c42c1848a1a2416682dd234235d2083c4f7194d000e00181071c72031403c86870582499472186e11c663b5c71a88ab0146090495b48ab8d0e01ac94288aa8dc3390c7248dbe8583000c0838e391b7e01e434386390c620fbc1f98e330b061ae47214107800601e408383d705824994370846510f71a1c38891091c8d1b86343833907d21c448848e6285831a1c16091891cda0fa41f2929723e90b061eb9264820f055400180610086041c6e59265251e025437287ef0ed621ec16092ef020e000c6e5815500c2010c932928f012a1b943f7876b10f60b0437087ff0e0a1b3434384ef09e2135c8fb910d08ca35f40b2927f023e048c6d091f31a5521ee34384ef0086398c951850525fe21ea6e5c0790d0e18e431883f107f60ffc97c92791c7a371a083c15500c2010c001810724ca4a3c04a86e70fb21eb403c86870d1248cc6e58e611bca399e0628d989b9705546d3c07909c909fe091929c820f0554001807900c2010c3438689020e4a3c04a86e10ffe1b3413f91f907de371c5e882911bc2080493f8da684ff05540308043012a1b9c3ec87ad00f218e431883390b06493403c868704fe1ae62b28cb284ff05540308043012a01e43438689246649ea083c0a102aa000c030804307f20fcc1fe8e531b8e391c17e823b012a1b943f7876b258a0d02001c6b904fe36fc00180791b96499472181071c931a1c31c8631067238f62b285831965372e03c806107f60ffc1fb8e331c86) (ReplayFast.packedGroup 6 0x1140018cf70dca1fbc3b581691bca36c41f882fd0cfe378419e835101d6378a0b4c6e70fb21eb41f2928c823b000c67b80e304aa3784123800319ee02f46a68ddf0d261a1c3478d6d00f2043405185211bca1294270411b823608dc11a8dbe82371afc6ed407980f2026c089c24704c501e634783ff07fa1a5417986310c7603b423540038e86000c71580790e86000e0018d4e80f3000c91580790d0e0474089925b0e8649c40b4411380061a1c3448293023601b476b811282370a4c03c928f0e86000c08d80431aae358c6a58d5902d201941f2806b04021d4c12092cf1a923464081818503b6029c2f981be85270474343927100f24a3c3a183390e22000c0218d631a9635640b4856505fa08041a08d490ede06140ed87af0e32072a0b4c003253d04760b4811d014201e492d87430006046c6ae8d6325da486a08ec00302d2047414987431aba0fbc6ab411d813e000c343868907e204746ae429382d20284001829325da171a149c003020601e4947874307ae028404f800302361a246b18d4b1ab2486c03282010ea6080c6a48d190306029c963416980f2000c149816902061c5492d92750d691c56001829302d2040c03c928f0d6905a6050809f259e05a235ac743015e0f5c050809f0006046c02186870d12355c6b18ed724363564100875303fe01946a48d19040a025401383b323ce01da149c0790e860a4a33fcde90aca36ca149c0af07ae000c08d80431ac608fc33f925b238e486c1fb8103012a1b943f7876b052519fe0018d63047e0d5405783d70236352c2b286b524360fdc33f46b58006010c10087531a9234640ed86b48cff000c6b18d4b0aca0ce431886390b0608fc05783d70086040c4658105812a1b943f7876b259101e600186870d1201e43658d5480f3091c2ff82550006041403c85c78e863572082c3fd013e05a203cc00307f21c543a1810524b6000c1ff810307ae09542e382471a9a08dc03c410587f2027c33f81048e2b1d0c6ac467f813e1a1c344811d0cfd1afe11d8db28cff000c1ff810307ae09542e382471a9608ec03c43938726028a2e3c003015a029c0578d831a6246cc6ae4393816e03040a642c1a34e1b3212ac3f324c905a600186870d12044e08e8d56820b000c3438689023a3562081c1590e86357a03cd2c50097010c03286bf25b1000e3438079000602940578103020a47a47018067232239640899185238a19fc6dc8df707de1d546eb85c91446012c0ef81691879044e1299212820b040c00180ad0581040e03c839311520e4c03c8003014e02bc08181050d0e171c12192ed04aa390c71a85c91446018403c800301260e4c08182551c8602bc2e382431156128c053810525da38d408987770fde1dac17e804300960cea2e3c39300f2000c05380af0206041434382551a52390c6df91911c6a17242498a230726040c72180790006029c05781051a52464471a85c90d0e012c0ef8c3d06e63902249cdbf1c861a1c31c86310b0638cc2b28cae87331f9c3b2876305b1095612a839380f2000c05380af02060414343839923d2375c0338d3b1b720e4c6fb8a27000601e4343804b03be05a461f439980f2000c05380af020a02b495487710732496c1218d6d1bb20fbc91b43998006029c68f80af020634e403c8105014a1a1c1cc8e4923ea22c40518241144e000c03c86870096077c61f83731bcd0e6603c8003014e02bc08181050c7218c41f785831a5647e2082c6870d12380c71c92332521040e00180af014a01e4343868902060fcc932849323d237cc0338291014609446dc81051bee276400180790d0e1a2402581df174205a61b98e0e820b040c1f992650672000c0568d71015e4afc91b4103800602bc05380a51c0634c4123806701460ffc1fe8003015e02b491b8d828007000c0828715073201e434386890b8e48cc082816902061a1c90f8e431dae0fa443d45c7820a000c2e387148ecf1a1c8e74715a3a6384a2e3c1050e2a376c3b3920507160f8c2e38de48ecf0f9c91292e51bc91c561eb92cc8927380c6eb824d0e29095603c92b4820b040c00180790d0e380c12a84931c2619fc6fb810507de1d549438dd68eab092c38a467fa38a36e470986950d0e18e431886910d120ce42b28583195e2f2c51081db0cfe07a42e481eb1bf62a648c8822c8cff375c1258d94892709541ccc2b90206000c70185f107e6124a12ac00300c2010c6f9815502d2384c11f80950dce1f643d682551bee37cc0aa807908ca13947044255800605a403c8255072505a608180031c060fcc03c86870d124b340b4410382060f6c699846507b60f6469992e51c89041634391d08207040c00181050cfe47148c28df710ee01840218db9073202540ab84651c110e6634486e310021dd41cc91b91bad0e663438ed71bf601e403085c90732288c0ef84091c1e0db461e467f800604140818df31bee384c2328e0902aa0184021823f1b4d041634492170206000c0308df31bee05541fe92cd0aee375c6dc8755031243fa081c00300f21a1c31c86310672040c08291c5230a160c35c8db8820b000c03c810504ab496c12a41058006040c082806100864a3c33f809502aa37ca33fc6e50fde1dac33f4393867218c431c85830d0e36e435c8e12820704149078003020a4a4c08181550ecd040e1aa810300c2)) (q (ReplayFast.packedGroup 6 0x90c08682628237007419a410d80060bac67f4103848615bc2fe40fd81fa37cc07e81031bf5041e0c781ba820701e407e827f0206496c347869505ea375c07482011c5d040e03c825101fa496c949809f07fe124c1bb40fd81fa01e400181071a0103f607e80031a0e041c03c40fd80f203f40818107817a090c34a868f04c603a41794103a4b6000c68992b319ed03f607e80790486485207ec07924b6000c318863b01fa340471a8ddb1c7e02f425281031c86172408d8168820738fc6bc82551afa38e204ac0950dce1f643d684de81fb01e492d80fd1cae377c148810325be01e492d8ddf1afe000c68386950d261a44083922d1a5a05241178da30246081c48141038006341c318863b0aee05a207ec07901fa07b405e8da10486496c8e386950d2248b40818107045e097a083c0bd048618e4318802f00b60e1c1ba857903ad040e08681071b1202c41ec8102821b39842b08de082071a3c349852124ea1a2408181071cda379414885c9030e21e48d181f2820f1a3c34985210d0e12942b081071ad903f603c824324b6095408680bd04c615dc34a868f05e618c431d80fd08d515de1fe857682071a1c3448d8f1b56359c14884a5020504360018cf70522043233fc24d0c05171e019805a84031a24148820089470fec2c141ff80d61a543488689235607fa249c0030d261a1c3478cfb1ae2382405984a501460fcc29081071c0501e603c800319f603a46f8439b8dce02521bbc6950d2605246eb82910d0e1a246b88d251c12048c25289348527121c292427f800633ea100c5c9235107b600186950d2644546868ced256a33dc3a9814904fe339a08ec49b0a49043634786930a42000c3438689222a34346858ced020713dc5e3407980f2000c67480e91aa501e6081868900f201ac1208203000604346808e43017a028c08e833906ee128c3038e40823b04346df81031c8638cc2b286310c72160c0018d0100f207a43b88e3500d609043a986950d261a44149827d07aa38e406e80e30766052c69e895c821b0184081868900f201ac12081ff040a1d4c1008155021a0dc40f6811c86ef02f400a837700b50476001811d1a0d0dc606283ef014507b603c806b0d120904101810d002a02f4051834500b504760018d1307ca33d4022811c821b05540308631020618e42c1871123b21a2403c806b048207fc1028753040207a434a86930d22043413e83d503da02f407480a301ba03ac07184eb029634f471783711a3e37246e38d6b09f2256c1d98e2086e338746ba8e251c4e159427c897a84fb0314302410d82060a4c31886390b06000c3438cf51a26341488a86b8820701e4001810d07fe0ff4081829319d1040e03c810d07fa0ffc001810305263402086c2410bfd040e030810304aa01e403582410d1207fc1028753040207a48ec810d24ce0a4c0f6c0031a0e04760018cf51a1633c4673823b00560ecc055810ba4c601da03cc6390c621a2403c8103253e05546d08e351b7e376c72184650b92160c71984930aca042c5ee4103823a35540868102823b04346d0411b8006340419c8687255619fc1ba805b006200bc8e48d3d12e501e608e8079253e0e6c071811d00f24a7c0f685c708ca0ce41cd811b0d0e09f471a8d792556390c2e4867f06ea478c1b88973024634a233fce3f1af21a4c343868f0a4238e427b8ca284fb119419c929f238e0a4433f92b31b8635fc3b3804523124ad496f827d06ea02541b880a91a5919fe232833925624ad22e3c39b01c618c431c858307361a5434986890b8e38d46df8e331c861b842b285c917ba04248f0898a8b8f18c431c85830522171c6e18e451a36396a2e3c2910c6218e42c180bd0d261a1c34786890cfe13bc22b85250b8e1ad42e48bdd1c9e37042ad8dd08d6b18c431c85830d0e1a246e98e511cd239c41ab855f17962f745d38391082e2ed233fc2910d124a6c7368561894a4ad20f6c079023a07b4071839a83db047403c839b03da03a471041ed8c6201e431c91c7023a0e6c2b084650b060fc426b811b0d1207b46df8e331c8615942e4849317ba04248f1898a83db0a440f692f723ed07b614891d925660f5c04d8dd31b1a062405880950dc6200437b872303da08148c5810f018e03746a245618cfe0ce41f785611c6a395c14892de8ac31a3c34985210ac238fc9598e6c8ac31a1c2528561256a35e472184f70b92328a33fc67f1c6a0a44965467f8cfe38fc73682910b92465a33fc4a5256a124c2e48e428b8f0e1c270c03500b50e6e00186870c7218c43448cf51a02341c68982910b922f3488a84650b0633846824079a4ca01e4001839b01c633a21cdc3ff00f2000c974839b01c634321cdc079023a038c25280030d0e1a249198d0080f301e493242938c6218ec0b4c0eb08d504760018cf701c6377c08e8de907ca36cc022800319ee02f46a6811b238e1a5434986870c7218c46b681690526025405480b11a423784033802f06e20e1c1ba857b1c9e4a2c6f284ef082e47840444371805e4482149cde907ca36cc02286e50fde1dac14984651bba0bf433f834085271b9c3ec87ad0dc6200437b8de907ca000c67b80bd1b6637942528d4102223924006837082d335b46ef8de907ca36cc022811b0c7218c40b48095016237841cd83f107de19fc6f28583251505a66f483e51b66) (q (ReplayFast.packedGroup 6 0x10bc23d844e9c3304540a54e138eae1efc2e84e0f8c7e15540208305065d3826217844e9c071d248a792289bf705e41794df78992045425d4df38a6a007a6f8c7910ff619aa6f4c78d08810b3612582cc9bcf1fd422086150cd5379620585df077114ce29a8533003d378e21884b89bc304546efc4350975377615686aa9bb745ac16b4dd982ee028a6ebc0d5089d374e065812c9ba31efc3ab40f781ee051a6e5c68d0c2219aa6e4c77d0f41371e13582989b8701940318dbe9b831c74335412b80c2017c0af812a9b7f14ac2e84db9885a12b26d9c24b053a0b426d8c06507ca1d926d5c4d522960acc05180670291369e26384be9b4700ec0444da1807a06ea6cac6d90ed1363e17e835b1b1b0cf46c4c2c100a1360e06186049aff049c0394d7d8ca606ea6bcc4cf029935d6160804e9ae300bc0444d6d89da10d425c4d6b896604626b3c09b013217fa291c49b0a3b148c34d851c9ac301cc67d81649abf02f46aec035223d355621a84c309ce12e26a9c45701fd353e12f8d498142108a6a3c0c504bd3516013805085df091416e8d3885d304fc6a282ef05d21aaa6a2c13d0a12098c13280a1010a10926a0c3ef0699276611189d885c3091406082e104b534f621684a69a77451c0dd4d39818a098a686c0c11a1934ce1b6834c9a630f743b24d2d8aa216f2695c2e70d5534a692980749a4b459c16a4d21848e096a68fc24704bd347606284229a370b8468cc2452491344e11c91de9a2301040da4d0d85c2098a685c4d10d55341e16e824504c53416122827c9a0313e42074cff80820cba67dc6d90e0d1ad601181230d6933de129912a99eb0d7c27c805524020592678c37b084533b6268844e809b008c0264ce9803a06ea673c27519c31ccc657c75d05a930f627c816497bb06540dd4bcd87de10825e5c01d06612eee1af8054976b1d948cf4b9ba28e06d254cc2530c0128860ca81bc93b30f3c045495d8ec61a32115c3fd0145089e11586a7044d256e180836d066524ee89a8544915701cc36d86d1009922a605c83cd011521ee180833290f31c9c0f748778d1a1d8c16b4307860e0c14322481182ae1d92112c039044a0f4c045480f84a60b3a406c73d0e6113ee3b587b509f5202e061842090131dfc3b54807885a10fa402d1db0679042e02f810a837f01140df404b87c2012a35ec0470d79200603192508fff0fac27246ef818e1bba3fbc05f24a91fbe328912c8fdb194489f47e98b0a3b523f3c6891dbd1f8e06081808fb70f6c96d47d980be4a923ebc23523e11f4634291fc86bb0d7c1ae47cf8d0e44c2028c04300a10136021804c80a7010c029404f8086013a02ac04300a9174634085d08b9b1a042e645cb8d02172a255c6830955129e34184a68a87192c2a145458c961512087c061021d01de02f807683df018c0f7411180c2044219ec047067901ce02f8072872f01941cb433b808e0cea1a0c04706810cfe023833e839b01140e641cb808a072a1cac065072901d602f80748f93102c87042798c9e09e213bc64f04ed09ee327827a888b193422244438c9a110a220c64d088109d632782748cd3192433444ad8d0612b2254c68309510a663428298852f1a1414b466d8c9219b221fc64d087d151e32585468a7f192c29f45418c9615021c3c651070d1f163fb87ec8e831fdc3a047bd8fee1ef23b3c8070ecd1dee403877a8e53201c39446fd900e1bf23dbc7ef0f9d1e5e3f787968de31fbc37847658ffe4a523b1c7650ec51d3e3b2874e8e771d9439d472f8eca1cba38fc7650e3d1c0e3b287028f6b1edc3da47a38f6e1e8a3c8c7b70f211dfe3db877e8e031edc38047bf8fc61f5a3d8c7e30f911df63f1877c8ee71f8c3b947af8fc61efa312c8110c491eb640887d08f3720443e247598eb21ec23ccc7590f351e1e3ac87868eef1ebc3ed47758fb21eb23b8c7d90f311c2e3ec870a8d6f200435b470f90021c3a346c80f0d191dae406868c8ecf2014346475790161a3235dc8090d1918963f4862480231aec00846b78d6e004235ac0ad00861ad231dc14f0c751d5632792208ea719848ba472d80d64532214c06b08511c8e3288b9a8e33010488f43a780da0e9a047c067011d022e033808a8aab194c2aa43a980da0ea21d6c06d0759080e035820283fb01ac0fe42a38d120a8a33bc6510ced113e32a844e89771a1c25d44bd8d0e12f225fc687097d12e634384b88113019c044408780ce021a046c067011919e632886788cfb194433e467b8ca219ea154c68905510a9634482a485431a24150411980d2046208bc069022d130634384c086eb0e2c1ba4715800647fa388c033224102fe05f91268def000c68946f58006342a373c0031a0d1b960018cf48dc7000c67846e18006339a35fc00319d11ae60018d108d6b495c026463b80c2031c090810e8aef1acc35545618e6e05163f1872c828705143548142892717b41144387891244b21bbc4ef086a12fa17bc7af0ead0bc617b869d05e10dd6715807884ab1ffc37a4201845e043605b826281fb000c67f40798e8603f46a780fd1ab201e492d929f0aee355c17e83e104a235546a68237000633a48e38255020635746b08353021a351c07c8d52821b011c0a880b125a903f607e80e3021a09fa0f9c18f03db09440e8410d81fa01e4071810c82d3090c12f410d8182) (ReplayFast.packedGroup 6 0x213c415888104120384076881d01ce228a40fc26d04d62122104c209103b215c458481b80ce01ac1488f3b024a3e122e1d1db1ef2049479142bf9102213c40e88670cb609b404e80670592220c15d88ad050a476c14b87470e7d08261048e09109e220404e82bf059221d42e18815857622222e1c5c30212019c0348f651e1e049c45688888b87196c13686490d0a206c40c842d05760a1439f87470fd61d9c14a85c310490afe1048e09109e220415f86b102fe149428f84d71056042440a881f114d20e68f08fa0903f04243248685085a11cc25487a31122105c44d87d98bbe1daa15fc209109e220415f8e0901ca1f6443780e51c1247a4406c471114d1f6640b881f103611c43ec82b920d11f6632d826d10d10afe1048e09109e220415f8817242a042440a42bf85a6382403380690fb203a46d58109102a20e444e885308e6032c7748e81101a3d7401180a7009e0afc67148398212196c7048839114d3a3639d91e2902b019c03488151ed920e62388df1107136ae40f881b12bb10b423890e710971fcc3c5843e8fb3212c15c886f0fb2228e084806700d23e7c78681271ec521be034881f113a214c08480cb1ec5212e32d826d10de212c40f486f84da213432d881b08e221a6142866b10c31b243fe484d8cb609b4425c109052e45543a4483980ce01a42168471088220567d481271e2d082604e82d104110bce3fd90e68413215c45882f31102213c40b8109041203244344209909e218406e80db01be2204009801904e2036421782088d6b176c43742f381b6037c42788811056474c084888901be036c440826d05e6213c43080dd01921924342801300320ac413880d9085e08248ae806900d63ecc0338f0d0026006441c8071040e21347d68325037915c621383d4841301b403c809f003601a483482091d1a0d3c1b183591f9a15c47e242f385e61a6435a42f380da01e4427886101b6037c06488810d560bcc2e988691096205440c886b85762032425c26d0c921a148e9915d109521a6324868510922196135915c90c7036c06f884f10ce218c40e48618026195406c46b58d6a2182431d1d31105218606d80df109e21d441591d311121ac445d485780da01a4428c435097d1f6640d847120d11ad642e806d00d2213c00980d9085e12fc06e80db01be0324440906908ea22c413586490d0a019c03588510cb6203415d82bf04ee1cc439d873d0ffa1a34143866904120a4479b8eb51fd6077c35a420980da019c03580691f3e3f1c7868fb31d1a0ed405482090046013c92987d890a309ac342806700d6205c430810906360c7c431886b0bc61dac35d8701229e04b413c8071034608bc41d484f9102019c034895d1146213c902869b0d3a486a427c8a30c924584440809f013a019c03482b905920acc0b88dab2422050c0a480c90992213c432886910c6219c216847108821e4490f886e909f1924406884f109a214c428842d08e211043c88857243f1a142ec876a901b196c1368277101a0a12902d205056605c4179521b8292036c0a5521590ca11c4434521180ce01a4906c4cf02e60522902c875111247de32d826d057641b66928284a0d301ac0348fcb20da0a4484b48ad8cb609b415d9168914725748fb8881013a228c34e82b505660b24456495d80ce01a407280df028522b603591f910e2221442182bb20d207ac46748a3a3ee45844408685013a01b40338069115a056c0b880db01ca0b240a5869b09aa47e444b88711146221432682bb1e8e424c16b83b512b922b68fb916100ce01a40a181490192037c34d84c923f222b4451885923ff10b491491fd8e721e4422151f98cc219ea8fbc06700d2038407381429e2b049c0908f14a3eb027404b825e9bd337a435d51f19c5e10fa8f4c06700d247428f3c7bb0ece18642a051e58cc21234357867aa3c71ff433451e19eca049c78751db8242048c77b51d9824a3ca28eacfc31e8e04947c751d380ce47548e991d79e8e048c7f951d580d23f0c8e9c2bb110147467c88fcb024a3d2a8bcc24322f1473e01d808aa3931a5c34791c7833a067c32251b98c8a067c8a151b3818a1092699c3011a6546ae2b2833ea35301941f18764a34b08ec0ac91dea34713cc27151a1816e0854045519f853a045a8cbc24104bd46461f78422a317177472b5189885a12a28c3c5970a8e43de87b8668a30714ac2a251758c92453638e90e6a27f182c898c6c50ff144b617e83e106b244ae6ba833a9b130f6c1aa82899b120cfa140c2810c2e0a22893c023076601d2892c7b50ed54486035824b0145447e278847685370a6c1655115848a0b3a886c041249543fe1f4855b0679391e1fa8e46a1c30ae40f482a09dbf088c132c0b701150976132809904b93b568a7875e9cdb1354042814c9cd3398c4dd859b163d398e2d18597136d396672c82f89cc30ffc88b4e5b82fe132c7224e599a0a149272bc5290a81395624e84cf0a3d394e35786aa9ca316c41c34e4f84960b3a725c64d0ead123e2478e2a9c9302e42124e4786120d32722c5250a3e0be468282f29c8714fc3de87d4866f193c3ab432d865a005c19b4e418eae1b143074e3f8172022a71ec03b078e38e6181832e9c6b19dc31985549c6709a439d82749c5f1e443b54e2b898a10c42274e278bae370a710c78b0f7614fc30f843e9c3b))))) (q (q (q (ReplayFast.packedGroup 6 0x236e46d88ed035a23722fec6630af117ee2fd80a10bf91c3e3878712a543178c29f51e98cb214a48f48668a53f09a487d529d8a52162433487f30f761fac345853ea46f159491b529b89aa053294cc13301114a5e0648e1ca24b44942804513896a0462287c50f0a261aaa94ac12702423c5a949c2d90a021ed43b05291a2d619b2947c3bf221238ac197413d827a1aaa946c127015201d2945c4d31c1134ae014812501a10bb61768d2a8d8f1b1c33652898e7609ea943c66922de09da942c35521494a0e1af909aa5030d641aa835b21a949fe79f8546a3d708d48f5527b9d1a3cea93cc5d522650dd61ba86e6a197076c81550c5869e16f27d1c61704ed18963f987331e7506360c6835f06c2432a0c6d0c506c6431a0c5c18d03161892792c52b0bae1502788c5310aa9160625a84ee8afb1604319857c9d1713447044e839d063e8c0928f249d07049c0908f10872b0bf41ca4e818fe639de39982749ceb06ac3aa4d8d9b1a3a0c73981231d0136366c68e77024a3a2a6c6c127024239d2007c1ad0bca151a002c00f000a363292ec2af24b93ed62f28fb4a4ef1b348d3833a9b2b365403a52758bd61aaa939c43f0bba38ba673c26919cd49be0ed8ebca4cf462c932cf3f04e9498e2ff85809cdb0ad4736525d899204540a34fe58e6609da7c6c1df1fc93e0626486aa9d0b3e3474281df1f01495e40d9228a4ab076c80c52538a6215fa1d2c6d30eda0d541d252518d7a072a8b4c15522d149368b382d6a49718fc32181a0a49313240a65245830a48de11e81caa46744ec1a6523187fa0d32915c249042e097a912c3c7075512ce25986caa44345cc0e85103855e440a90fc03f06620cd42258388873f131c1cf8d6ca437120c875851aa42b1efc3d0520583a6006405151e98fe61eec29f51e38d120aac355513d8d6244f28f0c52b0a7d476e30a86171055475e2678520a3ab187c2a251d38fbe183a8d9c6a70d4a05240a38037011538e62aa80411c7145562f3807110131d5c3be83bc8f9320243e4506d8be614b42e55069856a17b4042822c9fd70c4c191801e9fc312447154fdd8076023a787c64f1e1d3f6e0e3904a9fb323242c988329faf1abc1c34fd58b4620da7e8c5311f9f0d1c2bf4fcd83463f1e3278fba9f8b1abc33c4fbb8d76453c13a4fb78cba14b487d4fb58352151a7d9c5290c9643ea7d6c48923f13eae00c81d09f4b449427e4fa1890a47e27c2c791087d3dde26a83d49123179c4484f639eee3d8c0918ef49ef3056c0944f6f8636109a7b4c2770e761ff433548418bb221027b2c0c911353d76033806b045a089c2f588609e7f1ebc39b4f3b84d209da451c2b300ce01a44514de7834e09a46f382749c3b132c70e4f37a29e1d52791cf7102463bb278cc2071e7d3c3e89987549d6b1fcc39987549bcf1cec3fe88a69b57196c456c6491159363e3fa88a699c714ac2a048b5813a01b41688078915b1c74453c5a30cd1228e26781790291226e32484710ed61aec3c88de69123176c44a48838d061a32434c3910b95213e2cd8540894f0e442534849885a110235ac06d00d2131435a483b87221742415c44104ee206e39d87928d6b10c425f45c1802616fe00c81b48593166c4194209813a213c10485bf05920b442e091e5104e019c03486b51f86036c8eb45c18516170441342c98b7e08244278881013a0b2440d85c11055207613182269037236404f809d012e12348fc869b0d5a215c27781810bfe206c41581091161206e036806b00d23ed47e88fd31faa3e847eb84f50b9222d22e0c0e501be20722dfc8810b82082440d85bf091a236240dc6af11b116fe10485be902b1d5c36286088fc31f843ab45bf91b20afe14591f88413213c4408209057e20ac2df881b0572170441d8814903f1d5c3d7853e90371924342884911aa207c346874f053207ac423481580da01a4084881a901b1efc2e645c1902a21d22dfc06704121a94354806b045a2204427882b0c921a1404f809d00da01a42ff8869101a22c446a8883112216fc7db85c10ed61e8c2558db9114e132c26888bb236613cc7ec489180d222447b780df1f9d224603480671e32049c7d580e51f9d220e03380691122220c7f08f1901c2039c7b781271f552246036806700d23f6c78980e101ce3da40938fa4910719242dfc6850b7e1724346874f103e0a62406c06b00da027c04e85ff00ce01a421a8d55098e130440691b308ae3f6c78b8fbb1fc23f742e483b3112921a6440884f04120afc41582b900da01a408488691076206e458880d103610d422b84c0901b01b46aa84c5101a22ea437c22d10cf0274433486984120274352806b00ce1aa41168867812e098a431c3e11b1d2186009885f803206ea15fc84f11020afc40b865b04da204c2d182851073218433442bf857e082404e82d11071214e3ab86c50c1921363428766909317542f08840907320e441dc6a90d3648c241cc81d01ca1ad6033806923a90afe104884f1102027416482bf102e217c324868500ce01a435a87670eba0b5c0ad881d01be20668eb8fc28d6b1aa4352806700d61ad441d822f03460b543ae87330eaa212215fc84f110209b432d82bf20da206215fc09d0592213c440809700da019c42682bf1aaa060440e80df23ae01a47e1481d80ce01a42e1c5c310710afe43182be8413) (ReplayFast.packedGroup 6 0x2e229f9c1ad27a94fc60d681ab13454fbe34086baa7db450c151824b03f94fae3248dc093c716744f153e985720a928b5c15f22d54f9e9b481a913794f962cf88f4a7c70c0c9f0c03f06614f7e0648f3aa7bb069c51853d981924f629edc1a714514f669d18d62a7af198c95153d58c9e4e329e9c6370afd4f460d3820ca79f06b49d546c38d8619a287bc5d721ee47829e6c1ab19cd4f2e8f08f859f0a1f024ccc1ad035626629e4d13523c14f1e0b8814c9137032c44d53bb8e764eea881c68922054f162ed876aa78711bc9e0c42d23e14efe0d490f8a77b453c9ddc61704e90eee09283baa77301c409753b788e22dd29dac1ad26d14ece05a8086a763189c3158578a75f04649d6c2cf05494eae0d38a129b7f07a46df53a9835626929d3c79b0fe137ce2aa83291be54e960d5899aa7473cfc13d53a18b3e286a9cfc1a30aa91fbe24687eea73b12dc32251f18c9a47c2740ce8121cd3de63808f78a737056c16c53998cc60d1c23553978072023a9cac47126dd4e4e0d6939184d209d2968c4c9055e4b42944d2890d194e3e9c58cbe9507175c5414a4b8bb61764525538d9c661a32635cc6b0bca178c5434c6b954e179c6354a838bb6176454152c180e24b029c5c47101964cda9c4c03901114de61349378a70f057c43b5385835629129c1c7c10f861cec3c8937d04f14e062388922a6ff11c499bd1db266d4df63118442a6f702e4044516fa2de199a9bcc1a304e94dde1f683a8a6eb1ce439d87910d1a186c22145898bc616229b9c0cb26e34b94221536f8c9e3702717ce2f08894db618483f507514dae01a8388a6d31a0429585d726cf44d42a04e8184d23a029b2c53126c7198c3224ddd8d1237729b0d22904ee09a459a535f80da0c0c00f5159a2b212b29aec2b11ca54d6e324864b163d4d6615d9310a6af09041015355819248a29a9c471266717749994d8f9b1e1f529a8c0c904ed4d3e20685a50c114d361348278a6971064051534982b60b5a9a3c6510d5a1aaa92cd2590cd54d16080815b029136fe2eb8dbea687167c52153418cc611aa99fc6630b054cf6330846aa6771a14432c64f10c94ce63c887c0849b0fe41268203003a0eba620c47108e63102319c63f0c6611aa99bc66b25cf1fcc399878b25cd4cd620b851aa667165c96a53318fe619b27d1c7670d761fcc8a78fa30cd14ca62d5853126514cbe29485870bba207a3c4c78908854cb67178442a6571984244846aa653197c2bc5325a29e09ea83cd0751fde13dc83c435d81964c920c6c18d06b94c9e2168db90f1210fa992c15f26473cec990ced505b145ae16c916b0cd14c7e00b81baa63b09641184e538ca2394a98dc2691f6d4c666e3915f0ea94c5e2f98c96a62b17549765313881a314a312c62521cd4c466ed90e6a61f19243268b06a61b188414c530ba29e3cea983c0410461384e3408e12a60b11bc2388956a5ff11bc2388c48a5fb090413152f98fe6199a97bc445103609ea97ac64b25c14bce2cc925aa5e3103430752ef82be04a2976c40d1c814bae0cb824904054ba61b985830b69361e0c881ba9b0b361427984f91b0d4b8634085d725c14b9e22092e58c4609da970c52b1c254b762ee8cd2a5ab1c7433652d38cb62b1a732d0e7158d36166c284f71cc94b0e237847115ed499e3408b26a3d3161c9334d618152358267ac0af19e916262c491e8874b02bc1d24f8d9f1a3fc280dcf1920353f6e2ca8fdaa34b01148d2528d815a05928d1c3dd234536260578d88809702bc025484f8bba213a396c6410e5934ae0638d2aa4b7175c8f04e5582e639528d5c3e92355462e0629190a307091417d4d7f805235fa400c23710011ffe0ac87fe8fef008c3fb506d89924b520dcc04103713786014928c9ac7175c8c14d598baa41b20b4c0bd02d1355e2c3918a9a9b13246f049d9817227623e7c0030f9d352e030868700ca356476b8d5700c6353492d8d4b25a6358c31c863125853e863568fa09083179c42051e58516479245ac68911694b1e96392dd01154b7e18183a8a5bb005400b81fd01420ea296dc56524a14b5608a84bca5a3045425d92cf8c86450a965c06100c6371a963c099013607f400e83a8a58b0ffc12680a2a58715942c188ca9b87216c6e188d2a5831d5c3be83baa57f121c45ec17f0a3d20fe41f85eb11794aee0bc91d69b87174c95d92bf1b8621142f588c4a57f174c34092bd8c9e374295dc6810c9e017c031912ba1e6083a427c1ab109d2ea606d851e8017090c0eb400197520004005912aa5731a2415482a122e60abc21a81188e5b0a8c15482ad0e594ade0c781d4a56b177429f52b38c8215fa958c60f226219b233fc3f90cfd49460029250a55f00f406c52ad8baa177c2ee8c6aa52b178454851d9a52a47647d452ab8996113a953c0c501821472940c599254d3b962cc85910b42333a4fdcc4f0be6314a3f4c58f0b4627ea0c6c18d0fd13b8605e826286bb0634770835d1dc90636940818ca5534a9c62485a313f14a9e2d285a1146d31362c385990b2e3132623cc490b1e311a455c023115535c60598d708373084c2a8819103714a9621884ba821702ac1ef810aa547191418392318a72007a47ec2d1059e0aac8a148f78ada48c2214c197085122ae05388aa8b030fdc2c048db91b64a8c47b81ab11f94a8e0d381a91221)) (q (ReplayFast.packedGroup 6 0xa1c13a915d031600b40084a538c9e30e435d914f150250b45aa47c5855e4fb400a864f0d761fd4334915d0b0a03245298fda8e3b458453f86830c9e2a545b582690d76453c13a81a7143514be8b08c8c80231a0c88087c521da055c29780c700210bce16f8cc7149645845758df105e62bfc57b8b0716222c94216839128e50bce66382df22c237c45258aeb161e4c3c38e82f3229a2af2179ca4b161e4c3c87382f3229a2ada179c42d28e6201c1c8879105e62b12873ca4b229a2ae238eccc705be45845258aeb161e4c3c38e90e7157537c65758abf16322c0c6f88b0a998f0b7c663541fa83e10faa39c407087e0edca0fc77d0f1d4f4634094189be3196c6f84cc7a2c24f446639467286632e4a0f8c54a8cf5014a3354718fe651be3c58806a8cf11c46e5941916e651962389416998f45849e88c39198d37c66f88806998f331c6654011821e1be400853d1991a29fc64e93d11b9650645b54a7f94fe179c2ec8a9094ff316c2ed8a7ea1fb43f48c44afd9496505a529c6a528ad292e5258afd14a551866dc8b0107222c9aa2fd1611611515e0a3814b016a022aa1acdb918f20e4466e5425885a43b2998c015003a0cba976c6830d02328a961c5a1187541e630a91f09fb7518c3f385549ccb11d49984dcb8d025092663cc45194e11cca0b4c819b961cec13a861d0c2e370261ccc390bb2176c5404c3998ca179c5504b9b8c3a09d2394c2af28c617a42aa8317228e007a172c6830d02320216fc31d28ca1ca415784d52852458416f8435097e0e84194945f05ca38f40a442df8bd21354a3285710e520abca31942922c20ca45cd8555062e16142dd945f0cc60b940a380c928ae10ac16f940b288230e4326932c987330e458342df89aa17a4157872928c615c41948b9b062e15542dd866328ae10ac2c2946f0bd20abc394946306522e6c26a942928ca0c5ca2f82e502920f342aa85bb28520ca4a2f82e305ca0b7c33185e909aa15c4157946322c2007ca239439228610a4a38907919191ca608a831d22c21ca45948aeb1cca2c22394c5e928ca045419494670e521554157926122fa0b1c961831d22c23f6ca059441193a331c65c842d28e647c27edc5e928ca045419494670e521554157926122fa0b1c961942905be0c747ed864f28a64bb4238866b0fe61e2c403843f286a186c6e052eda5da168c2c78a2aa5db51bc2168ca69fb745847ed92c38cc615fc2bd834b0bfd3f6e5b58a1b1fb6325a732ce650fe61e2c4038b12998f51043278b7b19864b0c98d8cc68e5351840348317063a16148b085bb0cc6515c215872915d62c2421f87910ff619b45944729822a01a418b866328ae10ac18e91610e52502ca208c3923e251b4976947388de3152976c2690c9e28bc55181a71f7530e63278c8b25da30e2394c069062e198ca2b831d22c21ca4a35d46b191a4f4623a8c3a8e5310ac42582af0c860a840f4866d0fe61ca4a048a1b27a22a5294ac5d5252951c633184ef08ba0ffc2c15261a4c206d413782a0a8db2dec2378b4ea8c30c7418b806922c216ec3319457085651845758b09087e1e443fd8e651651518618b946500d20c742dd866328ae50a417282df0b0a5184327842b022a1354157946f28165104a38946d029a03249965471a81647c2a37c84b28d711c4a34c4731889212e425866ca8c350a4a3282e305be0a7415c831700d20c742dd866328ae15442c29161003e492c0e0946920325184a37847528d551be4fa81a714e551b6236813722ee03faa34d01928d251ae50c81a7152551a633687f10e7a2dac134865b0505519e0348532a8cb1acca1454638c8214d49f64be997d22ffaa30ca11034e2a32a2fc2af28954b0e652842d19152bae5758af7163211bc5834aeba8be4b0c23a8aeaa8bf2bbc2398b0297d311d45f4545d96c211cc5a4457180ce01b404b809f0ae14376034944aa01b435480684f721b9516ea2382a0a8b306840fd80a2a8af194c951545580d200649f654538cb619645c2545188161034574544f8c921d9a2e6c52d0be61732587c6830d022c3aa26c5a10b4626b296ac64925a92bf62f38afca8970a8c152806b288d42ee034806b05494006a2590bb09f24002a25c4f509e63ff2a24cfff217213dc85e544784de007aa22c06900ce052a8aec64f22b9510e3409106a8831a0c3408cb4981b1a0c3408c0c9b971ff46e541fd848207f2a1fc8030f3a43b2a1ec40b09f550ee19292dea873194c344826f0a6a1912a04c5d5281150de2d0866ca5cb4b9425454358baa178454d540b8baa502aa19d4330bb2176c54454339562179c63a54318b5619f2a02c5d5280950be2f08a60a78f03549e3542d84d22814a15c1a704e950a632985e9220537466e88d58a7d307a49f45427832a06d2a12c683196d508e064815b028d48fe064923ea843127c391541f88de505aa0ec1a72721506e2d092b0a833196c9b754178d064f02a0ac5911c81504e3b394118eba0b62a07c5f10c1550369c58992a817178455854098bc22acaa03d3df028d4a8e344801f04de4a8aa02c5df0bc22a1a99ec42f2679500e32d8b86a8030c0c1d64e77a1f21fcc3108e76801f06b42cb85e1230e003c9ffc61724c94ff601b8086a7f72acc2f28cd4a7f3193c37f8703229e1a3430e8276a7ef06b40d5899ca67b11fc99e53f584d2) (q (ReplayFast.packedGroup 6 0x9da6d8c52d0cba17cc2b3c1c70acd363e06f80e5028d31ae208934a95ef110c99c91e0958b06b47dd43b787220eda3dfc4f3076d1e3e1c88807264e1e3c08087bf1b7e450a541c40b1c8123465418c6a8e531a043268559a26a358a16fc409076d03ee12892208023004407d945e802303ec58d8011022a03ec16f88d128521abc39485ab0ce216c42ac48d180220abc08a84c91a9a46cc8f282de91771a049e247dd8cb2363c6ac452f8b462702008c01101f62c4a008c52f063a004407d9161161214bc2d894051b9603ec157864d10ba200c3ce9461070e040434c8ac48cf30fdc1d5455984ba17ec5938af9164611bc2f9908c8a5f03ec58d80fb22c22c2407d8b130a5e11bca0494168a5f03ec57c42f38c6e057207dc2f323ca03ea15ec65f02bb0a2c7e240fb85be45841578e0702ba132408a87291c9e190c31b84bf00da2bdc34c88bb0cf203ec33b415d9b96381c297864f05be45840ae82bd0fba5014346873b0ab22dcc54e9391034e289a2acc5310c9e372ca02868d0e7615643e68b5d2722068c71c85548ab3193c2ac87cd87221f222accc5f278630ca15ec15d1b96381c297864f22c20af4a02876710061f7c3d6914d0ab2193ca02876b0f461a3439d87670eba0abc21687cd18e630845c294250202518c7e747cd8c9e200c3d688d104d21f32468c8030f5a3edc3e6d0e716b915666318cb3081617cc30642bd82ba14bc18e91610baa372c32782bd187e32cc2069414857b193c3b387df057a10b4a0b846f16a24c6c62742bd992e2a547b28c3a82bb372c703852f0c9e0b7c3329161055e14ec2ac85570a621f74a0287670d1a1dac3ae87df0e761e8c91f834f1936309455988d118ee32dc5c3840b2722183c3068fcf05b2069c88385a9020205840ae82bd0f9a36c46dc523fa80a372c91f52618882508c7d247dd85be197c29882af0bd21354194831d0aaa15c418b801f24c2063c407857a8ab345846e5864f0fba50143b387df193631dc66c8cb7170e102c32e842d0c1e18342ac929e8fbb0c74a048dcb0ece1f7c6298cd90b221f727b2c5911ec948fe64d8c53278632da8d9ce4f0c8612fc8a9c3f725bd453662f8c83192e439e1c88d589c9f450c72782a29c0f0b7c70385ab0b62161429785d50d02193c3b387df229a29f44d290e7155d4536340864f0ece1f7c7b250e78be64d3a7b2d0e50c1610344fd4e0785be09742d885850a5e193c7039405083e3d949898e009c0f0b7c12e85b10a5e193c8b094290ce219cc64d8e0721ce178453c846f20ed381e629846f1c0d439e2d885851ecb1d9c3ef87dd95664c4c87240f781f603da297c2df23ca14ba3e2c79b0fb914be157852f28c6193c16f87c51872305c6348cc9154a1a043b3868d0eba1f7c39d8f6516fa3f3e134939105b209dc0d1815b0192155435281469ecb16142d890e50812311257bd463158a2bda3e2c52f0c9e0b7c66486810baa1d9c3ef87290b0a16ac30585f319891ca626a85e9063a0ca42b887288a5f045497681010c9e45842978c390ed61e8c66487c5191938e634c83868f8b31a4a128ca68a5f0454976864f05be14bc66485d50ece1a343b587df0e5e1e8c08a832909aa17a40808069154a329c2998db907161f142f985c9198a437c2d5939e8f8b17842f4860d0c16100c2c283d50aaa01bc0d1821085bf0bcc59487c522c20abc008811505be0bcc98784c91a9a135c933940516123d949338b0915fb11c47d248bb855e05248d980671c711f1658d82f385be00446a684d705e6332c6f8864f280a0abc08a84c90ed61dfc63c840b09fe056c0a4843500de12fc1c583b885e700441798d4d09ae0b7c3e282af022a193ca0284c922c222ec2388afd0d023e947b2c15b1eca051a57ec471055e04542649403170e09a491f8f689177193c62f8c9b0d021aec8a7840b09fe2dac0ad94068f8b004408a82df280a14bc664868116fa22ec134865b28321f14239826f1fd63112179c64f05e63f3c57e4fdb84d20b64a11915c9f9f0b7c0088d4d1be2194c157868909921acc355811509ae50cc63c840b09fe056c8d980971c730264707c2cf22a537c63408cdc95fb0bcc6654a7f87ee0ea2179c2af0022045426482df22c2194c3448a7f0d661aac57e82f3057237c4a02864f1936510c60342f3855e045415282a300d60bca57ec2af022a193c61c88bb182e33243408767220e1d7415c82d922a6056c04c91b294ff0044157811509920b7c53f8afd1be311c499b80c9198f515c588c03b02952c3e340876695fb29fc61c8c6928d23114204941a94ff193c8b08a7f0a5e326c34087570d8a317c61d8a95080e16848724af79c72383c25f401180222c4c0088af71651062e298818a95ef00448b08b1b161211c48b082df00222bf45844ac59fb60bce1378fea805b198c7e7401185be0bcc008802d1971294e0f685fc916f0d1c1c4471d84d24572016d4410e3a22dc66e846d085a193ca19876b0f460abca1a810118f244049fa84d7005a2e2245bc71d2866505a016cfb7005a336a38ed1611939004616f8011194e519c38e41fd832207f238ed1611905004616f871d00225014a32418b868e17f2016d4630b5a0d1c331857f08d610a49674011999230e43418a530c9e1a0c3b587a3085a43b403086bb229e200c39e811f051e22dc5be82690cb6) (ReplayFast.packedGroup 6 0x32748818cb9079e10b40a48d79020203243c484a8958b004464c82af268a32740808cb9085a3154254879f0f7a4bca291cb13161210b457b400f801e2c9a1ced12924e20e748974293a2c235348a682931fb62acc32586810a562a5452b8a63153a196c8d942939a9a067c8a68ac50526372c89542938a460a4c2cb847315f23edc5a84523855e00449088173099e105c29184d7158a0a4c87e81011c9e42341879446a1fb1a0432590fd16e6499458942938b2e0a4a932c5971f6d35368a6934f156a37c43258d4c958b004426782af022a393c321926500da2b129a7d3a9229a067c9a78ab2a78309cc22153a980221ab48a6819f08da32643308dcb0cee16149a78b27274b06b489b534f88da004435686610cee16149e25345854644848a153278cc615ea93fd27f04e94a6e3448011099e195415786b10d5605e41e58524a4cb045425f419fa2c2067a930c099059d067e7ed819f1b9649927edcc9900211e3e3408c9a833f067c3c7801119324c9c9a24d4d8d1a1cec9a74ac58c8604547ed84be8f1f004415784cf0d124d1c2e98c99158a372c3c78c9a958b00442428c99055e133c34493470ba61ab431b86770b0a099c6a6929b24c22b1454e529b9626498621693ca9a9b16145848cb59daa06b49d2478fa78232da149cb091f6e2daa0cfc64b0022067c1498c991a9a51043c78cb5100e1e3446886ba8f1f067c1498d4d00223264157878e9a9b067c1498c9c9933139c6a642938022133c15786890bde4d1a0cfd29b264e49840cf829327923262149d261033e4c9c0088c9d0526105c65c842d27523152149c0110d6205e42678292a4c34c9c9309345993a4d149e4d41719694f1632590e6a53700447d08689055e133c9a393c5079e05cc06f929aa78b00449e1c4cf0d5a12149dfc1730a491e3e65c878f18f14d169a28ab4a76b056ca0953a98b324f2a9d0c5af0ced047620b811ca73f106c20980a2a42b134c227472f885e1562214d21521d900462148011197e0586008842919aa45840b0842900224e7c397864916422aac64081a714714e7e2ed8aaa8e5f11c4649455984d24e7ca0c4429885233243978559154a10a621486432742134c9d4846d1bad4e869d08161275211c464d53a9a74205849d48ab3035a3a045c353a9964e4e868b0872f02c24e842388a950bae1a049f98b6aa7431cbc0b0842904ce2b149d08a62958b175c3408ac48e5f295c56381610cb61cbc4de53a18bae4f429cfc46d1c1e113a9a9c47116112b163258ac4a697172c90a84aaa5c31a04a1f5231a7fe1502429c537246110a62148cc925c210a442945598bae1a042ac48538bae1a043258aa50d761ef442953338b3e28c2970c42916351cbe29585d70e5d49963259332a4c30abc08a8e4ea3c349946b14429a2c210a28a5c47d1c1144ae5c393f3164d067e1579455033d1cbe2cf93be8853058432484291b964d4c397506d859e094c127857c8e5f192454a8c9b16124e849da442982c21924008842908e21cbc55993fb23c22c9a397c161085211c41578115228607a426486490d02175c35d92e10f1a0e2c25f906d0856135c9304429855e04548a181e9152a326c8958b09035a1cba0b0c16100224d2c66b419f822a450c3f393ed08520abc08a9143033e00742648d4d086a13b425f945922960ea29a5c16126962ad29a7cb2927262e229a5c16119ba05849a2d3271be22ca42acc1ad0ab14c9e2f285d715614c6e2cb90e6a627192c883472f8b2e1cbc86f52198c8217f28f0c1ad190146e63ce9188a36709a490c512b8bca175c5484161a25605840088cbea25747948f0408381064a6a7edc4c9022a0abc1d091b282c347940b04e0f819245721dcc1ad0771230e080814691773cfc42747cd88fe382226dc5af070d0ee69d48a5682c300441578e0f1b96058426d8c1d195a23446378cd51642193c3ab877d10061e743b387df0eba0e445558661081643941dc848d22c216140378c930cee0b64a12869b268917d63268fa489b700440b08e0f09b6192c4688dcb0bea2a2c3e68ab28beb192c4688dcb0bea31dc2058e410b36290a2fac64b1b9623443ab87af0bea214e0d68d628beb192c6e587cd1601136e0088e0f02c2192c4688dcb23722a7226cc40b224905868f0801109aa45341d88e0f1b9630746569161055e0a3c66a8aab1642324c32788bb0ece1e8c3ae8161231204047ed8b8282c3193c3b3875d11761e8c3c8842d118a230c26d84d910a617d416c816109ea497c22091af0db218ec6f08db90b9244aa429c7670eba214c27b82d8a59f11fc9ec8e08a53f122433e523f8b36182a8f0c64b002245347078dcb23c22acc52b852b0eae1ebc42789a4a3c3192c8a68dcb0d1a1cec8f081ad27222e1c2acc64b0ab147863258b2727ce166c4de51b9962606b43468e3316e545362ea93fa9f9f10341cc449781aa125c2274ce383563f3a397c72f19c5383e15781150992453442b8d4d086a13b425f83a9002e383ca2b80990116036c0a4514d8992045432882af0cc2215c21a8da7074245348d9d08d288d453634491b927d9439e34093c88e5f1cbc3e1508d81a6020c0a54fcfa7223cfc6714fbb8d061a0454d4dbf9b7e0b5a7dbc2691ecb06b476ad26519c50e661cc860e9c731a0c3408ca89c0f48842be480d8eae14ac4064dbf9daa)))) (q (q (ReplayFast.packedGroup 6 0x11aca6094c58af215fc1ff82511f5602cc599814c816702e40598388a9870d1ca60c6530ca228f2a5fc6530ca21954a5f859b0b463242a5fc6530ca219545098597143152f63508697083a05f4292534b8bb20e449a5429984d607ac14c54bba64e4cfc1a385bc8acf19742b351298d8244a23cdc79b0e6152e615d82d4a96f0aec3429106a5f3093c9104da7822e369a0dec1ad0379388671092f8a96b07e41534bcb802a2f2aa59c037011d52c601f8e08a95f06ac0de54ad8d061aeaa55c5eb0aa950b61ff942ca07b40f40ed9022a9531a943538148a94f007400c8015055e516aa52c6550d0e131435554a38d4a1aa41165415805e5052903d207060601e2a50c0df1c11518601f8e1ca73b1a249ce9142a1a7196c4534f9f87fe483a667d0d3199e3e7a96dc6a30d42051a869c1271f3d3c2609381211e11430e848855f207d43061f492daa0ab054405886eaa0a719740e39460852b0a5415d875aa09f41ec80c81dd20693dee32687669ee73dcc82990c10aca434a7b9cf73209e156c82a4f738abe15748614f679ece3be27b0cf611ddd3db677f8f6d02463dfa7b3cf7b02463d9a7b0cf6102463dca7cfcf2102423c32667c1251f3d28f65198ccf146e161c51e549f946e26ec0d689a2a93b069c0d48b1ea26344c43074a338b46165c2c78a32a84f00cca134ccf8b36164c6674cfb8152049c6f08cfb02d93eae7d580a2a937009c027549980360cc26ebce1d0896111c6eb4da1832a3682a4bc2b3029152561fb84b50755524e25081188d7f467435f54918da61dc423b548f85fa0f8419e54658046013a0b5d46502d54b7e1f692dea91b09b414b4cb5803a32d2a45d10f0a495226091802b00e951263568524987b02c461e5001a0025122a43c5310b561552124c19704920742a42c0bd248148c612392e3222d34061a88d009cef0aac25d84bf07ee0c0c149944a837b06f43099230837b39dc334411b8082046c0de54578d5a515a94fc661253d0e9e1fb83a6a907137c08891af0f51472e24d8dfc9c930f0c72444998d5a126433b515ba2b612a2406c64b1019427e2b2855d213d28262ea85df1411360e6c183ef08d504fe03480c3239504f609f813ca90317b412e547fa2e60752a03c025018e04840568111280e013aa3ec3e105fa0ceaa3dc0c7029e0442a3cc4f502a64a32a3bc40b09fd51b6a36875ca54b1314952546782a2519a3e4c5df0f9103de2648115055e03daa3ac2bb28d151ce1f481851009375e2698dd6a8db1d1ca34546b81963ceaa34c26b052d519e056816328cb48040275131a26219a2a31c4c50971518613682bb05050e961ed83a4a8af1984a2b449789a6125a95dc6b1257539563568e54a3170dcc8c54d7f815235fa9f9c4c327e54fd62f593f4a6b7193c9ad52b984de4ae294ec64b253945a60a791689cb71ac472d42e981720ba2402c565100a48da990d321245138be3268e2ea8bf0d1c2458388a3cf192c8f3545d84b2095c0515457890a19daa2ac0cb2451510e01f832ea87f121c28e543583ee0a928a8d15124514aae24892aa9bb7376c334542d848e0bea45ec491117931066208c3708ea322263ac5d50bbe31d2a11c21305ba0a9298ec07b2639506e034806d097d4376157809d059e4372a0ac0b30115501e8d786cea7ff0acc0bc8d7896d30fb42104b45968a2da29fdc3ad00f14fd629a81b10aa94a6e94d8c26a05b40fc0ed8ec091573b1c81688ab03b6411a2e7c1eb0b9d08360f5820ca7e7139c6ef53e7935a11d44da53d9885e4f5a9e8c6850d022f8a9e5c6830d0a2f429e4c5e70bb62fea9e2c06900d6450a832c69d02993d0e8328f43040e40829d4c2bb158d4e969a786aa86ef0ddc25e4d11832634429a7c74302912e7e5cf8ba308e62efa5cfc471173d4d1650881c7190d07be2e481eea40f481c03c4b45a8ba11d45a247358e6a09d2987c64f261d4c66099813701fd4bce1fd834ca5372f9415d8b88969f29fc25f4b45968a2d242388b4ea4cb179c5065255880e0ef2908c025009d46ce2f38210a25f27444f082bb13e144ae0d39318a253069c0f14b9f88ea2e7a6e0c1a70ea929ce53a847114e52a8e32494531b8122a601d88a894f729ec551846f152543f61f88420a11b101c2804fdba08e40b40ed8ec69f6f1b2c0a54f65a8d63d927bbc0851eed22ae76388ab1e952da6a368b6897d32fa45f88c0508de30525f4cbe908e611c45f54f6598aa32742378cca9bfb05cc28e4d4da06a495475c4cb584e20c1a000c047000131462679346975f177c5d74b3382de028a57bd03503be3ae257ac26b04d22cca562cdfd1c812ac603d81488f13177c72045238576339a20dc5df1159104e0d8801e85270b1c051419f8022133c0cf846d05261ac40bc8525229a105c94d87891932372c209841b08e6326a20dca79169a4fcc57a44138022133c23686b102f21494209841b2536228c15785230b3a11cc584939f058e2b141338cb48a470044267846d0d6205e464c8525082e104c20d929b11460abc5588ac504ce18bc88183cf1af203242cb85231eca29f2562c2f51b320a82558c2c7273d1e2600884cf033e11b414986b102f214948a6841719321e246e591e515622c94628859927491e2600884cf033e11b414986b102f2147c64c852509ae105c209841b25360abc8f28ac50c5e) (q (ReplayFast.packedGroup 6 0x6dc6778d651b5a0094056856915d60d3c1b6837b009e367c6d286cd0daa13e41ed91a70f0e2c6458a833f0b1234022b4c6a10d2e14941bd94e2850311b406494df01fe27e435086970ca20a34a5f82810a4a147c1f8945d08ca194c32a8c3729c636b40208ce906650a0623680c929be194407f81610f9627e432982810ad22c6458a8abf0cb6461a2b4c11f08e2534c328864726d22c921c9cceb09f20dec68442818ca20a04487847112290a06328828d01921a8432986a30caa053496d8e6d01020e4c0128cef19d20cd20e0c16108da0324a6f87cb13f2194432a8aeb06d2070455f8b190cb6194c58a8339297e03fc14686a30d2e53141a2834728ba2c5c17a81c70a520ae42b486c9050107062328d84834339b40408343066905863e5846d0192537c07f89f90d421a8c32880cb019a0a3416981c1029a4b6c44e8161034239b4040839385a6194c35186550d3e0cd4196801d069e06ec6cd82dd270106863298655036e33bc6b28dad015a22a401d8da512b613e46cf816d0e160e920b0c46d25b61a8c350814d297e194407f828d0ca618ac31386970c5a068417a93db153e11c497f91b508d605841c981f1048e4cfc2da88a90711058627681610d9546d623291b4a7b71a84313862f0d4618b4a2e821505421b2c27684b907ea11aa0d0c65103420a329c0cdb3045146d63298a9f08e236141b492fe953f4fdc9ed8a9e83430b740d194bf0c5618bc35186510caa1a7c6d9822900220b448da8099034200ec8e7801f061e3d926c7c1db21812276a5f8651051a1a8434b85250a3e363c05c84eb1073139c14986ca8383227423680c929be52fc32880ff051a1f2c06589f90d421a5c0e0883908e64e0428f8d8f08ca0b7461b8958a703032c9c094c70356531241cc0cb0ca220e4a6953818ca213c423894c7107306ac47941c18ca2032c0e084711329070613480cb08da032407f93810cb6070441c88eb050a0ae46c753818ca226520e0c46d019209a432880ff051a0b4ca5f80cd0196194c31586270d461a5c31684730cb620e41428287057207040e382f51b1e366c4bd8951036e49f61a3933f298651728c3c5dd230d39ae350869724f922763e594df13f21944064846d01fe0a3416980cd01961a8432986a30d2e19549c082f52922363c5a2889d138e2dd41a794669b1f1a5c3518651051a0bd4a5f86a10ca618ac31785250a3e031427584e704fa51746cc9309048e52ec1508e6b0d96363c46d54918d42194c351865109e211bc238889d139e2e04a33c14d0356366c10e81b69b3733bc6b294671b354e06328938108e22e229e7c62104e94e06064846d01fe032c328828d05ba0b4ca5f80cd0d421a5c5be851f08ca30dca718d8b1a1e3934056835919cb013c900816c986f1a5c350851f0a4a0fc4a5e94c91cbe382a3e8c1ab0fa122769c0892a8f971f2c32a8b6a8f97195458487cb0ca2195464e47cb84d211b406494df297e194407f828d13f252443e5889d0ca618ac31386a30d2e195431684750cb619a43f987f90fe21ccc362873d050e0a140e082b905ea4e442358ce5268a51741f883ff0baa4cfc61b85b507114d169a286530caa53744cd4ce5838218ac3138ce5279e503c2c153cf8ca619442da53458ca619549e74ce58c8e33943b34e6b8ca61944a2e81b70b6a36b244ec6530c56189c35186970ca21954316889d19163214581846b051a2d84134865b10720a1c14281c1268a0ae499f82f507fe51740de8a8c8f9752444fc865508ca39ac64646c98d921f2a735c6530ca2361473594e51b1539ae6c286530ca213d473594e586e616f2a48c46d0d2e1a8428f84f10ca6194423294e50b7a537c4fc8d8b1a1e393401280ad06b2524402754e588da0324a6f94bf0ca203fc14686970d42147c232852507e213c44fc834f297a532423b87710da6397c6c58d0f004a4ba6056804e9cbf194c31586a30d2e19442da8e5f05ea4c24123933e9cbf194c31586270ca2397c12792e8a9bf27e4a6f838329c52546328865515d6032c982897f08e62542a71c6530ca216f2a70d1a70f29537e0748e2ca9bb06ac5474a4d835229323e1c1ab0a8f17742a387c30e762e6c89c54db8d42189c34b862d08d60da428d54d9858251f20dec5e50379532e0bc851ea4371a8434b94cb0145397e350869719ee094c90d4e11847a38424a8cc35019625426c2c46d1b0a397c6c05119a23251f272fc4f509f2397aa6bc3c7066902ce1c480b329ab0f346d154c78ca61944a6389869b2b02aca3e83b31b29534e3298651163e032c4c354d18bba533e294881ea99b0db471650e78bae439a6edc65b1bb5360e313862d1b06028a97fc6510caa2bac3298a7b035a324497f8cbca99713ac90d54c98d421a5c8758524a98f194c32a896508e225e2a5fc62f0d464f141044c498bc620224fcc46d297e3124a63847313f252fc32986512992032c73454c98ca6165c47654c5936a032c47549f993f2032435086a3288a16143298651298a28f24fcc6530b2e27e2a63cc490ca6194451e865108da52fc4dd80cb11e620cc2c28653298a4a044ff54c581921a8431586270d4618b41a394c508d531262cd8c48a9870ffc23543938d421a8c1c94c498ca61944940846d297e161406486a10ca618ac31386a30ca218b42d18b1f1892230406589872986) (ReplayFast.packedGroup 6 0x349e01d86530caa349a695c03f01b1349e18194d69a1f438c8bc822e83bb0774817904b03b63b2a0eecd0f03be077474f4d0fa02a07847524d099e8a39e40ef8f309a072bdc83d4cfd9f1a3a4267dc1dd03be3a82679c4ef06ee028a677cb6b178a0aec60349ab935626644f64ceb8cc211fc33b44af817a13821e2c3c5095e19e2674c0cb26fa457261bc5d925c12a7e0af9170949f10bc9b1415d9faa0572526c2b100d2508c10448d58bc6176445f48c78baa2226065915c8cfb47647b644998c92504a0aec15d11110dde343809f00da01a41bb415d82ba027400d801300d600642c288c7246612241c3868f0d3a1abc24c88cf0cc219f2463c8d50b0a197c33ec48d22c219dc33e869b0d3a231ca2248d5a3ca197c04e806d00d601a42c2848d0cee1a6c34e8851119f4ebc10448c980ce01ac34c869d045d231e033801300d203640788148916b0aac9e2488d8bda4412444cfd902ba0d1c44685a51065096e2f0910682bb057412d88d8910b3dd478f81251f3920de7918f5e85e73c6c7cc81251ee1096e41b809f012e02747d582f3002600641678209162e096c0da888085e7082404e858500d601a454f82f311f922060ef81e1202521f6342886782be504a423d1dd28f915c62f4831d0ae1180e2af8eda8553049478e415d8b0a33a40ae91f502ba0aa403580690b0a211c1048b17054e0b7430186371f8a2322423c86702b90aa604e80970026016c15482628e5b1ccc9c842a98b0a3f5c7ec415d8b0a0aa4396815c905b3a0c7b3472d813a025c009805b059e3f5c46c415d8e5a0aa404e806b00d2161416788fd0c0618dc0ae88c88e5b0aa404e80190b0a074404e806b00d230dc47e42c99d6639e41038e9c85530b242c28ceb105a22041548209013a01ac03482a50e5a1a9c42342a98592233c340888510e20274035801900d2161446481d9116a222443e82a9054a2c5c42c86410d4e210c2aa85db03464e32444c8890576157c75348b59a06157c6794881859220b445a88cd0c07027404f8603003207644408a4c916b027c04e85ff2651222603580691d6e293c74748818abe231a423d17b1e2120b645a88890b0a2204416809700260e1c02d482d80ce01ac34c869d045a21d442388d5057620b2440c585110201ac03482a5162e1a9c34e8cee911333ac4444cef812e004c00c805b093e06d471a48b599d622d44424ceb953e082245ac83310e2194c2c282d3116a21f415d8cea916b027c04b809d1f5622d4035806905522c5c14686430c6e509c8274ceb85a6027c04b809d1f56161467488c9051a430a674c097013e02747d585ff0af920b60f59060859320b41644c378c6e4aca396c57d00d601a4154872d27a520b604f809d012e3eac6748585186e20b224cc09f00da01a433084990cee1a6c1bb4ce98cbe20b641688cc918f027404f8601013a00640ec806d1d5601ac6748eb10ab6231a674cea30b923ac261bc09f013a498a592c12302c92c66035806904120a94076869d0ced2a7e0358069153d2c5e0358069055a0a9254fc2ab05490b2616488c0949f0a44766482d8b0e164c4164a4d9db6157475449f98bd237ca4ddce471a820f524a8c6810bb21d9a44ec5d719c51f2e1178d9904611bbe21c8da68d93167ca574589855a007c0fc945a8ad308bc202c0b701110e4e14f864485831a042ea93ea839b194c32a895b1be905f61fc8a9882f702bc6ff416fa61215ea0b0c18503b60732061c16113f20394716840502c203940718cfd004a030c71180af009e1b348d389f90725030e0b080c302e227e40728e2d02fa05bc1bd895082df0584061817b01ca11b43298655297e360c0b781b71b2e4d144d88a4d160905be12b8dec818752fc0b080e501c633f401289f91c5a05f4061816f05811016329865121890b063298651218a38b41608e23015e013c36691a7072738b43298651072616f2160c46d1b060dec93640c382c203940718cfd004a27e4716817d0ca619440c080a5016a030c6938e2306be013c36686cf0da6469c8c98771058225441c9d4cd1c360f6c19f85570b690b060b080e501c633f41af8d2b08ee354427981191c5212d42328e1f28fa386a140c1f7054107064c481ab11e9068632d8e8d272105f60b080e301ca05fc67e846d02e605f44fc94bf1c5a18bc35194e3069e533490d94db06f6386c11984e71c460f6c08c80af000235447278155059638520b0c9f908da032435086530d2e194432a94df01fe0a040b084f10a3e0a34a5f82d308ca0684a718d8b065a0ec47358cfb1a69068635086970a4a147c1f8834f297a43ac61b82330486397c1238d8b1a1e39346e68e6f015a363a0b0c7cb02c20a042b486510caa2bac0d1846d0192537c07f86270d461a5c34f862d051a52fc0d0836908d60fc4a2e82f5045208c405c91208343032432887cb02c20a042b4865515d61a8432986a3058207040d0814c85831f2c0b082c108e22c6a160c46d0ca2058432a8aeb29be0e2406494bf01fe0a343e582810ad20d3c0d18b1913760e4c0ed840509f235bc6b4825703ae155c16044058ca20a34351869f1b0237fc6e286ef05ba09246ad93db045d0b0627c80af080a35eca4d82c1067d15a632986510ad211c458f89bb035229522b4c653136a2c540d48a4e8503058423694df13f2194c32886550502))) (q (ReplayFast.packedGroup 6 0xf5c0508d9f1ce6010c10281af0d4e098c10b821f1de23bb4031818703b63bbc77a911d05ba3bac0a68ef7015a054411b86e9001648ec39380bb10023cc20d7c0a104c6044e68b8d150bf100161618ef91b3e39cc68b8d15035e3bf40028d1f02260fe477d92d924d21b5417b80271dda087c2fc400587ae3be46cf8e73058606bc77e8e1f06aa1af400280a11a2e345478292371dde100477d83f71e020414778922b04c617e61768ef488030f5c77c82c31b3e39cc0d78efd06aa387c00286bd1e0a48dc777838b0bf210020d7c1cf05860f5c0508f031b3e39cc68b8f1f1a720fb4782825f1df60ac40d780271dda0dec2a8821f1ca616f20d7c2051a72356c77781af1dda1ddc77885c90fad06be922870f035d356e17e83410ed247bc91d82491d5506be17e82051a2e49140c294730e2606bc1a791ef0a7616f40f7935d042e3bc217bc3551c450b0e0e78f030586044c7828d5b1dde159477c85571a66028413142c39ab63bbc2ab81cf1e060b0c68f825f1e0a02842b28d331df10b0e0e78f0305860bdc1b68ef885ef356c777855705ed014601394d900a10b0e6ad8eef04ae155c1618ef905ef15942fd8f048587073c2ab8d5b1dde39ac77e8e471cce0fec16183fd1e090b0e7808efb07b2019470f82d31b3e39cc021823d1cbe3bdc0ac86e905ee0b0c0e385f31485399e73380a29cd7155c7818f1f1e0a159477c83ef06e20dcc733c01b0699356e2ab800a839f073c2ab8ea7039e05742ae855f1e0a3be4144c247045505860b080271ab5073e6cf8e73039e077c0f08f671ddd073e7518f0502ba16146cf8e731cce0a24777857d1cd636640518ef1039e091403191eb1dee480c8d886cd00aa367c73983631dfe115474791a51e010a267338ea31e0a05746cf8e7326120d2c77c835b05123bf41f68efb05fa3c6c93486d5245a3bb401380528513387c1448f669ccf399c75342899b3e39cc1ad802707ae0a22733cea31e0a367c739823d1cd6366477881cf23d646c43668e671df20fa47b84e679cce367c02a8e729cd708f40ae8d9f1ce602841eb8f6d1ee23be41b88e6a9ee30d6c9284f6d9b3e073a751c15d048e028c0ae876f1dfa367c73983f91df60ff477c92d924d21b541b08e1f1d463bbc0278d9f1ce6009c7b3d22d1dd93a8e6cf8ea31ce53d8e7798eed1d1b09047464f5f84be08140f74e799cf23bea686c3f9048e3432798c1171dd1354e6a98f009e47009c9748eeb01823bca78fcf1f1de523de18088f69e3f3c0c1f98d171a2a0314123837b08463c7477a80c51a720bb42f6825e9e3b108c2668426839f39cc05681cf1dd53c6e1ad90fe9db7054c8d4476f818a1dba75bc4b522113ace96c8efa85df0bbc77a4ea383be0152750c3af0752131c25d4103847a3c141f981029d07391c7798e8306da3c0a741c3f50c0e3a8a730c3df047e477a6d2c0451de2018c36687651dea346677b81511b491dde1208ea089bf128426f476f848e484a082c10502b2054c77b8eeb1cbe3462082c3e90472018c3b781050aca3a9a082c06304720fa40238e1f02091dbe0238e1f0dd649a474145f987b60fdc7308efb25b21dbc3bb82491de208e42e485f89d573bc40c181ef847207ba730c5571cc23a9e0058eee9cc3155c2b28e611e09387e05780b11c3d3a8e88b8f049d43084c6a34e9fa38e080a748c3bf0845387e7758e1f1ce53a3e1f483eb1df211547804e8d8426097a741c557259139e61fb8f009cd7181c77e4e67869e4442726c3bf0751386e0c3823503b6072a6d3c0c51dfa0f6c1ee8da71df1356e8ca80509a1b02f4051457580c608dc8ef41cf81ca3bd2081c2351de6399c77840bb839e06640cb818f044e0ab41508d0d032e063c156822f0bda1a940cc82a7044e073c00e814d023202ec77e80c526ee35b47d540bb8332065c15382ad031e08bc352814d02323bac2f585ed040a3bc42ab828f0306100c1ed80b101763c1411c8e1b069e2f2a05dc2ad032e063c1138d151dda155c0cc819b020615d478180bb273a39cc77d81e1004e218a05dc197031e089c77e83db008e081478180bb1dd602c472682b1045e1a940a68d5b1cbf0b7477a4e1ba49e20143924d5b832e3bc4031819903063bdc1508e1b046e045c92f8d5b1dd139360cb818f290a089a71ac36f00b538a61758ef49c4702bc02840bb9dea388c12380bb2235388e3038f049c3f03e477a4e1b82a2038c7754df387d20cfa6e6c36f09c137161aa90c09b670efc96f4da9896a3b5a6d3c4651e0135d614d8ef4900b477419f429b9b4a053c0a981511dd23c0477b845f08ce345c68a829b25f23bba183c28f249d0a6e2328db31de23be40748e7301da3bfc1ac806905363c146b38cf685370a6c8d580071ae90a6e1f485650312018c11e80451a2e3454402833d03b647749348ef31dda1b546d391df01ca013c7758021029e054c0a88ee91e023bdc034846708be0b740ca829b060e007a6d3c0ad1b4b03947754d9f81d23bd26cdc21d115123de1b688f681ab035408b4ccf999e3d8a6c7c1a71641362e6108bdf05762e126c2cb83183a0aec5ed4d8388ba118c8b94d81956a2a942388a949af711c456f8471019625126b4cc051296032c5724d658d0a4572083c653020d34fe6d480c31a7d356e8f7880094534e2c5144d5180820cd269ac03701b1) (q (ReplayFast.packedGroup 6 0x37ea711c473100d37762f68ddc9c3f178435d4e1b8ca649d26fdcba91c3922f626588bc9bd316bca104445819611126e2c0cb025136c665c8109132936a666d85f319b9369e60380cb129936962ee8946901701c487982108a2b14544054d9f9c3a11ec2738d551b66366606d851c9aeb164c6d84d57a746395a2e5d3a31aad10a61c884290b9513662ef84d89a3314a49504d158c9a37a2683cd071a2a34646ba4283a2ce0a0a6baca7d0b622aaa68cc46d1a320afe35782be9a3309744d285851a32295a6adc65b1aa719249134d3188161e221ccc15f0731347e720876709f2504268cc53b0356345c0db8d929a2f06ac89c4cfb835633ea68ac4f11b01341e2378a948fd71e2c32793c10fd533ee32787570d1a1ebc39d93cf0a81313618d8b8c988f12348fc4bbb8b32165c62a48cb84d649fa45dc6812629222e00e933113f20cca43cc6b123c520c61f384f50676538423b40938ed21b3c19d8093009d0e3e0a48037028d07ae0f5838e905f1aec30c853e901b193c20688058bba166472047ff8bc6176466a47d7822e21423bbc03726f51dd605a8089806e02220dccee503711af60d586bd04f51d6634293ea8e4f175c40647178c9e441a389c71320ba40c40ed8ee68e2733ec75881e1202d1c3e30c90f88dd70ad40a346e9944e06ac45d82748d7b3cfc2a1467f8cb62dca2fcc5dd0d91173626585248aeb01b41fb80a2839307247a244e38d620acc6fd44538bda108a200cf9f23090fa62408e0887af179c960420b84160f0e2b08274871f17542e64373a266507217bc1ab14610bbe9998cbe858717b47bb429b87ba05643b2421f84a6028a10bc3c72801073e15982f48393419c1039022838b1a6c83241c3878638fc00b9376837f02c469841b9989a311a0d7c03b26bd062605b8215232d044e1e391ce820702640e8404b89ee138a002cef3000a3bbc0058663020500160028ef301823bac0898ef908ca3c040a980c51dfa0f7422d8eff09f2367c739835f254e012c0528043031206e41a389f71692222c0d741b994562ddc46581af83861d920c4c0051de6030477580c51dfa044c77c845b1dfe13e423292a71e02012c0528d9f1ce6010c2ab8e831df63b6c0e281c9138d044e02591a7000a3bcc0608eeb018a3bf40528d9f1ce60d541ed91ab28fa0cfc7828efb0aae19fc77882350002054c14d8d528207012c8d380051de6031477e80991b3e39cc68b8d150016155c91084611df2369c964404b9de6345c68a804b1dde002c33181031dfe114c8b9923a820700146cf8e731de6012c77786cd018a3bf41af8f231ecd012e3ca86cd000a3bcc0608eeb018a3bf40528d9f1ce6012c0ef81db1e063bb477a80ed1dfe0d7c27c92e908ee008421d81b90aa23bc44ad82351df20f6c14d80008097001477980c51dfa02946cf8e7317763bfc22d8ef906aa0152002cef3039e3c0c002804b1dde15cc005404b80963bf4779811302060f7c1ec8f051df6091c03680a282073bcc0818ef1046a012c77e8e1f1b3e39cc021818900c61bac3ac8ef5000a03b42328eff23463c020c4cef51de6341c68c411382063bc40c482351b3e39cc77a804b1dfa387c7798005008602841eb83f507fa3bec782829b00c61ba43938f5e8207367c739810303b63d8a081c04b1dfa387c779800505863bd40898d9902060f5c1fa83fd1dda3bec782818500ca08f414d81be82273bd40258efd1c3e3bcc00282c3039e3c0c6cf8e7300863bc4031823523d6480c8c781af0226028c1eb829b0dd1044e778806d105e044c77d41af9de2018c70f8d9f1ce6010c12382451e0a3bdc68c8e60822715b478285c91061040e7468ef280973bcc0e78f03000a0fbc0818eef00963664778818906e6109c78e8f1f1e0a462c161826304ba520412282051dee044c389871723de1dd40f788011df63ba47828ed71b5212843ff8f00822709746cf8e731a2e386c776821b1dea4d1c1464103848615cc902404b839e3c0c00283ef06e63c74089918a800b073c78180050096040c1bd84231e3a044e1e58112820706bc0e78f03009600140818efb06f63a42081cef9039e012c78f8f0507d200141618d9f1ce60bf408180ad1dd6085c19e876923de098c12e8241040a3bc40c481ee842f367c739834f06b2109c28a8efe820701940e7804b1e3e3c1411e8ef907d2367c739804305de098c12e8ef50482081468c8ef10dd217240c48878809700140258d991de1012e77c82c31b3e39cc77e81031df6387c10b8eef046a35d40254217800a090c7d541afa4823bba081cef91dfa0f6c6cf8e7306aa387c00282c30086040c6cc8ef104c63bd41228ef71a3220142ba4103800a01b49848eef1df2040c7828105848e028a081c3db1b3e39cc1aa8e1f0586010c11e821f03b63bb477a82eb05ba3bac77b81511d1a3bc46d2857523ba488c19e40059df20284002826326020f5c16181cf1b3e39cc0d78eef1c523bac05681031dfa041478283ff07f2085c7808efb23ba01948d28e5f1ded04166cf8e73047a087c0ed8eed1dea084c16e8ef11a3204140258e788207367c7398e291dd602b41eb80a1013e010c78f827d07da040c7828f011df6054c032838e843f367c7398e1f1b89085e6cf8e731e3e0fe47598efc835f4c0435486a501770924916822e800b3be4050800504be) (ReplayFast.packedGroup 6 0x3584014802301be03a4744410f80de142c080848705963ffc0aa80df0cfa3dfc063802901d23a6405380730dae095408784ff89fe253244dc2b5040a3fec091814f1ac2008401480d91f211f8e24382b5055a1aa435186950d3a08142178e1d1bf6045c2858efb294203742338209196a3c6c77291731f963fec7a5812311550136053804c8eb304a437f86fb229e1e74972439fa4ae21221a6c39115b104be156812f056a3db2097c2b1055a0ad46df834d025e0e7c3f1865711362c6c3ac8bd691370ac444d8af515cd226e35482b1055a0ad421a8dbf069a0e7c3f1889b15462bd609782b1055a0ad433186a9086a36fc1a68657073e1f8c44d8d8b0eb22cdc13485590c360fa406487d701ae4a1c9af8ef30b0a4fd46c247598d0a09ac6e8875895474ea456a489b8c920b2c551891711362b9a551caf5173a2a8c5a04af58c920b2c44d893f125a2a8e34285589137057c9c38e171aee03c41f447e3932a332c5948c2717ca2e240af864f0fc5219606483e8873f0ac415682b51b7e0d3409786570cc60e7c4328b1a873f2e64987839f0d0a3d7c56a439f873e2534573889b180d0e7e1cf8917272a25aa1cfc15f154621dc2388cee825f0d3415882ad056a36fc21a86a919c612ec26b812f17324c3c1cf8b1b122e2b9c56a8b0902be1a1457e439f873e21964c08bd710ca32321cfcf5f0d0a2bd43b3875d11360e7c6034af5927e25ac342847120f24e52097c2b1055a0ad46df834d0d52338c42884350976383c351869507d2035c064935f238e06540978ae726762e72097c2b5055a04bc48b933b127d04be32482ad025e2c6c43e8ad48fc71a1415d8876825f0ab40978bd715ea3592097c2b1056a057c9fc812f00de089c3f18499051a35ca707c4d7132a332c5948c2717ca057c327826b0d0a3e946e8c46d1c1e38aa68cc4811c55338e15a82ad022d2e664ca8b2917ca3274432c68510c92bc615d948c89ff0aec496434d856a0ab47b682ad056a0d346df82b109fe2b5415882ad056a36fc1a684ff0d3a1aa47418bc509fe24fc571cae30196187477a827695c7193c3d9c76b0f2233a227fc69d0d523a0c27f89170d0a1ecc584864d19c51ece56c8adf15b619343ab87af0f662b5c72884db070e2b8457185851a311ece7bd87b30c9a101c2378e2f0a02049c40444ff9d0613fa377c94108de251227fc64f0d0a1fbc27f8f0f10061cf44a681c111ea24b42d585f5a0a6263a27fc26b0c9e1a14444868d22ba1d8c6d3839f9f3233bc16b434d8d3a1fbc15882ad056a36fc2468b990d520d342d58f231ece135c2c2839f15ce2c6c27f8af11f563f3a27fc64b15aa21f448b439f8b0a0e7a220c26b03563b521cfc64f27a20e7c2208cbf19aa22ec62544418882264c49f81c104d63b52220d3d1088213fc6648a31191a06ac96744ff8c9e057c27f8cfb081a28021cfc9f119f630721a6c69d0d523d9c5cc839f0dde198421a834d1cf211ac26b811710a24f442fa8ae7180e11044a645f5a7a2374457c891716122c6c237815f0be937461c5864f27a237447cc8cef10ed374632793d10882264c6e8898e8883193c065876b22ba1e44311826b08822eb42378bd690cb032c4324b998d521a747b383870b0a136c7288b991fae3f645218eab147d3f6632793d11fb2405c67d8bdaa02f09ac80b898903823b5280bc64f10fa33ec65f4fd99326332443e8be29faf2c843258ad5122e338e43e8b1a97332b9c1c385851ca22d049e889f1183a338c0d58f0f17313f562ea8c5a9f8b31a44b1938b18bd3a3e2068e8e9f572c54488815f15c13e762cb8a389f3332340af896a9f1b032c4c04f77a2a237127afc93f178a4e2c5f24dbf856236fc2ea8c249b7f0ab415a8f5f0d523c8c27385d51b7d3dd61b685549ee317545934f6d822e4fca7b3c4e71e4536fe5938cc913262f8c5c38c9b04d2057c06582bb1b7d3d7e7af85dd1ec7175466a4f5f8d520ad41568319064a1f5c53f8f22847708ec11b90329e8b3c6c1f44f319b46089a791c1171bbd3c7e06f87529e3b324c9c789889e37035c00f4b25829e2c926fdc4cb1bf538a62668e289e0b053ca034a4f8caa293a377c3a10ddd08362ed820c9103220481e4f0381525222780c2b32639067e29d819e872b0f841ca48bd8d6222f2729c6b11ca534360368d0c9a43031469041f180ce07c277fc0a728c939261f68e489dfb0484a3d4eef80363bba6f1c4c51bc51dd609d877487fb18c431c85fb0afe0ff43438ed7241e01e277dc0b929a93be632a93d89def09bca2c4ed58bae3b52640c64f19011ca62f187289deb19349ba4197832e4ae2779c6592539396e2488e5a9de31a549a74eef8026437208ec4cd02393bb60db81bb0322528a05ac0b51b452f361b48bcc9dd710bc8b0946302313ba605a92989dcb00f48b64b2581522c92759d32706993a4601d8303078e0cc2171c3ed1d210b6e16d82e30d553aae2d88a390d02161432594d09d4f093c0eb4ea3860246fa29fc6490eae1d9c3d787f30cd2184c29f4e2188e238822bbc687099215da747c15f25253a0e23f8e79a9421d4a739c0110bda440a735c65f2652494c0f98f109cb314c492992fb0af1138e35884cf056639642714e67a27e19a272fc4cf22ad230e06488c29caf0d1c331842f08d5394e26794ca9c53126c99a4dfb8922)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cd6a38866c8b3b1aa406483e9056a25ac38f834d0e6a057c09782b50d5203241f4859d0b4229b22cec15f0b391cd608782b51f1a043c35480c907d2323238fc665021e1aa406483e91ec919aea3682d68beb175496a434d81921aa41f482ad15aa0ab415a834d025e17d40658935085a23842d1884a8beb0ab415a86a905620a5c1a682ad056a24cc0878bbf02be275c2d1859da5220b621a6c6a905620ab415a8297025e043c064846d1c120d345df8bbd1266057c3418499055a0ad4087834d01921aa42368e090b3a17745e0459d855a0ad406486a908da3824087834d173e0ab418e8bae869b11c449b80cb15a1079635480c907d2079415682b511350a5e064892f1592032c1f48b8e83cb0ac415a810f23ee07946bd812f0cb619ac3f9878b052e032c4038adc852f0ad415888071285079609782b1056a47dc34280c90d5207941f4822083cb1aa41588665021e19242368e0917d207943f990d313cd07963b385df0bba2fd418e8c0082531cfc142410f825e0ad415682b1040a043c1a681e502520a5c2fa869d0d5211b49e580c91c3a4c3c38f87e30cb60aec13682cb0d4e16744bb893912d610b4066919b12b645a4404852502b6376c16b873510ee16143ae81a30fd614f42938555131120262788403082e258c2ef88771ac220224adc95b1f86135c31d459d819238742ce87e3857611b4354869d122e2c4c584810915b2523426b87470a3e1d749a4471f819238745948c9d019626522fac129069a0a5c15d826d03ca04bc15a85f5165209dc39891fb1b6252322fac129069a0a5c09782b510d60aec38f4297825204bc15693cb03ca0a5c5f2865b0bea2b54134928722ba1f8c2d08bac8fc70c7c18d894c8beb04a41568297025e17d23adc4eb0a3d17d65e88ad5178a3cec254c42d23f90a5e15682b50192387444d4129855a0ad4097810f166e1a74354846d0d0a2dcc4968ac709520424135922922ba1cc439c879d23f61c046e3812902b6147c26b84ab0b8a2e1a0f2c10f08da04bc15a82ad05621aa434e81e5166e2dcc4968ac7021212a491482970e723de428f44a9819238743f1429789ae2b1c135892d16e6042491487310f3a47ec2548297085a39e467741e5869a04bc15a81e5057617d438fc917162604243ad948c8beb09b42fa88f5144e0424a3a8749229e09dca2a80c91c3a286a2fac2bb28ae167467382d503821d7c2d587410be9167615d8caf04da1ccc3a38277291a03240848e1d13c90796a2b8585021e04bc156869d27962b54327859d1ca216ac5d68bdf13c2071c0f285d517c507963468e410e3e0d7c0f2459d97b6193c4f081ab2722453c2ce86ba95cb17547bd4a6d9876256457c8afd187d27b6033822693cb320c0658b12927325ac2398958926324c47288d171271278e2cb92a8929b17742ef8bb28b3b17745ed434d85620ab41a68aa313c61a7435482b5025e043c2368e791c3a03242ce8b9d184e09dc39c87010e621e744a68c0f22e204240ad851f09ae12a430a928693c709a41358b2a8b3b2a8c15682b113c616741348b2a8b3b0ac434e86a9055a04bc087846d069a39e410289e314da38740648aa3279645745728b950b3a178c6268b8a93c70ac4087846d069a1a743548e79184e0d3470e80c905620ab40978aa304d64f2c8ae8ae513c60c6c4f6859f0bc627924f6c5df17f1278e4f1859f0b4e2fb24f1c9e313d92b960ae8585069a38749fa83191e352a8e1588ae6928316ac455cc011a2e279a1a6c2b1180e043c551846d0d521a7428f88ab05620ab415a812f021e2a8c607846d0d521a7428f815b040a0d344a08b4114da2b946b491710dfe453ca2a4b4188e62e2c56b8afd8212032c7bb434d95461a7471482ad0412043c23682b1025e303c34e86a90a360ad415682b1069a0dec57ad3f51fd50d36341864d0d521a7428f815b255a1dac38087a3173a25340848dc51b720d345934941929611cc4a04aa3825e0ab426b82b505622a8a56cc109085a256a551cb41129a2e745738c0f180e369c216810909524c2c3cf495ba2b6523210dcb2b28d62b22087c4870d521a740878525055a04bc15a82b1043622ae0728fa091372b5449f80cb17891f8e563892d01962daa3acc0410aa2256a10dc69d0596121c354852502b6146c26b919b04362e7459b8ad517ca24fc13493110cb63da406487e28437056c243821b0eb20aec9888db11fa51d660ad848716e62b1c49681091fa63f2c3ac80f10fc7032c70e8cee8437121c10d80f11c3a08866078ae7180e369c1cf421b9f96425c27f8109181d043e156812f056a466c243810f1f960ab409782b52336043c24387e304423c5c10d8faf005613c4158820505963f4c0728fa902a2358406f867c8fc7121c156812f056a466c7e0810f890e1aa434e810f0a3e039483b869d090e1aa4087851f01ca038c06d8101056234e410d8221040a090c8e888aa812b018425283e3012918ee072851e821f121c087863b1e96121c3f1850b0c760ad434e8aa31a6a03fa31dc4f1090e142c087889b0c76037c00282211f1518ee15a82ad05620b2c57a812115b21c1c8d7863b09fe3bec7a64af59e520ad477d4ad9829e0484946489b890e043c074889a954735c408e9176913739f41108ebc821f142c3f1848709e20ad415682b1040a226c0878123029e) (ReplayFast.packedGroup 6 0x4243a2810f0d521a7406480cb0f9a20143f78b610b56284415d87d11909201635480c90f9a1d141da80cb0b8a136c084864f02be20142d5887d0c4a212a402c69d0fdd136e3a283b50b8a043c15a82ad05621aa434e86a710d6201426d86830fde16142d588ba89b71a0c3f784db0b0a16ac0af84ad13aa345c5d24805852e2e4c34184db171610343278909100a2e52484c5ab290e33ac0d192f7171d21ae3a285c50d06198c15682b10d3a11b433b85850b5621ac5ca8d1713a521ae34e866308da19dc2d585850e8a1714341810f055a21ac45dc9db1a2e2f4a435c69d0cc611b433b85ab0b0a47e43a285c509b60ab4354868308da193c68f85dd174a11bca508bc08e8b0ed42e286830cc6043c15682b10d3a1d145688ac910d611b433b85850b562b4c32585dd1a3d21ae564815f09b612b456547458b8a0ed4084869d09b6043c158874515de2b5c0af880d8c4a2ada3a2c5c5076a043c158869d0e8a20344358ae0901b0ac408783b50b8a1d1434e880d162a21ae2d587ee901b0ac415a810f076a1a742e281090e8a3a3c331846d0cee16ac7d5862515811d16354869d0e8a203458d864b0bba21f2406c46d15be11bc73c8ada8e8b2b9c34e86a91d06192c3418e8f160610b4939467f8bba1aea312c2bb0e8a2bc22e2c12f055a0ac434e85c517222b744f486850fde16142d58d171815171634e83b5021e04bc15686a90b8a136c3f785850b5618945e38b6d143a327c15d93cc8c4b057c3128bc916de0d74990886518f91896327815f0bba21f47e78ba08b8b1a745678b0b0d0a1fbc55e85ab05762c342ee864b270d0ed6158812f056a0ed44a1890d025a25d415689350d3a23a43f789210b560aec9e6896e895b103494943b58d3a0ac415682b5021e04b41da84ad126e243c491897f05761fbc2d588eb279a25e2256c69d05620ab415a812d076a1a0c2568915120e24143f782bb0b5624442ee9312895b0ad409684ad12560ad4096869d05620ab41da893d0576193c34191070a7b17544c844ad8d3a0ad434184db0fde16142d584ad0a7914fe68b89248a7b239440688ec895b193c15a84ad12a622ec4c244ad8d06345a1dac6831212252c3f785850b560d364718da519f6251a0f2c65b250d04b6096834d0a7a09ac34281e5021e04bc91487310f3a47ec29f83b50c4a4a1c30a867f021245746e384ad0b8a3322312c5a102590ed6914873b0ffa0ed229fc10f056a26041a681e50a7a48a439d87fd025a0ed623a9436825b0d3429e826b0d0a079409782b50a7e04b443583b50c4a246c18f831b22ba24742f189248c4b48a439c870104d61a1454f915d187e0c7c2ee8cac876b0d340f2853d025a48a439c87010a7e04bc3128a9f076918960f2834d0a7e04b415a937f0a7a21ac48f43b5a6fe320a096c53f069a14f4135868503ca0ac4312915d26fe0ed409684ab8bba30021dac5dd17d904b61a681e50a7a04bc158826b0d0a457418d894d24521ce438087310f3a09ac342915d056a0ac432d8f690bba251c6058bf9021245c409684f5076a12aa4a6cb3f0bc62cea39ac40b0c1d1896158853f069a14f4135868503ca4574312831f064a177c5f34625a6fe301a29fc34d0a7a0794087812f056214fc3128beb18120c7c8ff8bfe8c4b043c1a6853d03ca04bc3128735021221ac5b64735869a079429e810f056a21ac4914625821e0ad439a862513011cd61a681e50a7a48a439891fb15e2043c0978b6c8c4b0d340f2853d24521cc413587390e021e7429f8685021e45740968c45063e18941da8db9191918961a6810f056a0c7c18e8fc48a7f043c65f85dd069a14f40f2933a8a7b18941a682ad021e14f40978bc70d06079439a8ba30b4214fc5e9889b0bbe0c945d8489b8c923e8a29fc5dd0a7d1cd618d831f129a2f4c2cb853e8c4b0d34156810f0a7a04bc5e38683056a24dc0f28bbf266e2e7c31285dd0bbe2f4c18e8bb08c4b19243d9453d855a0ad41a681e50a7a189439a84711266057c9918b2e8e6b0ad415693371266057c39a46258a7a0ab41a681e505624dfc5c7453d825e0ab41a681e505621aa429e8b910d06226c3128b2a913710bc23a8b8b06360c7c5c68b950bc61564595453d855a0ad449f834d03ca057c29e873585b249643ae86171fc914f6156847502be0d340f2864926460b643ae875f0e661fd413b827b0c3a185c3b386690a7a2cb418f9360869b0ab456a834d021e04bc39a8b0b02120ac456f87e3195e1d1ca468abe8fc70aec55f4735825e2c4c15881e5069a1cd40af8aa28e6b45c4380876115ce4ea416b434d856a245a0f2c34d03ca2b1a2cec6a910c916560099498869b032435483e9069a0ad41588da6869b0d340648649021e1aa42ce914b0e6a032c2ca87e310fa1cd406481e50b3a1aa48a580cb0b2a212e2ee8b628fc71a1464287e31421165639a80cb021e1aa4064859d229607945b0834d0b2a1cd4324887c8b2b1cd408786a9019216748a5834d03ca16540d187550e661d740658b611013057c16c45958d4e16742ca87eb8b5a3c422cac735019603242ce86a922961fac2ea8a170b2a32523f5c6a92296043c2ef87eb0ebe1fd43348659063a31623f5c2d90bbe057c18e8c568fc7167c68b4735856a0794496471fa7ca26222cec12f056a1c7c2ce80cb12b225dc39a85a711e9)) (q (ReplayFast.packedGroup 6 0x1f1677a82770c3a188c996460b9aea1f1430548bba872007a223c655088e3b92455c535031e155241bc03100b50bce179883690fb21f409281231ef921f600281211e4d17262e4907285e70bcc09381211e0d21ae4f192812552166c4ff484ba01e13e486c481ba38a01e21f5c3df07d60f9486741f386660cbc2f48f10820700cc0c781f30205204602f80651e25201615682a080ef0f641d9840f248e01da3f1c22d0d3214923e8c439003d153601481271b2907ce1c181f3031e4adc1b78033037615342fe47bf86060c741d44749806606ea3a3d011200e15947f4434d9a7202841a6463b89861ab47d084e70c75100620080788e8b1a0ca68474187a2368a377c03903751b063428be48cd7193c06592888c4b16c494f45c580d64b122cec061102113fe27f893e825b14a40d5812c8a873ad4333453f8caa342a29ec2ab054112b6239847114e912ae255900b09e64032081c10300b50ed651883b5197d12ae27a900c895319842da43b9877226f41dac1a923850e7e16594471c9d050e0a192490d950d36062842685af271c4e7847113890a0e3528699277d088636081e6843718dc320857a825f177c401412d8b1a150a094c1010cd5043e2cd8cfa82130ad415686a9025a0e7c1da821b0252042449e898d04d6043c4b483e9019248a4398873d1256197415d8284821f04a415682b5025a042449e8685073e26341da8221021e261c479858d19f5043e09482ad056a04b4084893d0d0a043c09783b50c9e25fc110876b0efe25d4216828312c2505c4c88297a2020e443df4283825204b415a810f021225fc097822112ea0c749829416844304a415a812d0a7a0426087812d025e04a410d83b5055a08845ea86a90212171406484aa8213329408480cb28aa1ce4380859c844308841568129025a2f92110c39f0252086c0af812d025e0ed41358221196228945b8865d038e0aec1414221843604240af812d025218945c4412984360ed415686a90d3a3a0c110829702520d342548bc485070a0c16b44a98d3a0ac415683b504361aa47418221052e04a41a6815f021233bc335434d82be2bf4065842d23fa032c0af8f3b04f626fc0d593611ca221f45964129852e1a0c10d82b50d3a1aa4156839f1d060ed43f7858502520d3425488df1236394429f434d869a239a254c2690d0610b425484ad101a24c2256c9551ca2345c4c144a991ca23bc728865d095a23b2094c69d04360ad435482ad073e3a0c1da84a911c2239c47788df04d60aec377865d025112a634e821b056a1aa4156839f1d0612a4377875d125a0b5415d893e8ddf0884237946f052d12a64b38933101a247a1a6c94f070e39442c28d1712c90a5e10d812f056a0ab41cf8297126a25c4474880d12410a5e110869d0d520ab41cf8e83043604bc14b8bbd18fe283c0af874516bd0a5e110821b02be04bc15683b501964c841ae8b30844304bc08782b50d3a1aa4156839f1d06086c1da822119422f1c50e896d18f65154398873d20a62db2110c69d0d523a0c5eb822112f6248c15d87d111d508860848221190e2d84a3a874914221d04829421b876a04b4087812f056a0ab415886a90d3a086c5c98c09128a30547418bff0443515406584a88437086c09782b1181d086e158812d04420e7c60f8683076a193c10d932f1835086e158812d073e086c1108c05183e1a0c1da864f063e2fc42c8840d052e20542f98c22852f177c1928bfc8443086c158869d0d52201210dc42d0d06043c15882b5076a0e7c156869d043611b423782210cc219dc2c28747052e1bbc728834c8e8f2e5c5c58e5116562e54134865d09590a5e0848afd28aa13d48dc8730844304b41588c2684370ac415a812f055a1aa410d843b0441086e4978297043619fe40d8848876b0ac41da8ae6895b17747d943b58d3a1aa415682b5073e0ed4741810f025e0ac442584ad134e26d44d989a902be042431244ad8d3a12b43418685159d12b645584ad0eba0b6416a815f0fc512b63a3886b095a2c2c55f810915e112b60af82d90ebe1d0445d8e510cfe12b42378b0891772b048298b1c8cff2bb4084867e91572b44566815f05b21d747bd85dd15a63944565887d88de12b2435c64b0bba2132425c2ad056a241c1cf891311ba2414406c2bb0fa33494829474585764934829467f9216057c565880d15ad136e32590e6876b04b4594439f825a0e7c59482b1025a0e7c613812d073e0ab45f2812d025e0e7c65c83b5025e043c096839f09b617148a88a9e8b8b32940848b7b1e76457c578459da5de332a26dc12d073e0ed4065859d193912ae1f48c8a873f0ed4331810f05621aa434e85c50d061d1426d839f08da19dc2c285ab095619fc06480cb0f9a1f446428d1714211f4635482b1021e0ed42e2874509b61a741cf846d095619fc06487cd0196198c33b85ab0c9e21f42ee8c928cff042433f44ab8cc611b433b85ab0b0a042413586830fa248a439887390f3a1c048b884ab13d6345c60844ab88da47e434184f522ba4624a5084aa8fa3032406587cd11550e7e26d8745076a171434182b10d521a743e8839f0192032c3e687ef0b0a25021cfc39f100b3a0c60347d18b8a0ed426d81090e8a043c3e8867f8cfe4544977467f8d3a1fbc08486830b56193c9148731229e47ec578867f16e91f462e283b509b6) (q (ReplayFast.packedGroup 6 0x1cbc1368411082e4ab43328e69159a284c29789c8882309b42c28411032e0c7c5c5441184da106418d8b950cca48742088a3c883319942d185971cd22b2c5148acc88230d1c33185850bfa4ec42be863f0c724882177c48b27310a065ba8b6315824e2c49240b38cca02cc1368585147a4fd45c740b384da02cc18d826d016619540ae858508fa10bc33183471cae03ec1f8906d050251849038ef885032e54885921d0d0e381a059c26d0b0a0d1c0cb80b30822105c20c828105dd02ce2c2826d0166065e1a393f50a62294c5de40b384da0d1c332828d040a16140cb841d082a0a0416587e906fa122c1a3834f1b6602cc7608d2b1aaa3d1c8cd8f8f0fee04947e1419784da0d1c3318585172a0bbc90e93b10afa41b40cb81d08503161407d82ad02ba161483682810145086e32186372442086a24ac49515b2113a5f5c5e318b52fa63408be70f1e499ca35899281f718bc07d42a99ec23c241548f9a96ef1a1434089dc894f10b42534b65992e11c46624afd96ee11c45b24adf923a17644944a6196fa11c45b5471f8d0e05742c28347086a122c07d936b27ad0bbe177871e8bcb179452f85d714c117962ed85e516fd1fa66c2859f15be2fa415d89d085df2b7c1778afd02be11c45f493590fd12fa64f0859f17b52f9e3408b86977b198c7e84b7184d2457447680cb1425253632a815d0b0a10bc1a3832101f64f5a3f4c9d10b3e2e0a397c68126862b4a136c26d0fd11b265b882288a5f09a4444426d8b0a14bc5de826d06564fd40ae894c8a5f09b48b086c90a5e168413684cb15f209b42d0894b17aa1cba364c5a1129609b436483250c9231144ac8a7d156230ca297c5a10a5d2f7e5ef8a710bb229e25efc5db0bce30ba5e9c5ed0a7d2f16331842f13fb518418c88ba93d702dc16889ea92cf0d5c766473f890214e2335c99f146a23b4503868122a909b65de853104da1614a2685a1129652ac0d186490b4627044fe9279272109b696185a115f22f4c2368bbd0cd616845ea8bc5129619242c287670d761cfc8a7826d16a209a49c8915d0346032478882838d4e05cc14188a91af109b63328b4517d200441368966978b2be44a586490ed61e44674895892732f144b7466b97a611cc5ea8bbd0b0a19ac2978bdf289a4de449c4bdf88e6252c324913292733c442e986990d4a17a41598473129611b4324868d0d761cec3a7878d26e20324663810117be24e45394bdf9cbe22a49ff49398cca3104008829912cd19ae5e98bbd0b0a513423986491272068c3358bd58baa178453c466b929619ac3468e33123524e6239894b0c923c442e986bb0f1a33a449c4bd397a6168457c81a31d0214ba5e9cbbd0b0a3c442e985a1129625ba002c0cb00092f264e88bc79d0226f25e2c61b087d2f0621a93d6977f0e441eb4bbd8cca21aa5ddc6850d0229925d9c2b51c352ec62ef8fd49373168c4dc4baf8b4623725d5c58f17312e2e2d18b8a950b17842ef8a84974b133c358914897471f4425c4ba18bd644f25cec5d50bc22ab25ccc5d50bbe31c25c8c68119b12c562c78a148a432c541bc8f110d4a1a642928b910a412c5678886a50d32149428f83691cb126e62c789b89457168c2c78b1514552e5e3408a429717163c5c58a2a8487090c6a34b958132028421247e98b421fa25c9d26513492e4622a8e58971f05747f54b8d86de040c9294b8b937223bc9c58a1496e34e241164b6f82ba16142aa832b0a652d7e3208d110aa92d0604d81809663032c68a4b2f892a2b647154b2da6aa2f6a595d1c704512c7626186aa962b11c450a4ad18d0a2b42588c2b3278d173695283f70fad1246248817f0b991f5e26287d6961b11f472b4b0b8caa1914349844e96070dd413f4afd9436167c6494aed821208ba56fc9f10b3e307229cc4d1064f0c9c22783151e350c9e19384328a6f14e431f85371e36113a377c2290dde08b256ed46106612b6e1ff81049017179c4054ad986223c6a56bc5df29592b4e3408cd495a31a045ec4acf8b46175451a4acd8b4623b2565c5a314252b2621b93d692a7254c6144abd881630b2558c40b22a92a8e26883e8953f0ad4536c08509aa0522364cc4b15f217743648a0093d71ac40bc81ce93d331544a58c4b16a227a42ee8d5a89c705e445184e31ca527a65dd8c4a93cb08b40ca86ee93c7192c40f49d7813235224eac0990301274e3659496939f3cec4d4c0c9273639b24adc2b512b508061008228811b02dc046412d9e7e04b23e9c7d30f8d263635d914f1e7603249da8e6c92f3166c68b497192964b524b7d1f10c2a4faa4b6c5ed26b925ae48586130c2a3e149504967973e2eaa4adc5ed010a08ba136c26d0576196c1424953881630d24a7c47125a9253618c801e92971a046294947855e3e024a2c5bb0aa9250e1578e189283164c0e38dce927f4b446fb81f90fa124de0338d35062a007a49ac0c125f924ce2f194ac92631ac415991ec90d31764434416d9d263b2427b8ec482cf196c898409182da02440b3492f99fa049c684491f87b60cea489c6530bd61422488c7bb0e664f3c42741e584d20792487c2b5010a17b4118490d856a17ac628490b8bc63882484c15302c918262ea85f30c1105d60ba8ab0920f00fc58848e99b5242fa07dc6410c6e18f4321857f01f64862472ce011c81238680c86752041) (ReplayFast.packedGroup 6 0x2edc4a38c608aef177c44a81d1016619946ad857725d922568b0865b112a11c432d80b30cd21fcc3c58938912b02cc45f41d1a2c22844539865b016619a43f98733142a074462d8c6508e2225432d80b30cd21ff43b187fb0f6a2574a5c8a8c83a3284432d80b30cd21fcc3dd87f503a232ec2f1882e83a329cc50888a10cb602cc33487f30e6628548b08a070bc611c446a865b016619a43fe87630ff61ed4a5c8bd903a225744b548a1a2c2196c05988a108e222fe3c78d529143284432d80b30cd21fcc3998a150ff61ed4450890b117e2a1c9b78b269143458432d80b30cd21fcc3998a15164e228432d8a7a951b25ac0e88bb6950f2b440e88e3894f702cc33487fb0f6a4dbc9e88dcb03a23322539ca11184929962058a5b8bbe183a529c06b00ce08ba524d1771d4928ee0d181a083db16b40f641c3890e355427381c31bf910462f58109082128d62ea944e8aef17ac08486530aed251e2f58653128d28ce8bb8d5f046128ae156826f03f204648a14a2988622d3c9524a1f9c3a28569ef8b269427136c5c14a118166277634085d51ab51b0e0fc87b28b9b02cc4ee86c3283a17324eed4b913b9283e51a941d154d281e5f58c8e9407323c50b89f983564e424f3c64913b7175458749cd8c921aea4e5c531149d1b0e32d86c2938b243c49a895a832f16b40cb49478d66251a4dcc22f26ae08c24d9c0b30beb1a042fa49b18d02356a4ccd35f058506a64cc89ab035229224cec0711339269e550908d150d18fe9c9863e92d702cc6518ca912d631824cec4090779176e2ed85d914b5239e32588e692a3193c4a849478d12251a4b5c47112d505d615881748c77121431d468b8c221a2a445c0191115012e1ee804a916f02c445b499b862e27e20c5c5ad031525be2d68bbc929b1ac472f49438d6a2cba248c6b1092124fe264894290231a4c778403180c22042017c6950d261a24343802f00623eda426c64f109920be325882e91df506c73b48e78bae4c6a471c1572905231e00c8ef68e4f16ac73544298bb210a2387c6810e4d1a2e345870e9117005444541bf82a606fa025c153009505860ed8160916f0f6c6804857a176007a3f4c6851e1d12b62568a7a8b132c5c2c447b3a176516a31fd4b917b1173e2ee85d516fd173615d8a64895b29cc25684751519163e3eb83a9022e1732293c03f066913f60598d5289070d242c1443d8d0e215c5e044118d6652920e8c4c924ba250c0ad808109fa135c49f40b38b1e168c0e889cb082209b42c282c10cd602ca208c48304da168c160843d03a219944e289cd05ae1042241d161016507460e882c18b463e72141c4830c7d0746297852704da168c21e828303a20b04136858516ee065c00841d184da149c18e85850b4610f4141865302ba192440187ad05821ecc5de83470316065c12880fb0be200440e8801511561a449eb84350b9e11c450b8a0305de283a2e7ca05133a28b44ed85cf14391ece2d1826d087a45d20f6cbbd03da062a293c26d0b1e168c21e828314761a0418f87b2887b0c74504428384da0a0c05985850cd50a0e05985a30b1e09b451d868105060c7c58a4283937209a432d85850c92126ca0c868d0e3a1cec064843d272243ec0d1852729560a0c2aa47b38cb609b43d9831d17551ece51593ea8e3f1a6434e82288cd7107433183471cb2472a29fc77f27fe01bc1de4265843a099224cc5d30a7e4ab2059c499137212645d7826d09321994734831d164e194c34080b30c9216142d189af032e1c7c4cb8bbf1365156624d872e89330b042d1826d09322e5c2cb84cb0c920c7c4e48acf146a23b438e85590636200c3b5842b0862281c3ce877f143e0e441dd90ec893312642d18b150b46163c4778a3b139609a434088c6893319ac136831d058202cc324849b0b4628243d98b970d1a1aec3b1873b0f1a4e440d187eb0d321a94397852502b61fa4674849911c51fa616c89e68f6709b4335831d0b46282432488df138a273434087b28e5f1ac491a466b8b46165c5098a3511da272456780cb0d021c7231fc43509ce4e6220cc6b102fe0472160c26d05820c7c73182c104da0c7c519841904da0c7c160441984da0b0418d826d0582165c2d192ad146a2724340871d01922534349914a85df0e443e442c185de0b0417785a3136a11c44d842c1964e168c16089a685df0bbc136831d0c7d0bbe5c5863f0ca6168c059826d02ba161450482ef04d2106423681970cc60d1c45b832301f62e343f5869127ae10d43358a1111d64bb4444466b8c9211c4473899b14060b9455842ef9412199432489c71386273446f82d7138a102c34084fb1662135c21582ee88331064a0c463f8b46165c4768a29142515f655f847115751046340896e81671044136831d082202cc297c31f04d902ce208826d0b0a02cc20e89b88167168c2c780b3280a104413686490b0a10742978b910d1a1cec4c7946b142914be2c2826d082210742c78b84883b062c5de825124390b0632d82c088331a043c78417a81a3322208c26d08220c6c05984030c92168c2cb866a8823199473480b30b2e453439785a316e22e0a059c26d016610442c2831f082e163c2d18a09172e10640cb8a1511de14bc4e544198b4626f2059c41104da120c20a80b30d620ac40ae8419099637eca2e850b29420be220cc5970b46)))) (q (q (ReplayFast.packedGroup 6 0x22245a1495d81c211aa4a4c34901f5251e1f88422927301c48d942a9855236322e6c5cd148124be4978e8492172b2400f48d5881a102450248a19862102c6214895a80201e48d6918127110aa617981db055117962f288949113102c5a4455d91123a922adc55b0aba157c850455ba082156c82646038c063aa42ad8eb0912b42749428ec6911341041aa90448cd748ec8e082f48c7f40ec937902087830f045b446038aba180a30ad0151e66081c81945c9a0be172483e42139d5a41441aa905683fb084c0fe45e7818a353a2f2c5e51d8a0d4476145e586b24a0a2edc325083d17365058391144910c605082d087774284826855f215d079e38d81e685af1a1c2648e1a852f10c45148303097d0a062ef8b5883a317846a9400f801e2e1c00782d701660a5c00786810baa0b5c059857d050207441dd85ad0cd50a5e2ea8681052d15f696a8b6b08e62d421ddc5d50d0202cca298d5285af003c14086810166387406485d511362b1a14bcd530c2e24b4563888916d50a0614083bb052e003c05986650bea0c745a242818776003c34080b30cca0a042e6857d0bae33ec16b428187760a5c00786810166192433687f30ffa1d9c3b185d70bca2cfc560828116c626a499b43bb852e0c940e8429783a21a040078297136618fc2ec800f0c921d5c3628665168a02cc6a9865915fa503c0c542978166003c0e891610d020eec2ed8d5325aa185423688950bce0324715831f052e21be5a1847516a90a5e3408649052e248c52e8bbf16d9179e324876b0e02226c55f8ab9120a179c52343bb8166003c0e8916110de23541dd8b5508ea0c7c5a143bb88da38ac34086490bb21dac6a988a10efe185418f829712462db41c883bb186d0a5e34086490bb21dac3bf8475052e2d1a46ac68101921754450cd531136196455f8ac308ea065c55b4895967a11d418f8b3890df02cc00791610d024b5433685d915be1ff459d8b55105f1d8c404463f96a611c45aa45e782be4ee22e6d3b716c5074600780b3142506f653092d4801f284459380b3034207440d3865b04d24a1c0de800f11e2032c50b400f94222c9c13480b30cb64a1c0648e1d001d07465088b2704d202cc32d81d1250e03240de800f11fe032c43741bd94222c9c0e8800f0cb602cc0de86690fe61ff439987630b9a196c0598269250e03240b9925d1b9650246ad41bd94d6196c05986690fe61ccc0de400f801e28440e88b270cb602cc33487f30e661ff43b185cd14d606f6a0e89ee801f28440e8800f164e196c05986690fe61dec3998011037a1fec3da863f105e50742f38895064a23c4a35916b191122560598c3922d6257a417caa111fe4e2c0af8a91064a0c7c5ef8475134d18fe50881d1164e196c059866904d24a1c06487f30e6600446ad863f283a20bc44a8a1103a22c9c32d80b30cd21fcc3998269250e03246ad863f283a23c244ad46b142d20be32d8a11016619a43f98733164e07441349287019200446ad863f283a1a0c5118a11164e09a4059865b250e032468c463f954223fc7dd938b1a322a420deca6b182625249c58c03064a2fec9e48071063e49545f7400f8cb6003c05986690fe61ccc0e88a11164e09a494380c90c7e20bc0de898528d6387464741bd84d202cc32d9287019219a43f98733037a23fca35886f9c3a2a42417c82f04d202cc32d9287019219a43f987330fea05cc92e8a0f016619240de819f15362344a56463f942207440078b27105e09a4059865b250e032433487f30e6618fc008886f130a51ac5518c8e90df02cc0de8aa111fe4e2c5518a90905f196c05986690fe61ccc3fe87630b9918fe50881d1164e003c468863f0022225231fc8d10166196c33487fd0ec61fcc399863f01662eec6ad400f9422003c60c47bb8cd21fcc3fa87bb105d003e50881d1001e29aa2bbc06b0823019c43741d188220744508865b01662c9c1348577064a4a1c91c89928aef2844593826903a2104432d80b30cd24a1c3f98733114215dc0658a028aef261432d80b30cd21fcc3998577164d228632d80b3164e09a494380c9154515de4fc88f0882328440e884110cb602cc33487f30e662c9c46a85df0cb602cc33487f30e662282208c4110cb602cc33487f30e66284450f441194220744208895f0aee3192208c5df082115de32d8577016645aa208c1d10cb602cc33487f30e66104445048d592be51ac62d441191aa196c2bb80b30cd228440e887fb0f6a199418f84111ab61a0c4a592ed18c225cc0af8475211923560e88a11255a225632d80b30cd21fcc3998b271e76032444a88a197d2356a44ac65b016619a43f987bb0fea34646ad882f1c7115de2bb81d11422252432d80b3164e09a494380c90196387460145779422304c332857703a225245fd865b01662c9c334826927164a1c3fc87fb180603243b987b509020c7c5f78475211a101c1b3815b051a012407f461f8c3e110a2bbc57714222fec60c8a110bc607444a4865b164e09a405992871aa603240658c0d1fc2300a2bbca1117f630642f1865b0166304c4858c031422196c0598b2704d24a1c6a980c91a3230320e8ca110cb602cc53986690fe61ff4399876303a2273c59341d1942231dc2ef80b303a2356c6e58c9927a107465088a730cb602cc33487fd0ec619948b081d10aee319462d94b912ba) (q (ReplayFast.packedGroup 6 0x52ac6ae80fd237609fa3e8c78f011a196c05986490cd21fd43ee800f0fa24f4435d85d50bbe31da40ac5df176d1f4626485eb1e020ad416b88c9022a0ddc99889070fa223ba3eec08d09921a1c2f58653227a003a3c7c7dd0f1e4f2ca028daa8fbb0bb432d8de703861994176878f1b0250145dd941883870234176865b016619a43f98733001e3cec06481c327fd1e3e0468011001e1e3c236894d0806501432d80b322611e3e329808d001e00443448ba501ee501417680b314963eeca0c40f7802205e426782b3022a52a41c78edf1c7e24c407b894c86ef13241bb811506460c4c7f58589288e07e416388fc8dcf17ac7808b270566194c5d28aa70c72500458994ab1aba1b9c1c88b008e6b05e41598653174a2a9ca008079102246048e745f5a2c202321b2c0cb23b64b9c333408d811a0d942fa8b6b17ce0a0439a80b3158e032c44d473597ce0a0405986491252241448e88df0e6a23e435d8d53034e4ef239ac00f0ca60ac42f58aa7124210b41c887350fba249a39ac5eb0fd6246c239941f05bd17d61b28281011a02cc33286490bea2d845b38b5308161a0440a8a1325aa17c40c58b448503175414045f58bea0d940598735157e499c4a7473581964e2c44d868116f117d61b280b31252247449185d508e2102c9584365811a02cc324865b0cd21fd41b28bb10f1e1aea1b2c0b30cb619a43f9873305da51ac22482ed0166196c33487f30e6651ac3fa864906ca4fbc478436585da02cc32d86690fe61ccca35800f06ca1ac43fa82690ca61924a1585f511fe0ac42f589cf295a25ca2fac0b313610d96059865b011a0d945d888be86cb02cc32d86690fe61ccc176946b06ca11262ea85df12bd0d9617680b30cb619a43f9873328d6258c17680b30cb619a43f9873328d61fe436287f50c924fbc532897c85db2c9c2ea80b30cb6499c6a94213819647f4a35408d863e02320b3c5f5164d023656680b3011a059c43786490bbe2df423a840b129639020b3c08d159a059c63484751865059e22485df0166196c8988409129622b2046cacd0166059c0468b5516860bb42ea8b58811b059c04685eb001e0ac4195856904922b3439a844904262222176c40d2561084e61980b30cda1fcc39993910ff21dcc2f5841f0ca610341b283670672012400181db208a084c17690389113059c5668c6882cf02cc566888902ce177c4b8866d0ff21b14203860e82cf2d2420481669113177c39a888912965062444c0b30bbe196c3c4c40922611cd6566873515722afc55b8475080e02cc0b34735959a196c39a8a7101662b442ef91308e6b2c0439a80b30cb6177c4b880b3080e44c239acacd15f602cc50e8ad1256111262248789159a02cc444847511aa19b439a87f913861b1452d4889929627cc2ef89c08e6b02cc32d86690ff21b14224878914122224059865b0cd21fe4362873491134bc44f94789959a02cc4e38a050cb619a43f989511459112656680b327ce26d44d689af080e059e2ef92b0811b2b3422480b30c92023423a894b02ce2d0c444878882cf11d44a58a111ab50236566841f11ba1124472808d0166059c52c8a5d16aa248c5a481a7081201c47964a5988da196c33487f30e66507461c8a5882cf29c450e8abf15a2059a224c0b3159a501446e8449090229d2525c65b22de5072224cacd14950bb622482ec91cb237456680b3090250144728a751502296654b84751296356c52c4a9794ba196c93d8d5b01921a0c7158a9695032b3420f80b3034e364c80f8a8108ea356c4444a819b262a046ad8b489503364c2048ac894eb107c5678a7512e2103472e92d494eb297453a8a812832102472e48e5883e02cc3248a4b14e22394568c40928a22bba567c1a71901292e0598a4b12e24b545678611016651448984acf95f610249584a1d8bbe2bea46ec481159a2e4c20f80b311ba270434186110c3a252c94388d50192397471584751439270696a8d5b138e11d44e048dd972602cc4da89ad1cca1dec46e4acd863e0bc24cec5eb04610bc60078491117a0fc42118e1d012e026406280df02fe396c17882ab05a1265e57c8409160123764d78997135a267446e4acb9ab62daa564cd5b16a929c657d847515d128462ef85e1142229c2085c23d02152b0e354823095832f147b34abb8c922e4ca568a26956315a40448099040528965128a62954f1ac44e74aa38baa50ba25bd02d204d074e69c84b70585066e0cd8533013a074a54dcbb907222f3a546c59b1e4920760358067012e027440e4a87972a34e253dc0f9291529ce4798a0b00e2268a535cc6d19560e446694a618bc2399a523c5931985073e00581ce9483166c5054a298b36290250cca190b363242132c03904c9284e96a8a131aa51f4e1c88d590fa635d2512d0d3274e35d24c3ccbd130e057c60d4a1f8baa4b7249dc64b1275285601a935e92d32a4c62e807112d126a630989a89427196432d8afc942311d45404a0f8c96533a503c5e10bba2aa2501c37b0a49251e4a3851e93f3028416748e98eae47c43d791d491232f5c60b82bb16f916ce98b8c9a8ad315a411441b98b6606e447448419ab62e0a41ec891108220f24aec34312b9228663388a093df177c2ee8c6c939f1a1c58e49b3a1723b441aa90b29353192c9b349a78be633424c2d4530cd125ae1808adc9113) (ReplayFast.packedGroup 6 0x16c257809903fe08b2022c6870c7218c435c8b0307163b5c1df83af0e2a1bd41fc83530af227ec37b402b8aa21a240e992eb01061a5434383b10bd6081418e831714661afc37186e5008a10f411886e106ea00ac1df824d0f9e1bd437b8157021510f610a827e83a71a5434385eb0aa208bc24982171abe0dd2041c653056a021421e88dd087a0ad4536806912da10f415a8a6d00d2247421e82b514da01a40418329062e007c0fc86ca8107243c12082b5087a29b4337868f0106194c08a81d31d3d19be347843d056a29b403486530c6a18dc19489c5133619bc18e93d70b75271621e82b514da01a448e496d92b6247618b8412887b020c21e831702e6247426a8570887b15444e240838106154451140839446287426a8653010a0ad44ad817114da020c18e83171022007c4b681f9033a16ec36584d50879288e4918a1d80da025c04f88a305860c742134877862a134415694b128951f5e32786850bbe04bc43b868d23f6056c3eb41298252032467092288253135404282b51cda052c0ad81288f8b19343e247d78e761f5a4f9cc6b058509e613c93830e72151430fc7910c3d26ce0568bb48f8302b4672453f8f82032429f4951936627cc4a84a1194162bfc0d38a88940b12d41d34a0380c6344a1aaca0306aa3a5c1a88e9886ab0d541ac90089407400c74a835f200927ce1af8359216127b606388e3894a238a44dc89b14a927aea4f89eb293a4fc452a49eb946e52745544017802e252400e89eb26be0dd24f5c01704fe2526344805b013645fc903490b8036252448549d38cbe50c24e7c68d2776354a4e6c5ab28ad271e3c5873326e5270e2c981c7225250724e0c25b21c243d24dfc5a314c126c62d181a08ac3069c10685611b81104e0d98412925f24bc4d849b5815a01524d8d0871d76077c81b49af815e02b47fe49ad808e01941f091de9357161494f41a9835226ac57081a714d126a6117823104823b824d0c5ab29551e8654793ab16091e7e2438e52885314ac2ea90ed08521e7c3d087bd0efa4ad430383b6825b04b473a499f859601e249dc6b10ca624ea4b9c64f25111e6e6ba879b1e7525c622f846703291176231845d0329258e5e5910c92bf12343f645a986b616a24a9d1611d16368a4a8cecd06a23b3a4a7c0a125c524be49784fe927717a487749379b1a21f41aa882c9263010c0238ec286e30dc42c144a387fe128a40ac64b102914060af8500924f08bc49a823092470c5c48e4921856a17b404284d5274921f643e8fa710fa3c547b5491da7ea007c0d9899a9237065440f48ef99a629ac6ac48e9864a0232473ce0115892396103906291bb13542f493a4915b26244568b2083d707ac4d248bf8c9a22fa461c5e10baa268245fc64f161122b60658c92914f0be4116489b9526032c48048658c96219217cc6990d4e0be2444cced066121be294893a81070acc0b8808290cb23a430c861b1f0a151240fd1c70ad1205626d9137299e2c9c0d68aac835314ec0d4480783f2529a24ac06b13d910ce2198494866700d419941eb947e07ac4f047ff87960f344088ba48107034c04147dd803a4c7a3ebd229118651a23e8c1b70bf11eee43281e48c27165c2ee86128f1f23fc1b28a9085cb0b944dc46138c921eec3098611103d1d1644d86110c3a4a1a39ac5df287916b63258744883b16b420e46e7806e24da345c64d189102560ab80948957135c255466784d209ac4df45f9811a0b0434585f911ce290a2fcc6670bf21a2e0468c6f0ffe2b4c42045f5a55a354a2cfcb21137a167c59385f51641199e593808d11ce2c822fad2d321ed163e34589a91aa515f646887668a43165c2d1899e8837269451c939313790dde12982f4860b1ac495f42d7856a0b5a176d35f174501de055807685cb00dc55842b99b4e2b9a0f5c1eb14850a5e1c1855483e71f5c181858e8387134c58841bda80201e207ec179099e274a07bc37f14050236046916103860a0407b80b317ce06f207bc08d001e194c26780f703e617ac89e8f01280203f20f9d40503860234007817917ce02cc2be8d530cae514c2d6852081ef023400782b30d620b5c3298aa701ee174c343817903862f9c059854f05da4ffc01f8d530cae514c65a852103e5070e17281c30cb602cc32486690fe628243b386830d02288a142c5d51029070e142808d001e070c14b93d105ca196c0598a091aa50a5e2f584c91e020ad408a8377120e0a5c197830511dd0a1604681c300220b9432d80b3280a2ddc6a941c3811a194c267828508da070c2f5800f227a3c04729894d0c720fc467894aa838702cc0e182e50cb619a43fa8aba850b0234267865b0166194c33387f10e7a106c2f585f5001e500489e807905721b9c13482848beb1f7420dd4050166196c33387f50c92106c6e586ba883702cc32d86670fea0234007873501ee4f44a0289cc85db473c04c89ea85cb17d43e8865b05ca106c3e8808d001e1e3c2f5865328023c0407e8ba50cca0bb43f58f6485db0234007878f0bd6194c17687d128023c0432d88a70fe21cf407e8ba5083611c49768269050e071c5cc88ac85cb2ec417288ac88371f44046800f0f1e17ac32994011e02196c07e8ba5016617ac20d8bb1100e1fac62f91310f12254a403c5b31ccd106e05986670fe61e2c4038c631b96106a07ec63900f2))) (q (ReplayFast.packedGroup 6 0x2b40b287090da2089480a949b06b240d482389d90a1d08966cd903482630384799813b1fce04dc7d8814f023e0004278904501620594384870d0da21e1c09880dd1d4a1574a4d80b7202a099481a4131814a04c46e68ea482630384799813b1fce04dc7d8814f000213c408f90450162059438687870e121b440a084cf014a36f40248131136a526c80a8225268e02dc1328d0306da34b205bc3b1078e02dc207413180920c040708f3302763f9c09b8fb1029e0004278811f208a02c40b2870b028200dc033834f05760d841af904b208e112c28394430eb229b4098801e81c3000408f84f101ba3a941208fe701c2411409c835f090e411a09cc0a71dfe098c36990490e162422070c0e11f6204e41208fe701ba3a940538001023e13c40528dbb1b7a0e94823844b06f2141428790490796054c1f5832d02ca410429d854f0aa61c24211904b016607743db83f30ab616a21d2c069014e047c27880a5074a0fac82083591dfe1b4c385816528f20544824903f08a3341481a43eb86d246421d2c023014e36ec6de83b1079601d428186dd20921c2ca3c40e184823f9c06e8ea50046029c0378001099e047c27880a502022c940a487090e0e1a7436886d91dfe01d41a783b1057603844a342bb899e14948eb84550ab909060b98000837f4114752835f0cde1572060ceff014e34a2025c2330145000606080a500020efc38a4001809603041b4904106fa3a941a790430002090409b81be8003410c02580c106d241041be8ea5069e0004120cefb037f124c7994001814a012c060837b2096057406d8fe71f62053c1b4904120860f841be8ea5015a0de4823834f023e06fc82483f1014608cc00041bf848251e2060d04507d6411c3d580db018105ae1d98f32818303748228fe701620304824804b069e3a940df83a51e663bfc13186d50f0e0aec82183d902d50e9605880a501120ec41e3904307b2103c3c286d1293611420dfcea5208a3f9c060904900960d3c08f8263037e3cca131c0b100463bfc36786d30db21c2c03a9127164a0ec426f41bf823e3a94060904907d6411c82281371f62053c61e870b08ca0e9482040c187d6411c822804b0182047c06e8ea501b63f9c279834f02a651e467a87090e161e5c1d284792082168c0df40c181821caa0dfc36d209503060a9904501620f741f5904709e6012c1a780a501ba3a940218459081e0ec46d18f3300be008c77f80c10d9a0b4c13181be88b302c43c286d11dfe526c7998451a02a47cc81a43eb8916012a19cd04b06723a948ee86d11dfe013c02a8f33000e340c0ee87db0ab6091c91e4291a47a0772131c23304c640d207ac5bd10d6412a025c0e101ea410482386bf1d4a012c1d88291208a1cac1ed8359116e1e148ee86d10dc20cea148c3cd077e3ccc2579042809703d4820835900960294a218303208612bca3e8f330eda1dd46d181370e163f9c08f8fb128f2053c8248c3d21fa4112120d1bd28f903d60258d2b009600fc180832f10f613542b8804b007e21ec180832f01ea3ec400f853301c2020c1f590351116405482380a504be02841208245118e34cc819903f13a60a442568aeb173e069c4ef43eba08e0c04052875920961384752836307d6340c4fa89f708e21fb44ff43eb84be02841238eb282631b74056804300c20ec4052901511163c0c47b8f33206a41341e68e3d04be0fac119839a81eb012c01f887b06020cbc2f480a51b7636f4034801f02623f9c3e7904708aa03d48248ea502a6036408f84d5026e04e479989bb0d56008c2288459069647247728615084e358427b90448f9f012c695804b007e21ec180832f0bd201a4236801f1b7636f426a8137010604e44dd86ab08c211a44e991c91dca18542564131826234aa35fc0a5106d012e06e8ea50902411c35f904506be1f3c820843b08ca4124279847701b61e547f387a700951f3e24090470d7e41143d58481208e1afc8228351087611dc06e8771074a3a923d5c4f90e57036c7f346f5a8fa410235fc6bf014a1bd438ac3ed08491bd637a837d1d4a0d3c35f80a5179a410422590470876410c38a904907e2109238ac2fd106212bc7f387751e651bd620f86bf814a1afc82083ef1edd1afe2409047079a0efc799904301ba3a94257c35909270bf41f092771dfd10f61d99118875f091c1fc80a280ef081403b437587be0f74826942d209105ae1d9840e818b411c22d9040818313e40b540a58d7e025c04d8099014a12ba05bc3d92085029621e8ea50046030482380b706ea031482284f925d21b3c36986d50db21c2c3c38b251f6202941d883b3092502961ba80c5208a029403a840f07b20eba26fcfb10927525482140c188ae02de0629045209202dc27b80c0816f412405b8f33092603067f380c12069124e2498153018a41141ee8375014a026c37a87850f56103c1d883b32086137c1d546f586ea1b4477f46e1800e4ba235fcf33016f02dc81a466f88b6411a257cfe705f640d21bac0c5208a0dd4823835f09273a9421ec0bd20690ebe15d904286eb116c06280eb0ab90316062903486a70d64194c46520810aee08f81230a263ec2126c29d2065083622b904883ff04647d841d3841a3cdc395410b857604a2022c65f0ced00ae31c8329010617ac015831729560c7402291f322ee09fa022c695008a) (q (ReplayFast.packedGroup 6 0x1b543c3840f07620eac25080779d4a411c822835f00023e0c012804f0d9a1e9c27983dd09b9016e0008f83004a0fb41f79043225a4102006d4d9009d002681a805b037e016c08d82051d4a003402080011f0603440638fb100d2002482280ab005202940608eff07620ecc368904306064d7c5028191209240cc1ee81391fce0ebc170904d207e0564501405b801a01040008f83208a00a405287192096016c071834f07023f9c82384f90c0e413481a8d0d048e410c03b825e801b01bc052800d040a0a42006d045015600047c1802900e61b6c8ee82252096087c01a80d1018e3ec4034800d014a016c071834f07020dbc7f39047208213e46b083db067a05440a9855b207e33dc8244225843e02946ae421f852e046e75281bf0fed034682280011f0600a410f904704c60c0c14482251d4a030477f87f707621b3c102919301a210ec14d82970082046c197855107110a6e0008f830052411410f904704c60a241128ea501820ec49b64297840a01bc0528291a06a465c30a4225814a3734822821f208e098c14480011f0600a411283b10522034437686f304aa1e6414b904909e611da14bc30300023e0c50286791f62128477e80e31fcd0a468228263060608941d8803508760cbc1c1904b0c0e41346869034844b411482083db043e411c1318289015600047c18029014a01d436d86df23ba1bc43c380d1081e10ec2799049067e15d411283832096156c123903485130d440a0904084c7087c823904500023e0c01480a520860ecc1318ea505120d3c270428980023e0c0149045208e410c1d982631d4a02946ca8dcd2081098e1af80c0843f41140008f83005203ac752813b20860ecc060845b0ab906be03680011f0600a477f80c10762146450284a102223ec20abc157078e02946d18001251602941e38da3035e132410b41af814a0004131803b078e0c0c19a806d1b46473c0d782170bd6000421a84bb082614cc099829701fd06be1e3915282af055c2408e3c82af00ec1e380a5239e0c0c1bf847d066a4fd40d7413b80da029402f813b069e0dac1c0837906fe41047528931208a412c0578eff07b61b348d3833f0ab60fe422b821f209104ee22d8157208a0fb41df813b0a2a3f9a0abc1571d4a1204112415782ae115c824813905123f9a09cc0011f06049c27b8138851341040ab80ab00023e0c014804f0d9a115c824804700be01b4052828907f2087e051821f04660a6c81f4289a08200047c180290156013c366804700be4134144903f047e0a6a144cd1b2069098e1e38da3251638f2112ce3d1e660c0c82080011f0600d419783b101d6411c0718fe71bc2491c45b4157880641040aac3510aba03ac8234141869e02940aa84e1028105561a78303014a055428c84b102ae0b8c822415788060d3c000845b037e382401a832e82ab0d3c05283bf09c206fa0a0cea502820d3c0aa83bf037d05567238303014a14649f992a51bbe2f34197832d0d4a41140209487011a22820a0c34f014a1154823835f208a44241df84b527e643f2088c0011f06049406386cd04aa04440ab8155209240fc1fb9183206904ee1f680a502763a941c28422827700047c180ad02761b4c38581410433047c093816b9df63cca0a0c3ed014a1094278850502ca054c824413b815a00047c1802507da0294027834f084504de38391af026d03be0008f830242411c07780f51d4904de070811081eb0c0c01a837d251d03be0008f83029e30f4822947920921194884904109420d6478240e18942442201bc3b107660cbc01d8f32800f05740528607206a0a2482640018002113401b8d2a800303bc822800720820384823910f1d4a0d640779045221e3a9401b8efb1e6600fc77f86d30ee2000421d80d880030384823911f000103be003904101c2411c01b80a506a203bc3c286d10282410c09b8f331dfe03d209bc3c7011103be0039041027603bc070904706a20f6c201803f000213c406e8ea5015e04dc2078f3307623bfca2183350da60e243b885510bf211e2077c0e1208e0d441ed8037014a0c0c82181410f0a086475284e101de0c3c7f38da302d622da10cc00109e202bc09b816b081d0506070904706a2211a09dd04101c2411c1a883db006e000427880a502760c0c18a90431b463ccc055843c827710ec82080e1208e0d441ed8403000213c423b87950f2e469c3c2947d2086366427383f7074e48941d88f330156103a003c00701eb03747524007806e0004003904506d23e84695813b064a03d209dc36907de02942114007800e3ccc01f8037000204ec1d883b3208601b41fa935f0a320504826860720960db46998d2b15822f2a0a0c0a5020b041481a413b81c2411c1af8eff0daa1e1c369870b014e00dc00084f1081e0f741ec90492086144c0368fb1206a2c941ba8fe6800f03848238037014a4ff40448efb078e0ec4822904307b204ec75280af06be04dc3c287830da23674a4d804f00aa405400391f304320e5c68188f70b9104ee01f80a51c6904de01b8efb208a029404480e1208e000427880af06be02da098c3c720860f641a7836f06da3a9482580af016e1e143c086d10eca0154119829115ed03862438000806f0384799813b1fce04dc7d8814f028200dc08f8001014a04c41e683eb044a09068878ea4844b41042788dbb1b7a) (ReplayFast.packedGroup 6 0xd7c70d8517208d016e0299045001a001c18080ab2086000470e8fa1006e1d64196808d18f1014e00680a507de108c6de8dbb014a00340298f3307de02ac821800711ee41341f280291fce00047c183c90796119423090490972109c2788509008e3ec409a8118808f031c09288e2800f001c023904480a70f348c84047801a444c825815d00723a9422d80c50fda011c3b79034808f4c9c29889e8800f412c003800c80730344006c0291fce038c0148fe720823a94006835901ce411a006c0011f06009402d800d023e02ac821904105fa011c0148fe700ca36ec6de849328fa024c7999269232604cc36a8fb100a6031c35b80cf206a069417490150072276202dc05b00523f9c071855c80b700a47f3904500b602bc060405b8156410c820947d24d21b540148fe700023e0c90880c0801b41040148fe70156410c0008f8300b641140718ea50aba0094057800c80b700a47f380ab208641040718ea501ce411c257816a809700a47f380ab208600047c18025015e013c36a8787081e0ec41d980b51e6500a602580ef1e66016c0148043149100a6014804b208a13dc05880ab20860f8c0a9806500023e0c05b91df24be2ed48f7811f02423ec407a8301014a012c0778f330076021c1028067022e007c2c4828f053a060c9279032816f012c0778f3300ce029411980eb01ea08ac82680b7206903d6025904520820554055904305fa4774025891f208903ae02580ef1e6600ec0338029208a13dc058815309ae02ac0008f83014a1c240b2811f0242021c3a08fb1206a085410e811905da492c25c40b78466012c0778f33007602946dd8dbd047e08e481f9033234208541e983d105b6098202dc0b720820d3c02580ef1e6600a482284f702a602ac821806500023e0c052836f1d4a010c082813100b502de1a7804b01de3ccc014904509ee02c40a980ab2086029417e80eb208e247c3b691dd0e161e1405b8c3c81d70d3c02580ef1e6600a482284f70162054c052838106fe0ce43848785016e059202dc11f1b45012e075834f01ea02ac821802907c6054c0328dbb221e3a9402180ad02223ec403480c52096012c823845b0236410425082fd02321b2c02d89b3135a13c48ee83410aae16ec3388e73083d016e03480a50466028c1f9904d047e08e4126903e809702b402180ab208600a41f1815300ca029427a805b009626ca08dc45b2082443c0888fb102b6046c055904301d6443c75280ad00860d3c07a802907c6054c03289b324be13c46ce83950762107a08dc0690002029411980a307e6413411f8239206a40fc8198d39053a467c1598189028503161b1835b0189044675280ad00023e0c02180f50156410c01483e302a601942528efd0df209541cd87050466058c1698d39206903ae088904702363ec403480eb0156410c01480011f0602940218025015a013c36691a71db608cc05183ef0de9046e0889047005202ac82180011f06129478280eb81d63a92088c0f50052054c0008f8309ea0904082c02525d2480494640f5800208647c14029a09202ac821802907c20ca2014c029209a03d481f9049014a044408d81050b8a08ea08dd049008e0ca2088c0b101524114799903500ce1dba082d049005241341ff80f5207e0544055904300ca029492f87650db21c140888f3300ce0412088c15100023e0c09380ef1afe058c102903505a63482014c0f5207e0544055904300ca00047c1823f02223ccc01480a901de046c12080430271046e10690472092046c1a98ea48237044479980ef00023e0c05480f5207e08fc0a8820d208e4124055904300ca1194820804706ae497c82586d9017e0a5c6bf4111841a41240528dbb1b7a046c1a78111208a0fc44548efb079a04da08dc0f5207e08fc0a880ab208601940008f8302363a940218025015a04e68c692e8823703d481f823f041a411c82480a51b7636f42329041008e046c82283f111523bec1e6837d026f0ad422985030841046e0a880ab2086019405280b109f241545da8787016f047c05b8da281eb03d41209049041a411c1a980ad00023e0c012904901ea4ba436786d902363ccc0938073040a40d41228d468237019c22840f5841a411c82480ab208600047c180a5208a03bc05884f91e66019c67b904d01ea3a94012835f25d21b3436a803b0e421e1c81a80b7011646841328205206640540c381ee81eb4114052904901de3ccc0338cf7209a181c825838301de03d2088d04706a20ca207ad1771e6503be0008f83024e0022070c15d014a181c81a8adb209902ae055815702763cca060c0e31d4902ae05581571e6502ae0008f8301563f9c09380c1001241240708eb71f6103860558fe700023e0c0938009018e053c09b80ee8157411c03680011f06038c75280f520820d6477f80ab1f62049408880e1001102ae071838b0156412425a91090716038c0558139209103d61c580e30156412475280f51f62046c09cc009023e144a08dc50b0b0103d618480011f0604940a081ae81a302946e640c1871602ac0008f83024e03d400440ab9d4a029c823904300023e0c7528025008636cc822835f009e1b34369877101561e9c8d383dd09e6410c1fa83f9208241343038df30ac6247c23c85f70cd2137417f859d22b102ae8238db3208a13cc752835f07ba00047c18025009e))))) (q (q (q (ReplayFast.packedGroup 6 0x32c64b421f8b2e336a10cc09f10a6128a107d0cb1d8908364bc8a0083ff372c956935b0bf2336c50788030f5a23ba0f9c65f274107be059866883d70c6c0f9405b8baa164c02d41e7819606ac13d86bd0c3e1ce20f2c1a70fd107262f08086838b252c4bc41bf8f9a1a6c3a941b9899e2eca0d7c1a311d106a634c89270389069633f8f3a821f1ab408740c1916a03020cdc5311341061e2fd81b882ff1a1c44a416f8b0e16b20b5c5df05bd05a62ec83b682cb178410741638516127427141618d1214c432985eb27ea03bc485801e802f1a1c00b93fa82b31f3434d8cea82af17640aac649139d053e1c587c88287193c70f81a7264905062968868827b17546d5413b8bb220ea09cc64f131904de0d6826b23c104d66b583928267253c68e413184421d52090c5df0e89046e2c9907a82234724117410f8d5e2242082c71d16f500262d880088207132c74140458b56011207cc68d1c821d8c20182d902b6512207ac4cd1bb9004e00c80131eba06d2079c99112ea0e444b040ef80821552075d29b01c103462e180d1132225d44b08391216d039e54d8be081c3425c84883591d810346068836306b242d2068c9671da5033e3299364818f0ee451c8d8f1555031646d83b502be06a2060c2930a7902de355862f054102d66138ccb02be2652058c1f9003d02ae18e808c814b194c5d04093855607dc16382a4810f193c1b940778bba06ac087861d23d1016e2f9860a80b306ac2ee91e703cd015e03b805b00b2015c2ee858e80ef0ee402dc05700b24d6c02d80770b7a021c14681b704ba40647f781a905b21d743af87330fea19a430b80a50192024a052cdef036e40647c380a5076a11c43d0831b0af902960db81730155024e13b8b20810f01dc2de834f0b6a016c02c805704ba021c049828d014902ae2fc831b115902962ab81b720323ae401380ad25d205843668001234e15bc2b9907d1be641c2049c15b08da06dc32d828d0cd2406407f8eb90ff21ff40d480c90086009c05692e90d8a1d8c0f286d105aa294442a81510bc2399c73090e4810f01dc1c185bc80ef016412e828d20f5016e02c825d051a41ec83b848b0b79016602b935b051a148412e8def0b2e168c4e485e10d1a1cec20d405784ba06dc4f5828d203100de2ea85e115410036004831d011a291401b800d083a517a025c7130016012a01bc31d011a00246d4800d006e17ec0254037806e0034981911700161c4a025d08f1d7e0784812403780120c74046804b15e90036004800d063a023401b804b80d6019c01c85eb15d900e60ae806700d647d40e48842806f03a40068057006e14cc2aa40378012003418e808d009625bc66d803906de17ec01b404b801a0c742f594150d220234004865302d20df41b783130a96016433185fd04a2488421a83ad00950166006837d0bd605a418e9415001217ac04681d701421efc025d01920e63cf483a83b3142100ce084899c805312ac425900c801b040c4b7803306de154c006806b013a027c2df860102123d742088a4d00b62332006c55306260c7c18e810312de00243298feb082602ac1a7848b00b20df41b7800d0052012c05981a300ee499c029c1a117cd012e0d180870a2225c428e40298206068c07c80a502fe024a006d1cf0206336c6d4800d01f202940bf8028801b36a466d80330206003407980d9102202945d28029805242ba006cdf11b52336c987800d1ee6454c28e80b0801b014c006804b07663d4c2af8f348163332c3e48c788157040c4b785fa814b0974007828d19b600e483d855f20e1024e02d808680ef501403b4087a80a336c5918b65190101de32c84fc80a71d1c02990cd1f2e15347ad405b806e00e2029d05921b61594863402980520034205804ba0b6157c8644037a13e0eea014ca47145d00362c98a0a80130e1c34c866109121fb400488ab001a45f458c8fea801b521c2aa83230335002624487ed01d212243f680e501be002424494570cc20e1c34c868f001a0c8c18e83890ca60fc421280971fd614cc22f81950aa90036004848907120c7419183870d3a1a643578633265615540068643086a38fc0e281190fce1224004838912de515c18e8b951b960e1c35783231c7e0714a02831f117e200c3d68a8705a224bc0f5400980120e1c1a1869d0d5e1984191846128723fac012c857013a0b3a004c3870d1e1a6433083230686194c2308209003e0654004400d8aee2bd2004c5351ee9001e04c824702dd0006000809320910006006800706d24114055904300020ecc799803b076200a47f38ee91f6200e475280af00b6129403b400180723a94003834f00023e0c012800d06d24114057804f0daa1e1c055904307b20db4825805b208e103c27980e12091001e006845b010e002402990450156410c006800711ee41341f2830100723a94823835f012641242798c2b0096458401b409388ca0032043c0391d4a014c82280af0156410c006800711ee41341f280011f0600941d8805b208e0d7c02786d50f0e103c27984652091016e22d800c8013014c05580011f06355402d8f330012047c09281fe80b7000470e805b099a13c402990450156410c006800711ee41341f280291fce3e0c6dd8dbd00760f4c43d8087023e04f4099850d1f6227b4824408789e200e475280291fce36f49d9804b0212) (ReplayFast.packedGroup 6 0xe440b540679c7638dc1a88e30808f003c0338d71073e512c94d895118a9001e0238d9f0bda387423d8029000e3a441df839d1b31001e0149161008e367c06880e3023211ec0849461062a019c1cf887709d601fc05180e117a617b4265800f2536061c29b8663005207748a2800681c7011c1e6847b1b323872068c0e1008e17b408484cb0caa0f54281800f01a10386344899e81a3132c8b08d9f28c2387423d81091752046434780d100d6027446740d1808e0c542f68029085e195419380b105964a6c0c38663032a09e205ac1051635011e02380db051a011c8b0802901a2112c07993e3016a003c4f780e301c227a2071cd550212038a07fc10913f249842119121222a1f8a071d44101920464727826704c50386165929b01ba038205ad161001e02d2068c04701a200a49f140d183fe3c8402380291fee038c7fc83b301a203cc7fa835109023fea079c30127c1038e01480e31fea25ac20f40e39fee00a420f81ff1e42011c23d8ffb01ba12bc74940d19896184c6184047890200a48b08e2b085e07fc70e80f30232113c5e5810901c62d040c0846b268218dc72780d1008e285407f40d193d227e45a0809b01d205fc1e0800f253616e4068418186020d2c19880410bf2510466d89ef051607aa071c28d01c505fe165893709fe2542071ce2b075600a4217916103fe38740798595008e458c4ea80e305f605fc1018888808f00a48b08e2b023204242178ccf01fe00d4444830108d618dc727825509fe3f0c84b8ff32132424c7c78f4709ea0f8c02340f39c56387427783fb228245840c08029023243f4217844f078a07fc00780f301d231540078355126e06344c389910b0a136a079cccf01e6255c4b0897f080e428a0ffc1ff01be45843bb8d71005212049f08203860217944f441ffa2c235c40338029085e38742408d1912a62f2c77d803b2282007c180934113d216e40c641dd821210bc32a8663149e09c40c98b2a83b32794114417f89020424a5886a5260d039e9358230811328f45074029863e0c848b0808908fa0c6c084802902fe17e407382bf03ba08bc0ec81ff0d4a080c2b441ffa29611f4a50810906364584190817f03ba0c7c01485f901ce11f415f822f03b202240ff820383d2067477c8cd719ba36a438741ff821215a434c922e83d7283c66b41d988661a940ec856883bb00a418883210b11039e01483110642042410186c322c211f40f5831b03ba5004101801902fe00a418f842f06420224084865501ce471c8b985690d321a94a50875303fe2c3429b84a309dd07fe51e81fe81cf17e4330866301cd0776101817f005245840ee8663044d077670e80df1f42458418d817f0bf210bc06d80dd09960224084865504ca45cc34c80f703ba2912113c31b03d650042fc831f0cc2039e0738cda840705fc1888203103a3d12101c17f0622113414441d98d4a26e410180990e8105fe0148311063e0c84084817f1b0e1eca0bfc089063e10bc190865517ba198432b831b22c207ac9e581a3063e05fc4f781d881cf4a6c1468b2921261734535812d01cd0766331866119b60c7c4378cd682ff4f2c05985f48163007ca2394b48053458418d81d9005210c40bf4029862211f401481d90162458418d85f9063e0424113801900d6027404f93c5049617fc32082bf238220cc99f8cdb10e223041158858844f113423e8311063e0c848b080890636042478d944703f228ac77c85690d32528406d80dd0ea6092c16382f9044e09642da8d6d239a487a125d261222a3cc2113d45d05f102c61909161063604248a586a514a615a412580b105a10766188831f085e0c848b080890caa076433181951286007c14d820883b30c44190916102120a4c0ec8e1d1a3213bc04f82270861076614981d906f60c7c1909161052e0a6c21882cb092213ba14dca2b03750a5e0ec8311063e022421786550d6a12a4772429383b200a418f933d0b6909568bf8431059646dc6d19121114d089e12a801e83b30c7c1909161063604240ec914b1a321a9408c81bb1a7606448bf91b70d91076606e831f085e11f401486550112368431b83891b660c7c19081bb0322218418880890636042432a89711dd60e7c47e88bd172900a60ec836f06da0d1c18f831b085e0c84751936d06224584044847d0212195442f82270326065422e818f032219847758de322860e7c6e5917f236e12446d18eed255a28f48a580291a062914148c613147100a606480f100522df438e8b1a844f0c8400f41d986de0db41a3831b0bf2089c00c809d092a23240ec82cf19d60b740ee8832844f0c6c8b0834502fe0d1c54c83110642007c1a3831b064204241b68311288e45842fc836f26da022432a81f90ad20a9c34c8eeb19d6360c6d48713148905fe8bf91b71b464484113408988fa0c6c084842f0d121a4431886390c7a1a1c585940100f210c48c0916102fe02243e5417f8d0e500403c8689236e05fa145ccd70b163152144c10922961a941908a53003d099613282e484f3471c5764265802a207a131d15d1651098650f8c750106502a12ac119228d002e124800b04510936a238270848306ac2c68d56847f06ac2f182788477103455e41cf9d4e073a11cc2690cba0892117d0bb041108ae0e382690cba14a442787b9044b1cf4143402f8dca00bc4a44221931e)) (q (ReplayFast.packedGroup 6 0xcdc3d88d75140103c634481fe80cf2be40338bf30d4a1a9c348820d18961a6470d8a7d034e2d4435286a70d22083462586991c3629f42f48c3318a6193c4a581d310164e445d68959229e03c456b81c5822a03aa079c52b13c5019e07985eb1896019c50081c5164d03ce50080670ba6252c0798b4d010e29e2079cb2700cf019c50080f30b360952079ca0100ce0a3c35386a50d321a446258e1b0499019e13c8a01050a164c5d3826501e617ac03342658bd2019a079ca7716962bcca0e8737028a091c15f8c2d01e609944aa428584f2091c2c282bc84f309e42f48247057e174c4a58af91866193c5418485188909e65008c4b15f222745a84265890a0042131c7af066d09562208af8849b314c57c8bad0ac229f2125d4511635091e62a824718a506be0d781a0848f02cc4a585d51aa6196c5a841a7834e28020dcc20d1895041635882d7020a06e2106c94b041908fe12e9018845f25f4a358b7882cf02cc238938b02cd060623981808457068c3b38f710eaa0a12113c5df28ed085648a933b1279038e0718f3c806f00dc238929484173dc42ea81a70f1d081e123837684073dc47408aa280cb180c03241ff855e4d1a0f7c6431c9d07962f081e48257213c79f812a83d745743118d1483bb0c6478d8535088e15520dec2a9105a363433e83591401061e266802b0149060623a8c8c82ff286c0b5c979161105960d1805380a60552018c0311769055e0d585e3047e188431185452672110a030c5df08160182095c97903562e6a005d2b7001503c61348ce727d203c2090c4c309ce0c1208cc48b24f9041601581bc81e7069c49c40f18786437a075c0f3197203c461f80eb001232b207fc2d90b3617740d591e70eb903ce58980f30b46289a079c0f1187e03ac656831d01d632b404681a318c6372c0ab8cb681e303cc65c80f10c2632b2078ca2701e632e42d380f10cda1fcc3998b7301fe068c9c88b1281ff2dcc51380f31972169c078866d0fe61ccc0468b13283a23a454e8c8301060d944bb40f3891a03cc08286ad008a03fa082ca2701e616940788b13020a422c2d580fe820b03cc653840d144e169415f80f1069e0d3472e90d512f216ac65641038b6e257a079ca27196603cc5b940f1944e03c465c84730b4e11d46418ca71c3a2c4c0648613195a0c940908c6281e303c407fc0eb195903c6513846d16e603c4641846f194e1ab40228cb301e7016c65b40f1944e11b45b982bf181e22c4330842f22c20c944bb8c63162616942ef84090c9e52dc1cc8bd113fa329a075cb13144e25e430c861d0dd1038e82f82072031034e184830d0b0502f627080bd20f50346073874880cf166c62540659d5e3b642b28ee680c724ac47989c31201018642687df0c19017e04293fe808f2bfc48a807114a900fe31886390d720ff4059857b1b521bda018c031007e0b4c007403f806200fc0f780310cb621ca01fc8870062184c462885b0ca600c4309803f040a1fcc023883f01fe1dec032805f00c2020c5d288b31bca224a030c7f30e661bf4018806100be21b44118dd3272206bc44f40478d021754a278030807f1fcc399884510b620d4a0e8872806300fc0188844807f20d401f81a710b500fe42d864f00be018c105861d01d500c601f803100c2019402f88af1052011c4528db90f4a1c0c069404791ae011c45c805d8d5a040a023c0311052019c0238886807f216c07188d700ce221c01f86ad1172011e095815f0e021d8416c403f808e21fc1568067110e038c01f88b90256017437f88a5229e1e349b9403f808e21fc15688d70062034401f40e3806220a202ecdc32949011e018882911ae017407188b9091e032402340e380c2017c45281650e9a1c04069cdd310b5017602e812b0df647ec0b2405d80ce221a01fc4c31b864d1a018c8d700ce038c01f8031002100fe018884510fe0184031885b225620d2018c0f3023200c415a84d5007e2a7c0a5806100be03c4786403f806200fc14e911520d100fe403811900620ad43288e7300ba2664020803f035101761df808300ba019402f80631e7207dc4f988d3111e23142ea8e270a5616647214031820a046415a805d00c2017c03184c901e6045449f803102923c2c0fc81f71666034c1d1913a808f011c42d40f381e6020c0328063118a4bd446940f381e622e20b2d2cb10b504660428119020b018403281051171046608c84c911720594042816b081622620b5c06100c63ee410a8fbe82cb39244284119823222e408a808501e5046645c808500c20194082c05f1132458445788a51bca37246dc40f39132234c032805f1bca1de43d691fb0bbe018403185d1261a21fa071c0f3056a03fc07140f381e603fe3a18d4a81e7216c07182af108a017c031887f25961d2c0a2816481d7017c03181650bc243ca071cdc318a103468ce8d4a80ff121415f4067a3ca235a023ce032595001e23d8e1d008e366423d8007064a00a46cf940101c2003c18c94611c3a458408484cb0eee244c06e811901be019c07f944b01d63152033c319064a17ac8b08109085e19548898469019e246c2bb824c808f132c003810908f60c940148d9f2802038470d83190bd651848b0842f0caa140c2868119008e118c48d8577003d011e0078df118ea042402380ff28964a6c62a80670eae1df463c8cb919ba) (q (ReplayFast.packedGroup 6 0x5448541df802a25c20edc0151241073600a856a8397005410d41c3802a2e920d7c01510f106b600a93d6834f00546d04195802a32d20c6c0151119061600a947e83030054951417b802a44f20b8c01522e5053600a9220827f00540ca4131802a448a093c0150d55045600a864481db2ca41358be4817b2a3466e4085802a00a42178a20802701e40098051016603a42a880bc80270144192916100f2068c0288067022a0c642a882f1083e003c059813f010a11b423a818d163603b41af88d5002607f417382dd02621ecc5eb4013a94210bc35c86a900260054234916c81db2c6c05985510632068ca5086a9089a3e5484481fd080a0b7417587b31eae402c5eb812708921fa2042c13f00a201e42a882f10166107c04280ed21a9021603c81a3049602cc33687f30e663a040428be70502354a09fc05100f2154417880b3083e019c76590a906be120485641158656014203cc05111d201440468115010602cc0338079002206049e8940925a901e600a800f0566023426a85e9016621e45d28179154e18c431c80eb10221ffc09f82172576253403c840108aa485c2d9881b0b0504fe23986c71c4504660338473252a2b2a08ac051011a0c9402880b300ce045408c868108e619b457287f282332dac03380510166277408acb27193602cca0186690fe21cf43fc87730fe61ccc007808d08e60d9449488f1283a09a43c7818712fa10344d8836703b60a1a086cb67142e32542d98566820f131c07540858c2e196c13a8ac680a3003c028859f0cca21ac3098b83018e0682028c59f0c26019c02880850bf2068c083847516ea09b40d041078bf2068c3098e8117050216042861300a2167c033810709a22e0c51c85a70f75041e3098f1c810b01442cf861300ce2e0c65f8a3908ea43a43f98733020e02140e18171192639b454f946f019203ac914811517b5041e0338a39197e43a43fd87b50fe61e2c39985a708ea196c2fc8c6f034642342a1934d02b62f6c064916124ba324c71180ea80bf00540bc86b11241014602880b30d62167c30980671706196c33487f30e66041c63780b7165a017a083c6131706196c0598cd50baa1e22028c6b10562167c30980b3170609a432d81a1250e068c06488ad00a217e207ac59b00aa474a073c59100cd01662cd805881b3102403340c38baa07aa05dc52f035d02de00a80f480ab06ac4884051a1e24aaa00ac01501d202dc6f640158186014405b86530ca2069c2ab80bb002a33e46ea8db502f647ac8d886cd00aa0d3c94085bd1c15005605d869f016e1a8c32980c301ce06dc3778015045a1f740d3855700a2194432a8dff19f236d40bd81df1c1616f41a781cd1a4e35446fc808525b203649348d430daa484205dc0bb032201046be40bb834e030c05b81070176382a083c0b71b22030c6da818519f2009c028817b1bfe194407381a70aae194c2de834f1a8a1b348d881cb1c2215b46c48df481cf02dc67c8d9103b636d2061c0b70d461a7c06180e7049208a2073c0b70186364432980c68187010408340ad8b0e087a028c25500a202dc702405183fe0da405b8257021a014407380ad018635ba073c0e7049a02dc32986511bea36440f08027041a218a028c10d04ae039c12681ff06d20d3c05b83cd048e37d46c881e100a1043605b810d077e37e2086c0b7021a349c6fc410d8caa039c12681ff06d2046412c80b70d46194434f8231027e34ac2fc8d911a46350c4b48047021a226a09fc0b71bf21a8432986a30caa0c0c0d68527120e04fc0a642598b0a18ac31382510af2530212bc0b719f107fe0ff824c84ab09343298651091621aa08cc24d0b0a194c31586270ca20462126c25506f6093212ac6530ca216f4126c0b71c15030e05b82470eea030c6a14247816e029c69141df816e077c67c420d8aae28f20ffc6530ca221aa0d6c6530caa0c0c1df833481cf010405b86530d46195434f81b70fba35f419a83cd01cd04662bf8a3c821b06b4a6940bb8ca618ac3288585005a21aa05bc653021a184c1608b21170628ec05b94bf0176069c12b810d0c26194c5c18a3921a61fcc399945d16421954649946b131218ac32885f912b60924a5d81ff07f20b0a086c0bb297e194c3288b29148a335c2cd81ab021a38b46cb85bd245a02dc0d3862b0c4e18b408c410d8ca2194c66b85dd165229140d5859b016e02ec12c862f05ba0434746853d11962f92086c6530ca236b42de848b01be34fa05dc651017604345948a4517122ad42cd93930e6e1ebc7da410d8ca606dc32889eb19be281c3238a37163e2aa41b98b808177194c30982c11706031c0d08b20816f02dc106869f0d4619440d386530c56091408680bb101e52ea05bc94f034e19441468e150d42194c31586a30c521a5c34f800f253602dc12492cd29750836328828d0ca606dc0638d9683ff18ac313876f06e1069e32986510b6a194c3288a3d034e19442fd8da91cdd074e2f98cd48373269c66641a7816617ec73781a719b2194c30989a6834f17cc329861319a903c626780f080cf280457c8067034e091c4a59457189e16ac4bc8c4a80cf091c8f28bf315f231140ff8959041a06e45a8826903a6019c123894b1f9a521a106c5dd0bbe2f546258083186507fe0ff85d518a507fe327894b10cd074e62781a795f2314c2ea8b511296) (ReplayFast.packedGroup 6 0x10bc586866305760a14429801f02e200b2176c2e507e22c34173886a85d7055c08c807101190ba611781ab00f10b9e18f85da85cb0b9418f82e719a2164c51c42e78b36161c51f42e581ce0af451f42e3822e0a9a048c28701210b862168428809f0d3c02742df869e0cea16ec34f067d019e1a8806685b70d6403342d786ae019a169c40d00cd0b361af8066858f0d8c03342c188de019a15ec5a500cd0aee25084ee856312841d642ad89421b2a155c4a1233503ae25d80ea855312f407542a7897e03aa150c4c101d50a761d080ea853713a4075429789da03aa149c4e701d50a4621c80ea851713240754289898a03aa143c43501d50a1634380ea850715444b142818c9624ca13dc3ed1c9900862ee923e8037006c010427980d2181213bc85109dd09b63588e44826b1a2409a41cb8c7a072a135c48112a5099632780471a5d098e38e818684c340744728f4084b31664033420d9436274410689bc84af42047de84a52109095626d80fc849b249447681c71305038e0718d4d0219092e203806684933f1c03c4021803a1cfa002c005004108be0028cd6817b001405e40ed800a03b210ac0050429011e002804680c7001403140b5800a02d201cc005007108ae0028cda844f00144f54223800a29ca10fc0051141082e00289ee8407001436041ed800a36a20e9c005253507460028df0839f0014a1941c1800a287a0dcc005112d06be002885883430014413419f800a23620c3c00516b505ee0028afe82cf00145224165800a210a0b1c005184d055e0028c7882ab00145f2414b800a332a09ec005193904860028bc2823b001449e4119800a2652086c00513450416002819f2852335a07ec00519b90346a1a80a281771f643bf82b50202052c375806f02b6379425282268167001413040ab800a2e22046c005156901e60028b2880a70a74166405183a606e201bc24903aa3a9ca534013a2ee1c44068400f856a09d413b81a3019206a2002c005002600a4007945300a20014009831b011a068ca028118801f01440028013063602ec046400580a2003c002803701561a0405980531ee22c6c9a992d480a701440028037015617ac03c81a30166175402940ab8bd601e40d180b328062c9c33487f30e66014c0d0827b16ce0a040658083125101e63f58078806f0144002800f006e02ac03c8b27034602cc07e8052806f1a040288005001e02cc2ea8037015702ac05dc1ed031e25ba01bc6651eca4b52002c00f016600dc9e8800501762e7450940bb800a0414007805101661924041810d130a1fcc4ed898b02ce3302002c105006e4f4400780510166001405d8083021a26143f98a35082e2c9a05dd453023a02ec559411da7a2514c05981d0820b00dc02880b3130a1fcc9e886490e66041201bd45300a202cc01b811d010602340d18119050206847b8411d8166003c4c287f30e66043432489db164e50341174037801e02cc00289850fe600440598649023a1d9c01b820b01f90476399811c817702ec51241198166354c0299266821b2dac05989850ff21ec43f8873d0fe6514c00289e7021a325431081c7050d0416115808c801f0414028832500a2003ca048105000a192408c87f30e661d9c08ec61d0d022acca159266823302cc334866d063a184408c400f820a01440c3800e820b0414090800e820b014404681a3000a372c08e85df020a36ac56341058bbe041208ecb5d027a31da082c0b302a902ee2f989be80a3184c66a8613043d001600280bb00ce11d402880788177274414880ab0346001418f8a1b08e22f1a028c1a31791001600780bb000a28c435881790166230c4de8105023a05942fc40058176003c51889bd00a2041420c80050bf1041603380790b42041205dc0bb001e28c41488b77030e17e40d189bd0c92199c13a873b14121a3205dc0bb001e28c4344821b0bf2055c4de40bb801e058c518805105561a2449d85f9137a00165069397134a274447a807101764abc0028a1a82c7003c51889bd02c6014602884190fa1058e35894290bf2055e0598105834606844e840fd806e080a07bc28301d50296430881c812312e40754065a54a03aa02fcc97038e286a013c1c1122d00865e1933b160d000e01080031bae017c196402180061ac40bc84cf0bd6029404182d7035e03f4082807b0862108c243851080071ac40b184cf0936156420a8e53000616140598021014a0b5c93893f5080207b46d4402182c6133c2ac84191bae000c0598261080639a450c8cd71452290452281ab02ae14fc6b140038d6210642678179069e375c27882050566047c169824b01221c24368806500061fdc3e089b502f60294010802701ee0cd400e87dd0cd63cbc111888080cb047c27882d30496024438491dd099e15641a781790d62133c8878db301ee0da476c8edd291e155c0e785fb00c9092e26785590d6205e4125910f01ee3a6a125c6b102f2133c001817b023e08141a787f7099e03dc79582231fe1091e0b98a9e845b497407542298c9e200a10fc0b30baa1a0442040bd843e02f466b421f8d0232743268083132a1754594868d0e7651ac5c440bd9652175c3408263270a02f4522421b8bda13340bd42178212049a106c8f5042610b40ffc63b01d507663528ac281871a040614015802a07620fec015123504d600a813483c3)))) (q (q (ReplayFast.packedGroup 6 0x14c434c868f0d3a05640ee85550aee170204bc42f092e0c94330847f013e0fa4a58831901be47e43f686990d1e1a742a8809708fe0afc04f80c1063210bc24b83e92962198406f91f90d3a1fb42a4868f022a00940c2855101ba036c19280ad04ba52cc0518d4d017900967a2802504e102f600c9439073e44bc40c40ad88fe52847d040a388fe0afc12e809f018202b405e80a281830c6421784970cc201a47a29439022d02f618c842f08fe52c4330858502ba19dc7a285330d321a3c09f8554815b027c1f4842f08fe52c424b8661057e0a9c9af9439059613fc06f906e814711fc15f825d085e125c04f8319064a0c7c33080ad28723d1440b883d01462092056c683085e125c192831f08fe0afc056409f885e125c192831f0cc211fc15f86a50d361a4c35484cb05121d4c6758185083e1a0c072858506560c642a8844d01d2524c04b808f013e50e405980ada80a02b44948b2711fe021c47840b38cfa3634166887c815b0974051890511f2237c2b089188147107c05188e7047625ea051c05b11ce0b4c475409fa466007c0de8817104a204c02d8820812f294c0fe801e8127087c20f8f48811704740658120801b0a2c352807d09aa05540ab8079001a08bc140914f1cea059a006c4d502ae177c26784d3027a0a2c352807d01da193426a81570d0609240d1808b001a06cc13c408b827a3d94a0b4081857a0364307407d82ce02040558007018201f4341808700f101ee003801100f6022c00385ee80f71a240e1807a81171a6400381048103001c046407d838a1a24145807d00da025c04e809f1dde09040e18cf280fb0a2c03e8287054d01f604080930d12070c157828b024e001c05180eb0a1a05241c7807d228605d4a238099053a022a03ec2af258e01f414e91212895028e04080930516001c15786430522450c9f683a903f601f46ec81130291024e145829b01590206003801080f7001c02b40538582505a003c0fd00f602cc001808100a607140808093045e44548348007017902060598003000e020440281e903ee024c11780b3000601ec0e281c103c203f40808eef0c9630dc295864b1c260e2c0ab939f0585020603d81c503c2024c03d81c5045e020407e864b0bae52b2040c09300f201ec14f8267038a0404117864b229e03f413a8c370346256c0ab407b8166133c049822f055e028c03d82a5054607a403c826701fa14ac12380d10faa453c0b993510dd501ee059807b010202dc2868a9e810302cc04084cf055e241a040c0b30126000c03d81c11f3e028c77782af0162393c16786370c82093c03c8483028203f203dc0b3048e02cc0b980b30006133c157814900f627e40408423287d034609d8156810302cc26786eb055e0e3c04080031dde393c1cf863712b9020621b80b300063bbc157920d010202c2051c0b3099e028c056c28701d5028e05980031dde0abc26780ad029203440bb80a303de0a9a068c4cf055e0a9415181f70c86376414d80ea815b02cc0018eef099e0abc040807b015a0a6c06880b3099e000c7778081015a01ec15780a302f20e7a056c0eb052202c2051c0b300063bbc04980d3041608bc157829b14fe3e7c07e81d126da0c340518e4f049e18dc2c180ad01e5034e10d80b38166055c0a58093045e192c069819705160744143814f054d065e059814b01fa055c1c88093045e1a0c0ab864b0f91034e0e281010166024c11780fd22c202f60ab82e1027902ce8b080bd01f9024e04180fd00f21a0432780d30126052c1778156812703f434080d3010602cc0498eef032e055c03c864f0ed61e8c1218101284a2f1409e42438166034c07e80930d0201e4327868d0ec6058c16c815b295a453c26786eb27be02aa0cbc0d300f203f404180b3028308ac0f681570d024af40a04175855e4eb2069c0931dde0abc34481c50516090c70d86b3053614341c7814900f6028c0fb9143054a02c432186371f3e091412782a701a607b4146907c8127000c0cb81c50516090c0498175052e33ca0f0c42d027905a669e8dc902d1065e8b0819701fa020c0ab81670fa602aa0cbc6890456065c13f41b38816052a0cbc197036606c4041855103c233fa13fc22b000603f404185eb01661fac788821f02ae16140b4877f0fca183a13ec41f043e072e0e590a284f31614720424385160714157824101d601b41858907016109060e2828b0551086e0e282468267073c099407f80fe16d451e8243043607b42fd8e7080ff08bc1058167045601fc1208078848701fc117822b044e172c03c42078406058c0e9825a831335d40b3417985220a9a060c5e1011902e603c80cb023101fe05c807f023201fc06080cb00f1030694b813c81731e7c064848702f2133c159814709ae040400193ff0d620afc3ad894d017209e4103827d05ea0624121874303860f3c232829308ce0ab406086410b0608ac0f680fd0a5a4d2c0ab427da7fe253405c86b1099e05e43ad82b3028e228c41c41cba14e12947e4402d8b0a00b423f87ed01be0562099c973008d00b61768325063e00b40ae910f026622f41f884230132072c13e827e83970bb418f8325026600b445e83f10846026417285310b0a293c6b381ca82670a34176831f064a04cc887802d08f641dc1638eb885db08bc2cd8166805b0b9c43582ed05ca0c84188815d0b0a) (q (ReplayFast.packedGroup 6 0xb400a801b1c3a0c9410f841f004a06c4a49802926be3f7c86c84a521a1009601e803500320cac1f482890d521a4c3529161005a005400d8e1d064a087c20f842f1fba3d5c5af81b5008e033c012822b0556018c0928fde807b00f400c83e90d261a94016801b002a039c1158b5f139500f60ae8319082500d600c8015090200b400d8e1d064a087c20f8f95006a00e43888f88807300641f486a516dd00d67438f93058e3e52016c01907d200b4192801502ad00b62c280150036006414486831c3a0c9410f85df005a2c6c3278e40805b0054144868300f2193c698402983be44ec15d40198032005418c8029033e104a014c42f002a006c00c803d22c20c942a98551034603249cb8b5f0052171c4a480990136033c300822b03a207b407381331eb500a600c85510aa610bc00a801b22c20c9418c8b5f24164e5c24081a3019200fc067822b01ce00d40998e7f1eb20b3416d8f571a823d42013c71d015500668b080270632035c06e8481064a1a2400d8015085e006403494471176033c23384691dd60ea413d83f903da366410f90c91dc60b6c86b4019802a03f422680270632035c06e8481064a032400d842f00520064a1c80b108ce11a47ee81cf00ca0ac4016804b00720462025c68104c605ea01cc39100e23d5473d82db1e9d00b600a808c80531a0418c8015085e3d149af806b037206841538391005205942f581090ad100a60d7864f07ad009e19280df22c2009c34a832b0052082418c801f085e198c0b880dd0212036c064801b002a045ca5982b7005a12442f38d4d02cd00b60e782e7043e024c10a8fc902463fe2014c015004e1a9c104801b0a662512013c20901b6006c00a842f064a0cac18c801f004e037c8b080dd005252cc01680cf045616ec07381ed0bf63d6c0258222805b466400b4029803600542f5856927ea07d42dd82d1002e272a013c42f064a0cac1048319003e18f431b844d22c200a400a844b01ba037c0cc80db004e09b416581d3096e059a014c5eb03f9009e00a832504120cac18c916101ba037c00f8199033a52cc01380a10136097c0714027802a0c9417391612966006c10f8265039e037406f80d50192080ca1d802709ae119405a808f09f5009e226842f054e005400d832504f90096a49914680370054012831f003601fc01480568037009418f84cb0036032423e8029063600548b080f729661a0c02b8227036e1cbc099837b005a3cba012c31f003610bc01380dd01ae0d1c0148015044e06dc37180390b0a05740124039885e009c331801b01ae2c3406e8029036e005411386e301a208bc01380150052006c21780d7161a198c18d81cf05760a2403683110302080c89b4027802a00a418d81cf04560c7c11785b5147a14a4013403585d634da013c015045e192c11381b70a8236bc89a401b88fa3824144868300520c6c00a831f039e006c0db8039004e08bc044822a804f11f47048693064210bc1a3802581f606b200dc47d1c120a243418015063e08bc014831b039e16141139136802b10bc23f82bf0cc2025c00a8e1d0f9a05640df92151d161a4c1448683003600a42d78321010a3f7412e88d1030a0394a49802511b6031444240258b0a0bcc89b825d049a404a00dc01502b2025c2db8015037e10bc23f802501d24d0470e8e8b083e05643e682830512025c15f82bb0136253c13581d90035009600a8e1d08fe3a2c20f8097179605643e6869305060a2434185850d521a6c352842f242a0afc18081cd111209c401a803b0932006c5768231053e24d40598989004e44da00dc25d018e2384060901e802b0174012810901ae10bc24b809f012e198423f82bf0146029400a934101be47e434c868f034e034400d809526be3a44088401b90a60424330842f022e04d40c0801b0ad1025615d828904ed005623f82bf012e009405180a506923c6c1a580d710a604242178497013e198406f80db01ba11948fc87ed02621a6434791c90ae6064ca238117002a08041658065069a08cc75081cb012a3b040b6810e812b0b3402182cb1fb644bc85e90011fa642dc4d78094811f023c84d82cd1d85028e04f80970cc211fc2db80bd0205023e03382db1d89009623f82bf04ba11fc01280df0fd9009604780dd0049023e34d8f1e804b02b404b80d7085e125c04f866108fe0afc2db80df23f21a3c34e808f08d60c041a581cd004a09bc1658117225e3a8412b8064811f11fc06f91f90d1e025c04f842f092e16dc02e80d70cc21194068806d0576028c0d6808f078e1b9c13782e281a302840a68218814710bc23f80db0d1e02b424b805d012e06dc06b809f0cc20afc03682bb035a028c0c0830304ee0a7c4d28f4305920b6c13040a38d1e0b2c0ca8271225e0b8c8e4827b134a06dc051901b018a3fb2051c0a31e8501b6034806d04ed02f633b869b294102b605e8097018e02b205ec47f057e0972056c0dd012e06dc04f866108fe10bc37180bd015a03440a68171013a14e44eb40d181be353205ec097036e027c23f80bd0c7e03061668e9c817b1b8c217809f0cc211fc0c2814d02e2027478d834901be40a40339076815b037c81540a385920b3480f409f9e3e037c3478029012e19840db847f057e0974217831b11a237a43f681850b0a0e0c6a68b97102a28e204bc66108fe0afc04b80450b56) (ReplayFast.packedGroup 6 0x23e3398002811b1ab4001408b8cc2000a044c65f0005021600c8b3a80ff0064603407d80322fda03dc019059501e600c8ae680eb006460940738b56000a038c5af000501be00c825c80db16c4001406b8cea000a034c67b0005014600c8a6e809f006459e404d8032307201dc019184900d600c8c208047127c001401f80060c046ae809b1a6616ac00a833280130024001401da786000a009c02712c90046a2b8002800b000c00880130b6216bc002902b001e0074855801f0356014200fc003003a42ac00880130b5e2c8c2f98b26803b000c00c8011002616bc91890748027000c94f8010800b000c0088de9000600140348011002642a42d881b7040a0074853801f2136010499583e703760a1c0c18191031e0ab48358001051e015c11a924f0e4a477416f82dd05fa1594851817d2155007e008801306da42a200ec00300223e8433085b1000a16048518465036e081400280111c4a426c02083e105fa06ec16f81830322063c09f876920d6000425991ef046a0c1a009c00313560042002c00312be000c00885b1002640ac06380130022003c00280010706083a002c003002237a40028109001500160018013205600442d8849f1bd21a6435285ed0cf617ec31a90ab03aa014400e81ab006a00145934013800600442d888610fba06dc02080b1003e060c0c8906b00d6006410280111f923b1483a821d24863d2484a80a70046200496b804e8023000c24680030032004432f89d30cf61a6434e803b22ee004c4d4801904ba41d2009c013036d00ee00a800300221c8c8528ec505b6426c2b9800111ee42ac4e985570eb221ec815820f007649147a491b10d9a0132008c003214a01b400a8e4700de3b1416390a922221d641fd8c470d3602440e580030032311c34e869b0d323e841809493055a4c641ea944303520042037c06d09c2026c888406da136429416b82db1d8a42a4035cd5f20e9015e00e944703f22012012c019047d003e02b89bd001e009451c805d8bba2b8a012c003137a003c06580251462002416080c31485003e00c88f5137a193c4f88b97001e042415789a5225e096a007c00311ea00944de8a4300ba002451c800f134a004409b89e0801f00640018a43004a28c44de88f5172e175402e80091472193c35d87bd229e01ac506840b0e52496c34587c504e61614037800f0fdd01ae00c89f1137a04e44e8405d803227c40128a3100ba23d45cb89bd0c9e290c2ea868d0e9e0b0416980c3224a03240ad81470202274457889e100a60712031c019036e031c12e902080bb017403188f480bb0064001869b00d626f40128a3113e2193c7288a390bba0174506882f1106041a035c019137a032c0128a3113e20b040358a0d020e2124417879280d70b04125844522ca1402031c025146213541458a0d00c6177c029406380060a2c030869b03e6394451f816f147101862468002804b01ac51c8063141a26f4030802522c2286a012c00300d628e40318a0d137a018452193c31caa100c26b8025052501ae001800900ae000c3568065008a28fc0318a0d0bbe01ac5cb8e4a80d7039c06c86c50c12290a032c4850005018e001801913a226f435689f1002a08349e183cb077e0f3407880e113c20b2c897818d134a097414a8f190a45018647a805700bb178c5714057802a286a025c015008f00f40238c8d1636193c0258c6900ae001c518404b8096015e3408cc88097006460b8083154a0ec4025811f0c9e1a3412d876305b24f7401f404b8bc2177c552808318d1011e58d8cbf04b20bdc2a3403d9636260400a802701961f142ea8cc88053177c0404007857a177c0034027804e324c50d8b0916d6000c00c8009180e00f40148c8d005a2734341805f192e08e41144029857a00a201ec5d51935009e0138c8d005a1a0c0bf402d83fe000a013c019180e057c013402985a60e62013cb0901fe286a00dcfa1000500668f28002801b096415e89b6800f03647204005958e2c8c4de87d31601000e00a8079000e0034001808b00090036013801a800f0a3c00180190009000e023800702aa059c023800d0006193c01487e905d2020c09e814b02ae02ac0d980610be203f4016818b0079001601487c50009011e00d808d02ce07940aa400d827a003403c802901721f1201fc64f0d1a1cec3aa93d502a21d5c0a2897321ea08440668237015201d416287510dad003600680070035003603c800d0c9e081c046400d82c6074c0aa8079001a00fc0238129030d011e15a800d0fad00fe15a810b0fae055a01ec685100647ec35d878d0eae1df402982c109b21cd471784450f920ef48f881530152135c066838b071a139421587a905421b64080829900e500e6377818f0e3d00d61538a7f01d500b607e89db0f8e06241154027804e005409e4027804e00a62ea80fc804f074400380790232032c0134025872205a200dc0790036004432780fd00f601f42f486a50d321a0400a848702e604f40ab851f025e135c149879d094d006e0e880790c9e00942f086bb229e006c79d80aa804b04340e8801b00f2050c046401b802a006605c813c802b005400c801b10d6005400c8255045d006600d801500323874192841f043e00b41f486a505120cac18c80250aaa00e407e82b121a214cc1c881b8804b00f400c831906560fa4144869322c2))) (q (ReplayFast.packedGroup 6 0x2c00d4007801a004403980250046003c327800b006a006c5c2804b05820b4c1ae898f002600a4639841f1cba001a009c00d002201cc005804b05a6006c1608025014601ec84180b321710036011800f001a18640958ad2801b00bc00e800f00260064006811f0046009c3278007006e06dc03780c715563f8c2f0803f04b500de0648e6d18dd00be00e800f00320034011864f000e050c555802f18dd00760118979001d004e0068023001e004c2ee80f508060b4c00e8036806700cc0614015802a088201bc015191900be01981da800300cc000402d8066386a014c0332851006e00a8c9680270054649400d80360054009800d004626240168c6e801b006c4c48015004e006c00980290582003465f4029802a006c00980230196012400880250b9e018c01980cb034a0a1402485d3020e085a013c04d003700442c280230f86003a005c027008a0134019801b0052020c004800b1766005e01c8016801700540078009004e006c01480830016021403f85df099e0a2c029804e801700cc00a8011004a020c2f58009056a01fc2ab81c7001600bc0558bb30082107c1459057058201f43e98074805300540078029004e008c058879b007500b62ef8ae2804f009c016892d005a003c013805b132500b601980230036003c01b85eb0012155c15a8083001600a40e3802f0156386c14586830012071c00880250c9e001c00a841f0096033c62f82c120ad00a6011864f002216140168b86804f00cc011801b001e00dc00480110b0a047c32780270eba1f7c4048029005a2e1c4068c77007a02dc5f1402d8baa00b2013c015138e009a01bc00f008a01945c1401b801e015c01b890314c6005401b801b004609a432e81c728d608943984037806601bc00780450aae008c3278047001201745318051038e20345339429006e2a2c6db800680bb003c02bc0230022161432789c30bc200b45c340479556270c5c1403380660042022c02300ee003a011c00f0022008c590807316462b1c02d8b26805b1a042f987e0804700442c284db164d007e0388010801b00340164011801e0044593801f1642166c26d401f802a00440078079164e17545638b090c9a016c59194b715aa499c42e80610a62011434c869d1e22029c07781a30602511c4e0816114ad004602b801f0022003c011806f27ea48ec02389411721011e033801e8047003c02e8e0c803f00443408619001e04ac66a4011802a003c023801112f2324a008c00f12f2007c0078011008e015c0e48cbf009a2aac9ea835d255a01a44c4401f801e0044023805f003e006402b864f018e06ac65f804d06ba262403492ad18de200c38b871d000e1e7405280c90046030c116869b19aa02eca124069808e013402b8f630271017e0238057001e017c0d5806580b6335202fc00f038e164c396871b03c5011e008800f00ba0024045806500ae018403393f503aa011c2f580910d3a02b44914047802a011c067841f21aa4164160805e80cf17ac0308045017a029c34e8301015a104a032c01500ae0184327800f00ce004403480890a62011434c868f16be3c4408a81a308564e4439c873b0f221a3494a8065087d01a615e8069010e0c74a0240698b262aba033c01100de018484580658012005402b800f008e005416081c91529015e5f38875001e25e45c180570bc2177c531892316b9015e007801112f22e0c5be864f001e015c02ec0090579015e6988e4116ba0c74169404983d6186c30e882a80830b4c06c807c800329ec0004039812a0002019c08f0001009603580008037009c47d401981ca0002006c6830032006c326800d0bba01940608e41099a265a00dcb2100330174065842d011a1f1410991ff0bbe2d5c59a85e1016e297a002c68300590006030800f000a006c06d801900de026c04f80a902121a642c280330002009459187c319a100960e38024806707c46874025958e01dc5c1401f964625e4668401b800a006c02580b301a50016002809300e20224034808d002a012c05a800f20ee37bc16080c4800b02e40129077000a41c400f80d0800b019c16d8005221e3ae2012c0b90b0a0094591800f00da33442ee8def19f5009605c803300da003c01c8001038e009402480be804b025c019806d001e00e400080dd1a9a037c1298025001e071c04e80410376015c5638b83025a2cda04bc36d006703740508099006641dc06b800501aa109a01cc0dd04a200e400d80e08073438c04b869d0d3201b401c802481c341f483b80e1009503760eb80dc81c3005416085b281bb003c08d80e1070600ca05fcac700b22e0a019c5b722ee02fc83b8585002a006c019804701ba0b4c68385e11bd6390205fc0bf000a006c06740e18bf6003c83b8d0301be0db4068c0d107de444206fc00120fa15948384025836e031c01240dd80de37ba06dc0710125035e166806722223b0a06ac08d012d034e169800481a300141668eb8819f0b4c02540cd811a3504979851a818b05ac649400381e2000a022c0450005030e0f98002818303e400140bd8336000a00cc019129d02e63f68002816b274c00140b380320d32058c019057102b600c85768157243400140a98c4a000a053c7270005029600c8d84814700646c5409fa53e000a04dcfad0005025e8fc8002812b482400140938e46000a048c6770005) (q (ReplayFast.packedGroup 3 0x15407a871b0eba1f7c05781e305aa0b64010823d02a213e41ef81e70061001603080010006003c019802300160164668400380120006006801100e6002c0008b9900160004006801100e6005c00380030156004c0118ae3131d000e0028001001a0044039800b150a000c5574005801a0044039800b1709000e0068023001e000400880730016507463987370d8a0202000c00d000e00440398025001617a4266801900de0c5c06680050006028c03d8000800b0064003800d002201cc011800f00162abc00a8005028500060038011004a420c83f82db00023aea00cc007099a003401581090059004e006801100e6) (ReplayFast.packedGroup 1 0x400f800b00460014001801b0bba003c0d588648007000c668400580063344002800f0006008c0d5801b004e010c00885850bba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37911 : (runProg 6 (evenMask 217) (s37911,get4 s37911 0) p37911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h56 h63 h64 h75 h76 h84 h90 h98 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u73 := (R u107 (R u76 (R u75 Z523 75) 76) 107)
  have u79 := (R u107 (R u76 (R u75 Z526 75) 76) 107)
  have u91 := (R u107 (R u76 (R u75 Z529 75) 76) 107)
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s37911 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,Z7458,(R u1 Z4 1)⟩,⟨(R Z1074 u117 117),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2024,Z5611,Z2024,Z2024⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6515 u24 24),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z290,(R (R Z4420 u63 63) u127 127),(R Z7699 u24 24),Z290⟩,⟨(R (R Z1362 u11 11) u28 28),Z5261,(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z5764 u117 117),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6732,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z599,Z4935,Z599,Z599⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5996,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3456,Z6898,Z3456,Z3456⟩⟩,⟨⟨(R Z808 u79 79),(R (R Z5041 u63 63) u127 127),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u98 Z1859 98),(R Z5497 u91 91),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2664,Z6330,Z2664,Z2664⟩,⟨Z3689,(R Z7096 u24 24),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z35,Z4104,(R Z7518 u24 24),Z35⟩,⟨Z1116,(R Z5167 u84 84),Z1116,Z1116⟩,⟨Z2078,(R (R Z5646 u63 63) u127 127),Z2078,Z2078⟩,⟨(R u57 Z2946 57),(R Z6548 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4576 u117 117),(R Z7753 u28 28),(R u71 Z332 71)⟩,⟨Z1495,(R Z5294 u117 117),Z1495,Z1495⟩,⟨Z2295,Z5818,Z2295,Z2295⟩,⟨(R u126 Z3205 126),Z6805,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z653,(R Z4958 u91 91),Z653,Z653⟩,⟨(R u98 Z1753 98),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2504,Z6056,Z2504,Z2504⟩,⟨Z3517,(R Z6936 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z859,(R (R Z5069 u84 84) u117 117),Z859,Z859⟩,⟨Z1902,Z5524,Z1902,Z1902⟩,⟨(R u56 Z2683 56),Z6376,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3738,Z7298,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4240 u117 117),(R Z7590 u28 28),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u71 Z1158 71),(R (R Z5188 u84 84) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2159 u46 46),(R Z5689 u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2962 121),Z6596,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4688,Z7821,(R u71 Z368 71)⟩,⟨(R Z1577 u63 63),(R (R Z5321 u90 90) u91 91),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2347,(R Z5843 u117 117),Z2347,Z2347⟩,⟨Z3331,(R Z6839 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z695,Z4979,Z695,Z695⟩,⟨(R Z1791 u43 43),(R (R (R Z5442 u63 63) u91 91) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2582,Z6124,Z2582,Z2582⟩,⟨Z3575,(R Z6985 u24 24),Z3575,Z3575⟩⟩,⟨⟨Z917,(R (R Z5090 u84 84) u91 91),Z917,Z917⟩,⟨Z1952,Z5545,Z1952,Z1952⟩,⟨Z2723,Z6424,Z2723,Z2723⟩,⟨Z3782,(R Z7349 u24 24),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4324 u91 91),(R Z7634 u24 24),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1232 u120 120),(R (R Z5218 u91 91) u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u107 (R u75 Z2230 75) 107),(R Z5728 u117 117),(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6680,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u76 (R u75 Z576 75) 76),(R Z4907 u84 84),(R u76 (R u75 Z576 75) 76),(R u76 (R u75 Z576 75) 76)⟩,⟨Z1640,(R Z5346 u90 90),Z1640,Z1640⟩,⟨(R Z2425 u63 63),Z5918,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3382,Z6876,Z3382,Z3382⟩⟩,⟨⟨Z778,Z5010,Z778,Z778⟩,⟨Z1837,(R Z5466 u91 91),Z1837,Z1837⟩,⟨Z2625,Z6288,Z2625,Z2625⟩,⟨Z3618,Z7055,Z3618,Z3618⟩⟩,⟨⟨Z986,(R (R (R Z5114 u63 63) u84 84) u127 127),Z986,Z986⟩,⟨(R u7 Z1990 7),(R Z5582 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6476,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3829,Z7394,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3876,Z7479,(R u1 Z9 1)⟩,⟨Z1086,(R (R Z5144 u84 84) u117 117),Z1086,Z1086⟩,⟨(R u56 Z2042 56),Z5625,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z6524 u24 24),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z295,(R (R Z4468 u63 63) u127 127),(R Z7725 u24 24),Z295⟩,⟨(R (R Z1366 u11 11) u28 28),Z5266,(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R u107 Z2276 107),(R Z5770 u117 117),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6744,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z609,(R Z4939 u90 90),Z609,Z609⟩,⟨(R u65 Z1698 65),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2488,Z6010,Z2488,Z2488⟩,⟨Z3471,Z6919,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5046 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1869,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1869,Z1869⟩,⟨Z2668,Z6340,Z2668,Z2668⟩,⟨Z3707,(R Z7123 u24 24),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4119 u63 63) u127 127),(R Z7524 u28 28),(R u1 Z40 1)⟩,⟨Z1124,(R Z5172 u84 84),Z1124,Z1124⟩,⟨(R Z2082 u120 120),Z5653,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2950 121),(R Z6558 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4624,(R Z7761 u28 28),(R u7 Z336 7)⟩,⟨Z1499,Z5301,Z1499,Z1499⟩,⟨(R Z2318 u46 46),(R Z5824 u117 117),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3209 126),Z6811,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4962 u91 91) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u98 Z1757 98),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u57 Z2509 57),Z6068,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3528,Z6942,Z3528,Z3528⟩⟩,⟨⟨Z877,(R (R Z5074 u84 84) u90 90),Z877,Z877⟩,⟨(R Z1920 u117 117),(R Z5528 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2690,Z6386,Z2690,Z2690⟩,⟨Z3752,Z7303,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4256 u90 90) u91 91),(R Z7594 u28 28),Z141⟩,⟨(R u71 Z1167 71),(R Z5195 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u98 Z2173 98),Z5696,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6640,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z440,Z4704,Z7826,Z440⟩,⟨(R (R Z1600 u79 79) u91 91),(R Z5327 u90 90),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨(R u126 Z2384 126),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3339,(R Z6845 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z702,(R Z4987 u117 117),Z702,Z702⟩,⟨(R u107 Z1805 107),(R Z5447 u91 91),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u98 Z2589 98),Z6240,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3593,(R Z6996 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z935,(R (R Z5096 u84 84) u91 91),Z935,Z935⟩,⟨(R u98 Z1961 98),Z5560,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2735,Z6436,Z2735,Z2735⟩,⟨Z3789,(R Z7357 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4344 u91 91),(R Z7643 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1239 57),Z5241,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 (R u75 Z2235 75) 107),(R (R Z5737 u63 63) u127 127),(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6700,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 (R u75 Z580 75) 76),(R Z4913 u84 84),(R u76 (R u75 Z580 75) 76),(R u76 (R u75 Z580 75) 76)⟩,⟨Z1646,(R Z5352 u90 90),Z1646,Z1646⟩,⟨Z2429,Z5968,Z2429,Z2429⟩,⟨Z3388,Z6885,Z3388,Z3388⟩⟩,⟨⟨Z782,Z5019,Z782,Z782⟩,⟨(R u98 Z1845 98),(R Z5471 u91 91),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2637,Z6298,Z2637,Z2637⟩,⟨Z3644,Z7062,Z3644,Z3644⟩⟩,⟨⟨Z1023,(R Z5119 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z5588,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2815 126),Z6492,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3833,Z7421,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,Z7488,(R u1 Z18 1)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5150 u84 84),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2057,Z5632,Z2057,Z2057⟩,⟨(R u57 Z2938 57),(R Z6530 u24 24),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4512 u63 63) u127 127),(R Z7734 u28 28),(R u7 Z304 7)⟩,⟨Z1461,(R Z5273 u117 117),Z1461,Z1461⟩,⟨(R u76 Z2281 76),Z5777,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3197 126),(R Z6782 u24 24),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z621,(R Z4946 u90 90),Z621,Z621⟩,⟨(R u98 Z1740 98),(R Z5395 u90 90),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2495,Z6024,Z2495,Z2495⟩,⟨Z3498,Z6925,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),(R Z5052 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,Z5513,Z1879,Z1879⟩,⟨(R u56 Z2672 56),(R Z6358 u24 24),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3713,(R Z7133 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4176 u84 84) u117 117),Z7566,(R u65 Z63 65)⟩,⟨Z1128,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1128,Z1128⟩,⟨(R u121 Z2115 121),Z5661,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2954 121),Z6573,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4648 u63 63) u127 127),Z7777,(R u7 Z343 7)⟩,⟨(R u126 Z1541 126),(R Z5308 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2330,Z5830,Z2330,Z2330⟩,⟨(R u126 Z3306 126),Z6817,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z679,Z4967,Z679,Z679⟩,⟨(R u98 Z1761 98),(R Z5423 u91 91),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R u121 Z2535 121),Z6084,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R Z6960 u24 24),Z3563,Z3563⟩⟩,⟨⟨Z897,(R (R Z5078 u84 84) u90 90),Z897,Z897⟩,⟨Z1924,Z5535,Z1924,Z1924⟩,⟨Z2706,Z6400,Z2706,Z2706⟩,⟨Z3757,(R Z7322 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z164,(R Z4284 u90 90),Z7614,Z164⟩,⟨(R u71 Z1174 71),(R Z5202 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2217 107),(R Z5703 u117 117),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6652,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4717 u63 63) u117 117) u127 127),Z7835,(R Z462 u12 12)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R Z5333 u90 90),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨(R u126 Z2391 126),(R (R Z5856 u63 63) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3353,Z6852,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z713 7),Z4995,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1823,(R (R (R Z5453 u63 63) u91 91) u127 127),Z1823,Z1823⟩,⟨(R u98 Z2602 98),(R Z6254 u28 28),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3606,Z7020,Z3606,Z3606⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R (R Z5101 u63 63) u84 84) u91 91) u127 127),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u98 Z1968 98),(R (R Z5565 u63 63) u127 127),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2744,Z6444,Z2744,Z2744⟩,⟨Z3801,Z7364,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z267,(R Z4364 u91 91),(R (R Z7690 u24 24) u28 28),Z267⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),Z5247,(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨Z2254,(R Z5743 u117 117),Z2254,Z2254⟩,⟨Z3114,Z6712,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4917 u84 84) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1653,(R Z5357 u90 90),Z1653,Z1653⟩,⟨Z2454,Z5976,Z2454,Z2454⟩,⟨Z3415,Z6889,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z796 76),Z5031,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1849,(R Z5486 u91 91),Z1849,Z1849⟩,⟨Z2647,(R Z6308 u24 24),Z2647,Z2647⟩,⟨Z3651,Z7068,Z3651,Z3651⟩⟩,⟨⟨Z1047,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1047,Z1047⟩,⟨(R u71 Z2012 71),Z5596,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2825,(R (R Z6496 u24 24) u28 28),Z2825,Z2825⟩,⟨Z3858,(R Z7442 u24 24),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4072,(R (R Z7512 u24 24) u28 28),(R u65 Z29 65)⟩,⟨Z1108,(R Z5155 u84 84),Z1108,Z1108⟩,⟨Z2069,(R Z5639 u117 117),Z2069,Z2069⟩,⟨(R u57 Z2942 57),(R Z6536 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4551 u63 63) u127 127),(R Z7738 u28 28),(R u71 Z321 71)⟩,⟨(R Z1472 u30 30),Z5287,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2285,(R Z5784 u117 117),Z2285,Z2285⟩,⟨(R u126 Z3201 126),Z6789,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z647 u73 73) u79 79),(R Z4952 u91 91),(R (R Z647 u73 73) u79 79),(R (R Z647 u73 73) u79 79)⟩,⟨(R u98 Z1746 98),(R Z5401 u90 90),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2500,Z6040,Z2500,Z2500⟩,⟨Z3505,Z6931,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),(R Z5060 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1895,(R Z5517 u117 117),Z1895,Z1895⟩,⟨(R u56 Z2678 56),(R Z6364 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3729,Z7293,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4192 u90 90),(R Z7583 u24 24),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z5670,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2958 121),Z6584,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4671 u63 63) u127 127),Z7787,(R u71 Z364 71)⟩,⟨Z1553,(R (R Z5316 u90 90) u91 91),Z1553,Z1553⟩,⟨Z2342,(R (R Z5837 u63 63) u127 127),Z2342,Z2342⟩,⟨Z3322,(R (R Z6829 u24 24) u28 28),Z3322,Z3322⟩⟩,⟨⟨Z684,Z4973,Z684,Z684⟩,⟨Z1765,(R Z5431 u91 91),Z1765,Z1765⟩,⟨(R u121 Z2548 121),Z6100,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,Z6976,Z3569,Z3569⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5083 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1948 u46 46),Z5540,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2716 u84 84),(R Z6408 u24 24),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3775,Z7338,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4308 u90 90),Z7625,(R u76 Z185 76)⟩,⟨Z1222,(R Z5210 u91 91),Z1222,Z1222⟩,⟨(R u107 Z2223 107),Z5712,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u57 Z3020 57),Z6668,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z491 u73 73) u90 90),(R (R Z4732 u63 63) u127 127),Z7846,(R (R Z491 u73 73) u90 90)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z5341 u90 90),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2403,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2403,Z2403⟩,⟨Z3373,Z6867,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5001 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1827,(R (R Z5460 u91 91) u117 117),Z1827,Z1827⟩,⟨Z2614,Z6272,Z2614,Z2614⟩,⟨Z3613,Z7032,Z3613,Z3613⟩⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z5107 u84 84),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u7 Z1981 7),(R Z5573 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2780 62),(R Z6456 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3823,Z7383,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z271,(R Z4405 u117 117),(R (R Z7694 u24 24) u28 28),Z271⟩,⟨(R Z1312 u28 28),(R Z5254 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2267 u12 12) u43 43),(R (R Z5752 u63 63) u127 127),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3119,(R Z6720 u24 24),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z589 76),(R Z4922 u91 91),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1658,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1658,Z1658⟩,⟨Z2472,(R Z5986 u24 24),Z2472,Z2472⟩,⟨Z3446,Z6894,Z3446,Z3446⟩⟩,⟨⟨Z800,Z5036,Z800,Z800⟩,⟨(R u98 Z1855 98),(R (R Z5490 u91 91) u117 117),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2660,Z6316,Z2660,Z2660⟩,⟨Z3671,Z7073,Z3671,Z3671⟩⟩,⟨⟨Z1054,(R Z5132 u84 84),Z1054,Z1054⟩,⟨(R u71 Z2019 71),Z5602,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2851 u63 63),(R Z6510 u24 24),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3862,(R Z7448 u28 28),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,Z7469,(R u1 Z5 1)⟩,⟨(R Z1075 u117 117),(R Z5138 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2030,(R Z5613 u117 117),Z2030,Z2030⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6516 u24 24),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z291,Z4440,(R Z7701 u24 24),Z291⟩,⟨(R Z1363 u28 28),Z5262,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2273 107),(R (R Z5767 u63 63) u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6733,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z602,(R (R Z4936 u63 63) u127 127),Z602,Z602⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5375 u90 90),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2482,Z6001,Z2482,Z2482⟩,⟨Z3458,Z6899,Z3458,Z3458⟩⟩,⟨⟨Z811,Z5042,Z811,Z811⟩,⟨(R u98 Z1860 98),(R (R (R Z5498 u63 63) u91 91) u127 127),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2665,Z6332,Z2665,Z2665⟩,⟨Z3690,(R Z7097 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4107 u117 117),(R Z7520 u24 24),(R u1 Z36 1)⟩,⟨Z1118,(R (R Z5168 u84 84) u117 117),Z1118,Z1118⟩,⟨(R Z2079 u120 120),(R Z5648 u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2947 57),(R Z6550 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z4584,(R Z7754 u28 28),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨Z1496,Z5296,Z1496,Z1496⟩,⟨Z2308,(R Z5819 u117 117),Z2308,Z2308⟩,⟨(R u126 Z3206 126),Z6806,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z654,(R Z4959 u91 91),Z654,Z654⟩,⟨(R u98 Z1754 98),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2505,(R Z6058 u24 24),Z2505,Z2505⟩,⟨Z3519,Z6937,Z3519,Z3519⟩⟩,⟨⟨Z864,(R Z5071 u84 84),Z864,Z864⟩,⟨Z1908,Z5525,Z1908,Z1908⟩,⟨(R u56 Z2684 56),Z6380,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3739,Z7300,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4248,(R Z7591 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2161 u34 34) u46 46),Z5691,(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨(R u121 Z2963 121),Z6600,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4689 u63 63) u127 127),Z7822,(R u71 Z369 71)⟩,⟨(R Z1578 u63 63),(R (R Z5322 u90 90) u91 91),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2377 126),Z5845,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3333,(R Z6841 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z699,Z4983,Z699,Z699⟩,⟨(R u107 Z1793 107),(R Z5443 u91 91),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2584 u34 34),(R Z6126 u24 24),(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3579,(R Z6988 u24 24),Z3579,Z3579⟩⟩,⟨⟨Z922,(R (R Z5091 u84 84) u91 91),Z922,Z922⟩,⟨Z1954,Z5549,Z1954,Z1954⟩,⟨Z2726,Z6428,Z2726,Z2726⟩,⟨Z3783,(R Z7353 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4328 u91 91),(R Z7636 u24 24),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5221 u63 63) u91 91) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2232 107),(R (R Z5731 u63 63) u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6688,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u76 (R u75 Z577 75) 76),(R Z4908 u84 84),(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,⟨Z1641,(R Z5347 u90 90),Z1641,Z1641⟩,⟨(R (R Z2426 u43 43) u63 63),Z5930,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3384,Z6877,Z3384,Z3384⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5011 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1838,(R Z5467 u91 91),Z1838,Z1838⟩,⟨Z2630,Z6292,Z2630,Z2630⟩,⟨Z3619,(R Z7058 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R (R Z992 u24 24) u28 28),(R Z5115 u84 84),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u7 Z1992 7),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2789 62),Z6480,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3830,(R Z7400 u24 24),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3877,Z7481,(R u1 Z14 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5146 u84 84),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u56 Z2044 56),Z5626,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u56 (R Z2900 u24 24) 56) u64 64),(R Z6526 u24 24),(R (R u56 (R Z2900 u24 24) 56) u64 64),(R (R u56 (R Z2900 u24 24) 56) u64 64)⟩⟩,⟨⟨Z296,Z4487,(R Z7728 u24 24),Z296⟩,⟨(R u76 Z1439 76),(R (R Z5267 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z5772,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u62 Z3181 62),Z6764,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z615,(R Z4940 u90 90),Z615,Z615⟩,⟨(R u65 Z1703 65),(R Z5390 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2489,Z6012,Z2489,Z2489⟩,⟨Z3472,Z6920,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z825 1),(R Z5047 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,Z5509,Z1871,Z1871⟩,⟨Z2669,Z6342,Z2669,Z2669⟩,⟨Z3708,(R Z7124 u24 24),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4120 u63 63) u127 127),(R Z7526 u28 28),(R u1 Z41 1)⟩,⟨Z1125,(R Z5173 u84 84),Z1125,Z1125⟩,⟨Z2083,Z5656,Z2083,Z2083⟩,⟨(R u121 Z2951 121),(R Z6560 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4636 u117 117),(R Z7762 u28 28),(R u7 Z338 7)⟩,⟨(R u126 Z1530 126),(R (R Z5302 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2319 u46 46),Z5826,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3210 126),Z6812,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4964 u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u98 Z1758 98),(R Z5418 u91 91),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u57 Z2512 57),Z6076,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3530,Z6944,Z3530,Z3530⟩⟩,⟨⟨Z879,(R (R Z5075 u84 84) u90 90),Z879,Z879⟩,⟨(R Z1921 u117 117),Z5530,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2694,Z6392,Z2694,Z2694⟩,⟨Z3753,Z7306,Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z160,(R Z4264 u90 90),(R Z7595 u28 28),Z160⟩,⟨(R u71 Z1169 71),(R Z5197 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u98 Z2177 98),(R (R Z5697 u63 63) u127 127),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6644,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z459,(R (R Z4707 u63 63) u127 127),Z7828,Z459⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),(R Z5328 u90 90),(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,⟨(R u126 Z2386 126),(R (R Z5852 u63 63) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3341,(R Z6846 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z703,Z4989,Z703,Z703⟩,⟨(R u107 Z1808 107),(R Z5449 u91 91),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u98 Z2592 98),Z6244,(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3594,(R Z6997 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z940,(R (R Z5097 u84 84) u91 91),Z940,Z940⟩,⟨(R u98 Z1962 98),Z5561,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2740,Z6440,Z2740,Z2740⟩,⟨Z3792,(R Z7358 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4348 u91 91),(R Z7647 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5243 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2236 107),(R Z5739 u117 117),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6702,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 (R u75 Z581 75) 76),(R Z4914 u84 84),(R u76 (R u75 Z581 75) 76),(R u76 (R u75 Z581 75) 76)⟩,⟨Z1649,(R Z5353 u90 90),Z1649,Z1649⟩,⟨(R u107 Z2432 107),Z5970,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3390,Z6886,Z3390,Z3390⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5020 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u98 Z1846 98),(R (R (R Z5472 u63 63) u91 91) u127 127),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2642,Z6300,Z2642,Z2642⟩,⟨Z3645,Z7063,Z3645,Z3645⟩⟩,⟨⟨Z1032,(R Z5120 u84 84),Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z5591,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2816 126),(R (R Z6493 u24 24) u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3835,(R Z7424 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4052 u84 84),(R Z7490 u24 24),(R u65 Z20 65)⟩,⟨Z1103,(R Z5151 u84 84),Z1103,Z1103⟩,⟨Z2058,(R Z5634 u117 117),Z2058,Z2058⟩,⟨(R u57 Z2939 57),(R Z6532 u24 24),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4539 u117 117),(R Z7735 u28 28),(R u7 Z306 7)⟩,⟨Z1464,Z5275,Z1464,Z1464⟩,⟨Z2282,(R (R Z5778 u63 63) u127 127),Z2282,Z2282⟩,⟨(R u126 Z3198 126),(R Z6783 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z625,(R Z4947 u90 90),Z625,Z625⟩,⟨(R u98 Z1741 98),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2497,Z6028,Z2497,Z2497⟩,⟨Z3500,Z6926,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,Z5514,Z1888,Z1888⟩,⟨(R u56 Z2673 56),(R Z6359 u24 24),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3715,Z7163,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4184 u84 84),(R Z7568 u28 28),(R u65 Z64 65)⟩,⟨Z1129,(R Z5178 u84 84),Z1129,Z1129⟩,⟨(R u121 Z2117 121),(R (R Z5662 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2955 121),Z6576,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4659 u117 117),Z7778,(R u71 Z361 71)⟩,⟨(R u126 Z1542 126),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2334,(R (R Z5831 u63 63) u127 127),Z2334,Z2334⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6818 u24 24),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z680,Z4969,Z680,Z680⟩,⟨(R u98 Z1762 98),(R Z5424 u91 91),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R u121 Z2541 121),Z6092,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,(R Z6961 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z909,(R (R Z5080 u84 84) u90 90),Z909,Z909⟩,⟨Z1928,Z5536,Z1928,Z1928⟩,⟨(R Z2713 u120 120),Z6404,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3759,(R Z7333 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4288 u90 90),Z7621,(R Z165 u12 12)⟩,⟨(R u71 Z1175 71),(R (R Z5204 u90 90) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 (R u75 Z2219 75) 107),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u107 (R u75 Z2219 75) 107),(R u107 (R u75 Z2219 75) 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6656,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4719 u63 63) u117 117) u127 127),Z7842,(R u76 Z477 76)⟩,⟨Z1606,(R Z5334 u90 90),Z1606,Z1606⟩,⟨(R u126 Z2393 126),(R Z5858 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3355,Z6854,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z714 7),Z4996,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1824,(R Z5454 u91 91),Z1824,Z1824⟩,⟨(R u98 Z2605 98),(R Z6256 u28 28),(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3609,Z7021,Z3609,Z3609⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5102 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u98 Z1969 98),Z5566,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2772,Z6448,Z2772,Z2772⟩,⟨Z3803,Z7366,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z268,(R (R (R Z4367 u63 63) u91 91) u127 127),(R (R Z7691 u24 24) u28 28),Z268⟩,⟨Z1296,Z5248,Z1296,Z1296⟩,⟨Z2256,(R (R Z5746 u63 63) u127 127),Z2256,Z2256⟩,⟨Z3115,Z6713,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z586 76),(R Z4919 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1655,(R Z5358 u90 90),Z1655,Z1655⟩,⟨Z2459,Z5977,Z2459,Z2459⟩,⟨Z3420,(R Z6890 u24 24),Z3420,Z3420⟩⟩,⟨⟨(R u76 Z797 76),(R Z5032 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1850,(R (R (R Z5487 u63 63) u91 91) u127 127),Z1850,Z1850⟩,⟨Z2649,(R Z6311 u28 28),Z2649,Z2649⟩,⟨Z3656,Z7069,Z3656,Z3656⟩⟩,⟨⟨Z1049,(R Z5127 u84 84),Z1049,Z1049⟩,⟨(R u71 Z2013 71),(R (R Z5597 u63 63) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u56 Z2826 56),(R Z6500 u24 24),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3859,(R Z7444 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4084,(R Z7513 u24 24),(R u65 Z30 65)⟩,⟨Z1113,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1113,Z1113⟩,⟨Z2071,Z5641,Z2071,Z2071⟩,⟨(R u57 Z2943 57),(R Z6542 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4552 u63 63) u127 127),(R Z7749 u28 28),(R u71 Z322 71)⟩,⟨Z1485,(R Z5288 u117 117),Z1485,Z1485⟩,⟨(R u76 Z2286 76),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3202 126),Z6791,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z649 u79 79),(R Z4954 u91 91),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u98 Z1749 98),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2501,Z6044,Z2501,Z2501⟩,⟨Z3509,Z6932,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z853 65),(R Z5063 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,Z5519,Z1897,Z1897⟩,⟨(R u56 Z2679 56),Z6366,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3732,Z7294,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4196 u91 91),(R Z7584 u24 24),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u7 Z1146 7),(R (R Z5183 u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R (R Z5671 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u121 Z2959 121),Z6585,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4672 u63 63) u127 127),Z7788,(R u71 Z365 71)⟩,⟨Z1554,(R (R Z5317 u90 90) u91 91),Z1554,Z1554⟩,⟨Z2344,(R Z5839 u117 117),Z2344,Z2344⟩,⟨Z3323,(R Z6830 u24 24),Z3323,Z3323⟩⟩,⟨⟨Z689,(R Z4975 u117 117),Z689,Z689⟩,⟨(R Z1787 u43 43),(R Z5432 u91 91),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2560,Z6108,Z2560,Z2560⟩,⟨Z3570,Z6978,Z3570,Z3570⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5086 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1949 u34 34) u46 46),(R (R Z5541 u63 63) u127 127),(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6410 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3776,Z7339,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R Z4311 u63 63) u90 90) u127 127),Z7626,(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1229 u84 84),(R Z5211 u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 (R u75 Z2224 75) 107),(R Z5713 u117 117),(R u107 (R u75 Z2224 75) 107),(R u107 (R u75 Z2224 75) 107)⟩,⟨(R u57 Z3022 57),Z6672,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 (R u75 Z573 75) 76),(R Z4904 u84 84),Z7848,(R u76 (R u75 Z573 75) 76)⟩,⟨Z1634,(R Z5342 u90 90),Z1634,Z1634⟩,⟨Z2405,(R (R Z5868 u63 63) u127 127),Z2405,Z2405⟩,⟨Z3375,Z6868,Z3375,Z3375⟩⟩,⟨⟨Z758,Z5005,Z758,Z758⟩,⟨Z1828,(R Z5462 u91 91),Z1828,Z1828⟩,⟨Z2619,Z6274,Z2619,Z2619⟩,⟨Z3614,Z7036,Z3614,Z3614⟩⟩,⟨⟨Z973,(R Z5108 u84 84),Z973,Z973⟩,⟨(R u7 Z1984 7),(R (R Z5576 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2781 62),Z6460,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3824,Z7384,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z287,(R Z4408 u117 117),(R (R Z7695 u24 24) u28 28),Z287⟩,⟨(R (R Z1314 u28 28) u30 30),Z5256,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2269 107),Z5761,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3120,Z6725,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z591 76),Z4927,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1659,(R Z5366 u90 90),Z1659,Z1659⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5988 u24 24),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3451,Z6895,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z801 76),Z5037,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u98 Z1856 98),(R Z5492 u91 91),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2661,Z6322,Z2661,Z2661⟩,⟨Z3672,Z7075,Z3672,Z3672⟩⟩,⟨⟨Z1060,(R Z5133 u84 84),Z1060,Z1060⟩,⟨(R u71 Z2021 71),(R Z5604 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6512 u24 24),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3863,(R Z7449 u28 28),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,Z7470,(R u1 Z6 1)⟩,⟨Z1076,(R Z5141 u84 84),Z1076,Z1076⟩,⟨(R u56 Z2038 56),Z5615,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 Z2881 56),(R Z6518 u24 24),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z293,Z4464,(R Z7702 u24 24),Z293⟩,⟨(R (R Z1364 u11 11) u28 28),Z5263,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u107 Z2274 107),Z5768,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6737 u24 24),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z603,(R (R Z4937 u90 90) u91 91),Z603,Z603⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5376 u90 90),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2485,Z6004,Z2485,Z2485⟩,⟨Z3469,Z6900,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z814 1),(R Z5043 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1862,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1862,Z1862⟩,⟨Z2666,Z6334,Z2666,Z2666⟩,⟨Z3691,Z7114,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4108 u117 117),(R Z7521 u24 24),(R u1 Z37 1)⟩,⟨Z1121,(R Z5170 u84 84),Z1121,Z1121⟩,⟨(R Z2080 u120 120),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2948 57),(R Z6552 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z334,(R (R Z4587 u63 63) u127 127),(R Z7759 u28 28),Z334⟩,⟨Z1497,(R (R Z5297 u63 63) u127 127),Z1497,Z1497⟩,⟨Z2310,Z5821,Z2310,Z2310⟩,⟨(R u126 Z3207 126),(R Z6808 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z657,(R Z4960 u91 91),Z657,Z657⟩,⟨(R u98 Z1755 98),(R (R Z5413 u90 90) u117 117),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2506,(R Z6060 u24 24),Z2506,Z2506⟩,⟨Z3521,Z6939,Z3521,Z3521⟩⟩,⟨⟨Z866,(R (R (R Z5072 u63 63) u84 84) u127 127),Z866,Z866⟩,⟨(R Z1918 u117 117),Z5526,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u56 Z2685 56),Z6382,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3741,Z7301,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4251 u63 63) u127 127),(R Z7592 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2162 u34 34) u46 46),(R (R Z5692 u63 63) u127 127),(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨(R u121 Z2964 121),Z6632,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4691 u63 63) u127 127),Z7823,(R u71 Z370 71)⟩,⟨(R Z1579 u63 63),(R (R (R Z5323 u90 90) u91 91) u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2380 126),(R (R Z5846 u63 63) u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3335,(R Z6843 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z700,Z4984,Z700,Z700⟩,⟨(R u107 Z1796 107),(R Z5444 u91 91),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2585 u34 34),Z6168,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3589,(R Z6990 u24 24),Z3589,Z3589⟩⟩,⟨⟨Z924,(R (R Z5092 u84 84) u91 91),Z924,Z924⟩,⟨(R u98 Z1955 98),(R (R Z5550 u63 63) u127 127),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2729,Z6430,Z2729,Z2729⟩,⟨Z3784,(R Z7355 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4332 u91 91),(R Z7639 u24 24),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5231 u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 (R u75 Z2233 75) 107),(R Z5734 u117 117),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨Z3071,Z6690,Z3071,Z3071⟩⟩,⟨⟨(R u76 (R u75 Z578 75) 76),(R Z4909 u84 84),(R u76 (R u75 Z578 75) 76),(R u76 (R u75 Z578 75) 76)⟩,⟨Z1642,(R Z5350 u90 90),Z1642,Z1642⟩,⟨(R (R Z2427 u43 43) u63 63),Z5947,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3385,Z6879,Z3385,Z3385⟩⟩,⟨⟨(R Z780 u12 12),Z5015,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1839 u34 34),(R Z5468 u91 91),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2632,Z6294,Z2632,Z2632⟩,⟨Z3620,Z7059,Z3620,Z3620⟩⟩,⟨⟨(R (R Z995 u24 24) u28 28),(R Z5116 u84 84),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u7 Z1993 7),(R (R Z5586 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2790 62),Z6484,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3831,(R Z7412 u24 24),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,Z7484,(R u1 Z16 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R (R Z5147 u63 63) u84 84) u127 127),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u56 Z2047 56),(R Z5628 u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u56 (R Z2902 u24 24) 56) u64 64),(R Z6527 u24 24),(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩⟩,⟨⟨Z297,Z4508,(R Z7729 u24 24),Z297⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5270,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R Z5773 u63 63) u127 127),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6769 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z618,(R Z4944 u90 90),Z618,Z618⟩,⟨(R u65 Z1704 65),(R Z5391 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2490,Z6020,Z2490,Z2490⟩,⟨Z3475,(R Z6922 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z827 1),Z5049,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1874,Z5510,Z1874,Z1874⟩,⟨Z2670,Z6348,Z2670,Z2670⟩,⟨Z3710,(R Z7126 u24 24),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4168 u84 84),(R Z7527 u28 28),(R u1 Z43 1)⟩,⟨Z1126,(R (R Z5174 u84 84) u117 117),Z1126,Z1126⟩,⟨(R u57 Z2089 57),Z5658,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2952 121),(R Z6562 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4644,(R Z7764 u28 28),(R u7 Z339 7)⟩,⟨(R u126 Z1535 126),(R Z5303 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2320 u46 46),(R (R Z5827 u63 63) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3302 126),Z6814,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4965 u63 63) u91 91) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u98 Z1759 98),(R Z5419 u91 91),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R u57 Z2518 57),Z6080,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,Z6954,Z3531,Z3531⟩⟩,⟨⟨Z882,(R (R Z5076 u84 84) u90 90),Z882,Z882⟩,⟨(R Z1922 u117 117),(R (R Z5531 u63 63) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2695,Z6394,Z2695,Z2695⟩,⟨Z3754,(R Z7310 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4272 u90 90),(R Z7596 u28 28),(R Z162 u12 12)⟩,⟨(R u71 Z1171 71),(R Z5198 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u98 Z2180 98),Z5700,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6646,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z460,(R (R Z4708 u63 63) u127 127),Z7832,Z460⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5330 u90 90),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u126 Z2388 126),(R Z5853 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3351,Z6849,Z3351,Z3351⟩⟩,⟨⟨Z704,(R (R Z4990 u63 63) u127 127),Z704,Z704⟩,⟨(R Z1814 u67 67),(R (R Z5450 u91 91) u117 117),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u98 Z2596 98),Z6248,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3595,Z7005,Z3595,Z3595⟩⟩,⟨⟨Z941,(R (R (R Z5098 u84 84) u91 91) u117 117),Z941,Z941⟩,⟨(R u98 Z1963 98),(R Z5562 u117 117),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2741,Z6442,Z2741,Z2741⟩,⟨Z3793,(R Z7360 u28 28),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4355 u91 91) u117 117),(R Z7648 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1248 57),Z5245,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z5741,Z2242,Z2242⟩,⟨(R (R Z3097 u28 28) u64 64),Z6708,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 (R u75 Z582 75) 76),(R Z4915 u84 84),(R u76 (R u75 Z582 75) 76),(R u76 (R u75 Z582 75) 76)⟩,⟨Z1650,(R Z5355 u90 90),Z1650,Z1650⟩,⟨(R u107 Z2438 107),Z5972,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3412,Z6887,Z3412,Z3412⟩⟩,⟨⟨(R Z784 u12 12),Z5029,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u98 Z1847 98),(R Z5481 u91 91),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2645,Z6304,Z2645,Z2645⟩,⟨Z3647,Z7064,Z3647,Z3647⟩⟩,⟨⟨Z1044,(R Z5121 u84 84),Z1044,Z1044⟩,⟨(R u71 Z2007 71),Z5592,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2818 126),(R (R Z6494 u24 24) u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3837,Z7425,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4060 u90 90),(R Z7491 u28 28),(R u65 Z22 65)⟩,⟨Z1105,(R Z5152 u84 84),Z1105,Z1105⟩,⟨Z2061,Z5636,Z2061,Z2061⟩,⟨(R u57 Z2940 57),(R Z6534 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4540 u117 117),(R Z7736 u28 28),(R u7 Z317 7)⟩,⟨(R Z1469 u30 30),(R (R Z5276 u63 63) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u76 Z2283 76),(R Z5779 u117 117),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3199 126),Z6786,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z635,(R Z4950 u90 90),Z635,Z635⟩,⟨(R u98 Z1743 98),(R Z5397 u90 90),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2498,Z6030,Z2498,Z2498⟩,⟨Z3501,Z6927,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5056 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z5515,Z1893,Z1893⟩,⟨Z2675,(R Z6360 u24 24),Z2675,Z2675⟩,⟨Z3725,Z7165,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R Z7578 u24 24) u28 28),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u7 Z1141 7),(R (R Z5179 u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5665,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2956 121),Z6580,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4660 u117 117),Z7780,(R u71 Z362 71)⟩,⟨(R u126 Z1546 126),(R (R Z5312 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2336,(R Z5833 u117 117),Z2336,Z2336⟩,⟨Z3318,(R Z6819 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z681,Z4971,Z681,Z681⟩,⟨(R u98 Z1763 98),(R Z5425 u91 91),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R u121 Z2542 121),Z6094,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,Z6970,Z3566,Z3566⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5081 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1934,Z5537,Z1934,Z1934⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6406 u24 24),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3762,Z7334,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4291 u90 90),Z7622,(R Z166 u12 12)⟩,⟨Z1177,(R Z5206 u90 90),Z1177,Z1177⟩,⟨(R u107 Z2220 107),(R (R Z5707 u63 63) u127 127),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6660,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z4720 u63 63) u117 117) u127 127),Z7844,(R u76 Z479 76)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R Z5339 u63 63) u90 90) u127 127),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2394 126),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3359,Z6864,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),Z4997,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,(R Z5457 u91 91),Z1825,Z1825⟩,⟨Z2608,Z6260,Z2608,Z2608⟩,⟨Z3610,Z7023,Z3610,Z3610⟩⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5103 u84 84),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1974,Z5570,Z1974,Z1974⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6450 u24 24),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3805,Z7367,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z269,(R (R (R Z4368 u63 63) u91 91) u127 127),(R (R Z7692 u24 24) u28 28),Z269⟩,⟨(R (R Z1310 u28 28) u30 30),Z5251,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2259,(R Z5748 u117 117),Z2259,Z2259⟩,⟨Z3117,Z6715,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1656,(R (R Z5359 u90 90) u117 117),Z1656,Z1656⟩,⟨Z2461,Z5980,Z2461,Z2461⟩,⟨Z3441,(R Z6891 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z798,Z5034,Z798,Z798⟩,⟨Z1851,(R Z5488 u91 91),Z1851,Z1851⟩,⟨Z2657,(R Z6312 u28 28),Z2657,Z2657⟩,⟨Z3663,(R Z7071 u24 24),Z3663,Z3663⟩⟩,⟨⟨Z1050,(R Z5128 u84 84),Z1050,Z1050⟩,⟨(R u71 Z2016 71),Z5598,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u56 Z2829 56),(R Z6506 u24 24),(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3860,(R Z7446 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4092,(R Z7515 u24 24),(R u65 Z33 65)⟩,⟨Z1114,(R Z5165 u84 84),Z1114,Z1114⟩,⟨Z2074,(R (R Z5642 u63 63) u127 127),Z2074,Z2074⟩,⟨(R u57 Z2944 57),(R Z6544 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4564,(R Z7750 u28 28),(R u71 Z325 71)⟩,⟨Z1487,(R (R Z5291 u63 63) u127 127),Z1487,Z1487⟩,⟨(R u76 Z2287 76),(R (R Z5788 u63 63) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3203 126),(R Z6795 u24 24),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z651 u73 73) u79 79),(R Z4955 u91 91),(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨(R u98 Z1750 98),(R Z5403 u90 90),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2502,Z6048,Z2502,Z2502⟩,⟨Z3512,Z6933,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z854 65),(R Z5066 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1898,(R (R Z5520 u63 63) u127 127),Z1898,Z1898⟩,⟨Z2680,Z6368,Z2680,Z2680⟩,⟨Z3733,(R Z7296 u24 24),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4212,(R Z7586 u24 24),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),(R Z5185 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2140,(R Z5683 u117 117),Z2140,Z2140⟩,⟨(R u121 Z2960 121),Z6588,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4679 u117 117),Z7791,(R u71 Z366 71)⟩,⟨Z1558,(R (R Z5319 u90 90) u91 91),Z1558,Z1558⟩,⟨Z2345,Z5841,Z2345,Z2345⟩,⟨Z3326,(R Z6835 u24 24),Z3326,Z3326⟩⟩,⟨⟨Z692,Z4977,Z692,Z692⟩,⟨Z1788,(R Z5436 u91 91),Z1788,Z1788⟩,⟨Z2573,Z6112,Z2573,Z2573⟩,⟨Z3572,(R (R Z6982 u24 24) u28 28),Z3572,Z3572⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1950 u34 34) u46 46),Z5543,(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6412 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3778,(R Z7344 u24 24),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4312 u63 63) u90 90) u127 127),Z7632,Z194⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5215 u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 Z2226 107),Z5715,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u57 Z3033 57),Z6675,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 (R u75 Z574 75) 76),(R (R Z4905 u84 84) u90 90),Z7849,(R u76 (R u75 Z574 75) 76)⟩,⟨Z1637,(R Z5344 u90 90),Z1637,Z1637⟩,⟨(R (R Z2422 u43 43) u63 63),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3376,Z6872,Z3376,Z3376⟩⟩,⟨⟨Z768,Z5007,Z768,Z768⟩,⟨Z1835,(R (R (R Z5463 u63 63) u91 91) u127 127),Z1835,Z1835⟩,⟨Z2620,Z6276,Z2620,Z2620⟩,⟨Z3615,Z7053,Z3615,Z3615⟩⟩,⟨⟨Z974,(R (R Z5111 u84 84) u117 117),Z974,Z974⟩,⟨(R u7 Z1986 7),(R Z5577 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6468,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3826,Z7388,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z288,Z4416,(R (R Z7696 u24 24) u28 28),Z288⟩,⟨Z1352,(R (R Z5257 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u107 Z2270 107),Z5762,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3121,Z6727,Z3121,Z3121⟩⟩,⟨⟨(R u76 Z592 76),Z4931,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1672 1),(R (R Z5369 u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5990 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3452,Z6896,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z802 76),(R Z5038 u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u98 Z1857 98),(R (R (R Z5493 u63 63) u91 91) u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2662,Z6324,Z2662,Z2662⟩,⟨Z3675,Z7077,Z3675,Z3675⟩⟩,⟨⟨(R Z1072 u117 117),(R (R Z5134 u84 84) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2022 71),Z5606,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6513 u24 24),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3864,Z7456,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,Z7472,(R u1 Z7 1)⟩,⟨Z1082,(R Z5142 u84 84),Z1082,Z1082⟩,⟨Z2041,(R (R Z5616 u63 63) u127 127),Z2041,Z2041⟩,⟨(R u56 Z2884 56),(R Z6519 u24 24),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z294,(R (R Z4467 u63 63) u127 127),(R Z7703 u24 24),Z294⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z5264 u117 117),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z5769,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6743,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z606,(R Z4938 u90 90),Z606,Z606⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5380 u90 90),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2486,Z6008,Z2486,Z2486⟩,⟨Z3470,Z6918,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z817 1),Z5045,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1863,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z1863,Z1863⟩,⟨(R u56 Z2667 56),Z6338,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3696,(R (R Z7118 u24 24) u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4116,(R Z7522 u28 28),(R u1 Z38 1)⟩,⟨Z1123,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1123,Z1123⟩,⟨(R Z2081 u120 120),(R (R Z5652 u63 63) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2949 121),(R Z6556 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4588 u63 63) u127 127),(R Z7760 u28 28),(R u7 Z335 7)⟩,⟨Z1498,(R Z5299 u117 117),Z1498,Z1498⟩,⟨(R Z2316 u46 46),(R (R Z5822 u63 63) u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3208 126),Z6809,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z663,(R Z4961 u91 91),Z663,Z663⟩,⟨(R u98 Z1756 98),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2507,(R Z6062 u28 28),Z2507,Z2507⟩,⟨Z3524,Z6941,Z3524,Z3524⟩⟩,⟨⟨Z875,(R (R (R Z5073 u84 84) u90 90) u91 91),Z875,Z875⟩,⟨Z1919,Z5527,Z1919,Z1919⟩,⟨Z2686,Z6384,Z2686,Z2686⟩,⟨Z3750,Z7302,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4252 u63 63) u127 127),(R Z7593 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5193 u90 90) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u98 Z2171 98),Z5693,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2965,Z6636,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z392 1),(R Z4696 u117 117),Z7825,(R u1 Z392 1)⟩,⟨Z1581,(R (R (R (R Z5326 u63 63) u90 90) u91 91) u127 127),Z1581,Z1581⟩,⟨(R u126 Z2382 126),(R Z5848 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3337,(R Z6844 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z701,Z4985,Z701,Z701⟩,⟨(R u107 Z1799 107),(R Z5446 u91 91),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2586 u34 34),Z6236,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3591,(R Z6992 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z926,(R (R Z5095 u84 84) u91 91),Z926,Z926⟩,⟨(R u98 Z1957 98),Z5559,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2732,Z6432,Z2732,Z2732⟩,⟨Z3786,(R Z7356 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4340 u91 91),(R Z7641 u24 24),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,(R (R Z5234 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u107 (R u75 Z2234 75) 107),Z5736,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨(R Z3092 u64 64),Z6692,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 (R u75 Z579 75) 76),(R Z4911 u84 84),(R u76 (R u75 Z579 75) 76),(R u76 (R u75 Z579 75) 76)⟩,⟨Z1643,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1643,Z1643⟩,⟨(R u107 Z2428 107),Z5956,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3386,Z6883,Z3386,Z3386⟩⟩,⟨⟨(R Z781 u12 12),Z5016,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1844 u34 34),(R (R Z5469 u91 91) u117 117),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2635,Z6296,Z2635,Z2635⟩,⟨Z3642,Z7061,Z3642,Z3642⟩⟩,⟨⟨(R (R Z996 u24 24) u28 28),(R Z5117 u84 84),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u7 Z1995 7),Z5587,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2792 62),Z6488,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3832,(R Z7413 u28 28),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3879,Z7486,(R u1 Z17 1)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5149 u84 84),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2052,(R (R Z5631 u63 63) u127 127),Z2052,Z2052⟩,⟨(R (R u56 (R Z2904 u24 24) 56) u64 64),(R Z6528 u24 24),(R (R u56 (R Z2904 u24 24) 56) u64 64),(R (R u56 (R Z2904 u24 24) 56) u64 64)⟩⟩,⟨⟨Z298,(R (R Z4511 u63 63) u127 127),(R Z7732 u24 24),Z298⟩,⟨Z1447,Z5271,Z1447,Z1447⟩,⟨Z2280,(R Z5775 u117 117),Z2280,Z2280⟩,⟨(R u126 Z3195 126),Z6772,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z620,(R Z4945 u90 90),Z620,Z620⟩,⟨(R u98 Z1739 98),(R (R Z5393 u90 90) u117 117),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2491,Z6022,Z2491,Z2491⟩,⟨Z3489,Z6923,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5050 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1876,Z5511,Z1876,Z1876⟩,⟨(R u56 Z2671 56),Z6356,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3712,(R Z7128 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4172 u84 84),(R Z7529 u28 28),(R u65 Z62 65)⟩,⟨Z1127,(R Z5176 u84 84),Z1127,Z1127⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5659 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2953 121),(R Z6568 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4647 u63 63) u127 127),(R Z7768 u28 28),(R u7 Z341 7)⟩,⟨(R u126 Z1536 126),(R (R Z5306 u63 63) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2323,(R Z5828 u117 117),Z2323,Z2323⟩,⟨(R u126 Z3303 126),Z6816,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4966,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u98 Z1760 98),(R Z5421 u91 91),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R u57 Z2524 57),Z6081,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3534,Z6957,Z3534,Z3534⟩⟩,⟨⟨Z887,(R (R Z5077 u84 84) u90 90),Z887,Z887⟩,⟨(R Z1923 u117 117),Z5532,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2700,Z6395,Z2700,Z2700⟩,⟨Z3756,Z7316,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4276 u90 90),Z7612,(R Z163 u12 12)⟩,⟨(R u71 Z1172 71),(R Z5201 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2185,(R (R Z5701 u63 63) u127 127),Z2185,Z2185⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6648,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4716 u117 117),Z7834,(R Z461 u12 12)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),(R Z5332 u90 90),(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,⟨(R u126 Z2390 126),Z5855,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3352,Z6851,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z707 7),Z4992,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,(R Z5452 u91 91),Z1818,Z1818⟩,⟨(R u98 Z2598 98),(R Z6252 u24 24),(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3596,Z7016,Z3596,Z3596⟩⟩,⟨⟨Z956,(R (R Z5100 u84 84) u91 91),Z956,Z956⟩,⟨Z1966,Z5564,Z1966,Z1966⟩,⟨Z2743,Z6443,Z2743,Z2743⟩,⟨Z3795,(R Z7361 u28 28),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4356 u91 91) u117 117),(R (R Z7688 u24 24) u28 28),Z247⟩,⟨(R u121 Z1279 121),(R (R Z5246 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,(R (R Z5742 u63 63) u127 127),Z2253,Z2253⟩,⟨Z3102,Z6710,Z3102,Z3102⟩⟩,⟨⟨(R u76 Z583 76),(R Z4916 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1652,(R Z5356 u90 90),Z1652,Z1652⟩,⟨(R (R Z2451 u79 79) u127 127),Z5974,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3413,Z6888,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z795 76),Z5030,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u98 Z1848 98),(R Z5482 u91 91),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2646,(R Z6306 u24 24),Z2646,Z2646⟩,⟨Z3649,Z7067,Z3649,Z3649⟩⟩,⟨⟨Z1046,(R (R Z5123 u84 84) u117 117),Z1046,Z1046⟩,⟨(R u71 Z2010 71),(R Z5594 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6495 u24 24) u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3854,(R (R Z7434 u24 24) u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4064 u91 91),Z7500,(R u65 Z23 65)⟩,⟨Z1106,(R (R Z5153 u84 84) u117 117),Z1106,Z1106⟩,⟨Z2067,(R (R Z5637 u63 63) u127 127),Z2067,Z2067⟩,⟨(R u57 Z2941 57),(R Z6535 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4548,(R Z7737 u28 28),(R u71 Z318 71)⟩,⟨(R Z1470 u30 30),Z5285,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u76 Z2284 76),(R (R Z5782 u63 63) u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3200 126),Z6788,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z646 u73 73) u79 79),(R (R (R Z4951 u63 63) u90 90) u127 127),(R (R Z646 u73 73) u79 79),(R (R Z646 u73 73) u79 79)⟩,⟨(R u98 Z1744 98),(R Z5398 u90 90),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2499,Z6032,Z2499,Z2499⟩,⟨Z3503,Z6928,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5057 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,Z5516,Z1894,Z1894⟩,⟨(R u56 Z2677 56),(R Z6362 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3727,Z7172,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7579 u24 24),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),(R Z5181 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5668 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2957 121),Z6581,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4669 u63 63) u127 127),Z7783,(R u71 Z363 71)⟩,⟨(R Z1547 u90 90),(R (R Z5315 u90 90) u91 91),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2339,(R (R (R Z5834 u63 63) u117 117) u127 127),Z2339,Z2339⟩,⟨Z3319,Z6822,Z3319,Z3319⟩⟩,⟨⟨Z683,Z4972,Z683,Z683⟩,⟨(R u98 Z1764 98),(R (R (R Z5430 u63 63) u91 91) u127 127),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R u121 Z2547 121),Z6095,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,(R Z6972 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5082 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1945 u34 34) u46 46),(R Z5538 u117 117),(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6407 u24 24),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3763,Z7337,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4300 u90 90) u117 117),Z7623,(R u76 Z182 76)⟩,⟨Z1210,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1210,Z1210⟩,⟨(R u107 (R u75 Z2222 75) 107),Z5710,(R u107 (R u75 Z2222 75) 107),(R u107 (R u75 Z2222 75) 107)⟩,⟨Z3018,Z6664,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4731 u63 63) u127 127),Z7845,(R u76 Z481 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5340 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2401,(R (R Z5862 u63 63) u127 127),Z2401,Z2401⟩,⟨Z3372,Z6865,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),Z5000,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1826,(R Z5458 u91 91),Z1826,Z1826⟩,⟨Z2613,Z6268,Z2613,Z2613⟩,⟨Z3611,Z7029,Z3611,Z3611⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z5105 u84 84),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1977,(R (R Z5571 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u62 Z2777 62),(R Z6452 u24 24),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3806,Z7369,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z270,Z4392,(R (R Z7693 u24 24) u28 28),Z270⟩,⟨(R (R Z1311 u28 28) u30 30),Z5253,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2264 u12 12) u43 43),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3118,Z6716,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z588 76),(R Z4921 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1657,(R Z5361 u90 90),Z1657,Z1657⟩,⟨Z2463,Z5984,Z2463,Z2463⟩,⟨Z3443,Z6892,Z3443,Z3443⟩⟩,⟨⟨Z799,(R (R Z5035 u63 63) u127 127),Z799,Z799⟩,⟨Z1854,(R Z5489 u91 91),Z1854,Z1854⟩,⟨Z2658,Z6315,Z2658,Z2658⟩,⟨Z3665,(R Z7072 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z1051,(R Z5131 u84 84),Z1051,Z1051⟩,⟨(R u71 Z2018 71),Z5601,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u56 Z2832 56),(R Z6508 u24 24),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3861,(R Z7447 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z4096,(R Z7517 u24 24),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1115,(R Z5166 u84 84),Z1115,Z1115⟩,⟨(R Z2077 u120 120),Z5645,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2945 57),(R Z6546 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4575 u117 117),(R Z7752 u28 28),(R u71 Z326 71)⟩,⟨Z1490,Z5292,Z1490,Z1490⟩,⟨(R u76 Z2288 76),Z5817,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3204 126),(R Z6796 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z652,(R Z4956 u91 91),Z652,Z652⟩,⟨(R u98 Z1752 98),(R Z5406 u90 90),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2503,Z6052,Z2503,Z2503⟩,⟨Z3515,(R Z6935 u24 24),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z856 65),(R Z5067 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,Z5522,Z1899,Z1899⟩,⟨Z2681,Z6374,Z2681,Z2681⟩,⟨Z3737,(R Z7297 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4239 u117 117),(R Z7588 u28 28),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u7 Z1149 7),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2157 u34 34) u46 46),(R (R Z5686 u63 63) u127 127),(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨(R u121 Z2961 121),Z6592,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4680 u117 117),Z7796,(R u71 Z367 71)⟩,⟨Z1565,(R (R Z5320 u90 90) u91 91),Z1565,Z1565⟩,⟨Z2346,(R (R Z5842 u63 63) u127 127),Z2346,Z2346⟩,⟨Z3328,(R Z6838 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z693,(R (R Z4978 u63 63) u127 127),Z693,Z693⟩,⟨(R Z1790 u43 43),(R Z5437 u91 91),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2581 u34 34),Z6114,(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3574,(R Z6983 u24 24),Z3574,Z3574⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5088 u84 84) u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u98 Z1951 98),Z5544,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2722,Z6416,Z2722,Z2722⟩,⟨Z3780,(R Z7348 u24 24),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4320 u91 91),(R (R Z7633 u24 24) u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5216 u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 (R u75 Z2228 75) 107),(R (R Z5716 u63 63) u127 127),(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R u121 Z3046 121),Z6678,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 (R u75 Z575 75) 76),(R (R Z4906 u84 84) u91 91),(R u76 (R u75 Z575 75) 76),(R u76 (R u75 Z575 75) 76)⟩,⟨Z1639,(R Z5345 u90 90),Z1639,Z1639⟩,⟨(R Z2423 u43 43),Z5899,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3380,Z6874,Z3380,Z3380⟩⟩,⟨⟨Z774,(R Z5008 u117 117),Z774,Z774⟩,⟨Z1836,(R Z5465 u91 91),Z1836,Z1836⟩,⟨Z2623,Z6284,Z2623,Z2623⟩,⟨Z3616,Z7054,Z3616,Z3616⟩⟩,⟨⟨Z980,(R Z5113 u84 84),Z980,Z980⟩,⟨(R u7 Z1987 7),(R (R Z5580 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6472,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3827,Z7390,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z289,(R (R Z4419 u63 63) u127 127),(R Z7698 u24 24),Z289⟩,⟨Z1359,Z5258,Z1359,Z1359⟩,⟨(R u107 Z2271 107),Z5763,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3124,Z6729,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z598 76),(R Z4933 u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u1 Z1674 1),(R Z5371 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5992 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3454,Z6897,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z803 76),Z5040,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u98 Z1858 98),(R (R Z5495 u91 91) u117 117),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2663,Z6328,Z2663,Z2663⟩,⟨Z3677,Z7078,Z3677,Z3677⟩⟩,⟨⟨(R Z1073 u117 117),(R Z5136 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2023 71),Z5610,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6514 u24 24),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3866,Z7457,Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37911 ok37911)
