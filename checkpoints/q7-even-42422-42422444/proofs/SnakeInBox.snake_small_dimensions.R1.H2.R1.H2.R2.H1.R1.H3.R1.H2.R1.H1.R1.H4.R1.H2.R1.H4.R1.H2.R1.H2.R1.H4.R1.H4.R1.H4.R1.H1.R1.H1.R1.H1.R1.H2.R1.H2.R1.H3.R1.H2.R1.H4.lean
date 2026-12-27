import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s33596 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918817891967991832) (lf 155653) (lf 155653)) (node (lf 130304007577771) (lf 1008922871206674484) (lf 130304007577771) (lf 130304007577771)) (node (lf 123159329734856) (lf 1026940570264436826) (lf 123159329734856) (lf 123159329734856)) (node (lf 3187075) (lf 8781650055176219508748) (lf 3187075) (lf 3187075))) (node (node (lf 253969) (lf 1026915279751708712) (lf 253969) (lf 253969)) (node (lf 136901614297241) (lf 8486484158687564480566) (lf 136901614297241) (lf 136901614297241)) (node (lf 745549) (lf 1130491477332590612) (lf 745549) (lf 745549)) (node (lf 3522875) (lf 1071944679627096096) (lf 3522875) (lf 3522875))) (node (node (lf 101715094462613) (lf 1117004865827602472) (lf 101715094462613) (lf 101715094462613)) (node (lf 5033730115) (lf 9150620990736868098106) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846502) (lf 134701180977188) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539327)) (node (node (lf 12013854883) (lf 8412616112101741101100) (lf 12013854883) (lf 12013854883)) (node (lf 114362699792580) (lf 8634085142770878251080) (lf 114362699792580) (lf 114362699792580)) (node (lf 1666396739890462770) (lf 1103496271471706186) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 102263037575179))) (node (node (node (lf 1089541) (lf 9150422813661565763608) (lf 1089541) (lf 1089541)) (node (lf 1564839) (lf 1117018059967332404) (lf 1564839) (lf 1564839)) (node (lf 5973385299) (lf 1117015861346893920) (lf 5973385299) (lf 5973385299)) (node (lf 3162383) (lf 1071938082557329428) (lf 3162383) (lf 3162383))) (node (node (lf 1543675923) (lf 136347495333928) (lf 1543675923) (lf 1543675923)) (node (lf 102816351084699) (lf 1053942376819408950) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338081) (lf 1130494776001740822) (lf 6510338081) (lf 6510338081)) (node (lf 3260743) (lf 909828291207708714) (lf 3260743) (lf 3260743))) (node (node (lf 10404368998033136959498) (lf 1035951066443415592) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125907571876035) (lf 8265060184905422045248) (lf 125907571876035) (lf 125907571876035)) (node (lf 6778593321) (lf 1130507971483648042) (lf 6778593321) (lf 6778593321)) (lf 123151745089547)) (node (node (lf 1026915284114751620) (lf 8265123224305089069100) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129207314768067) (lf 8634031101774372962380) (lf 129207314768067) (lf 129207314768067)) (node (lf 9224480056518695862450) (lf 828744803935240200) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1053954470104891403))) (node (node (node (lf 13221666949) (lf 8043699234030272217112) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 7379562420672666271798) (lf 1466419) (lf 1466419)) (node (lf 14966907031) (lf 1130494775062216712) (lf 14966907031) (lf 14966907031)) (node (lf 3178785) (lf 855766398478565398) (lf 3178785) (lf 3178785))) (node (node (lf 10268876947) (lf 954865381221548072) (lf 10268876947) (lf 10268876947)) (node (lf 69823216705591) (lf 8486403096093294919738) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181475939) (lf 1130500273828397082) (lf 7181475939) (lf 7181475939)) (node (lf 3424613) (lf 130854232637528) (lf 3424613) (lf 3424613))) (node (node (lf 103364428988556) (lf 954857684640104492) (lf 103364428988556) (lf 103364428988556)) (node (lf 8412670170696942895236) (lf 8634085138372831739968) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224444023324234301610) (lf 1130517867491098672) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1035922479140667403)) (node (node (lf 2751782921) (lf 1053936879261270060) (lf 2751782921) (lf 2751782921)) (node (lf 130306155323595) (lf 9150639015030982262860) (lf 130306155323595) (lf 130306155323595)) (node (lf 2039929) (lf 828759097586614280) (lf 2039929) (lf 2039929)) (lf 1035953265466703883))) (node (node (node (lf 109961364447364) (lf 8412724187497681911832) (lf 109961364447364) (lf 109961364447364)) (node (lf 11437512784544503578662) (lf 9150485880549023481910) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 1130488178260787212) (lf 1794139) (lf 1794139)) (node (lf 3522861) (lf 8781559990880253329434) (lf 3522861) (lf 3522861))) (node (node (lf 12282175639) (lf 105561572507688) (lf 12282175639) (lf 12282175639)) (node (lf 106115691389089) (lf 9150539925943575281722) (lf 106115691389089) (lf 106115691389089)) (node (lf 130307497435301) (lf 1130512368859136032) (lf 130307497435301) (lf 130307497435301)) (lf 3424627)) (node (node (lf 10625756950164884619280) (lf 8264979109117012951084) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 40136939708425) (lf 8633995070778330677320) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076833871) (lf 138001460691006) (lf 61030076833871) (lf 61030076833871)) (lf 864791188308672523)) (node (node (lf 129205167038635) (lf 1116998268757737524) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449747535) (lf 9150611997831264501844) (lf 7449747535) (lf 7449747535)) (node (lf 2105533) (lf 720652912099065868) (lf 2105533) (lf 2105533)) (lf 954846689523728408)))) (node (node (node (node (lf 286731) (lf 1026904284635496472) (lf 286731) (lf 286731)) (node (lf 130303739076749) (lf 116556688949300) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 9150639022727563657306) (lf 1728595) (lf 1728595)) (node (lf 3416479) (lf 7010438369321756573716) (lf 3416479) (lf 3416479))) (node (node (lf 9961593097067841011718) (lf 94566456066088) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1116998273120780440) (lf 8412724203990356328502) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1826911) (lf 1130500273425743892) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 8191102056431446442020) (lf 3350935) (lf 3350935))) (node (node (lf 88520954912905) (lf 1026937269984591912) (lf 88520954912905) (lf 88520954912905)) (node (lf 14161584323) (lf 1116994970625966138) (lf 14161584323) (lf 14161584323)) (node (lf 8121016421) (lf 138001058676774) (lf 8121016421) (lf 8121016421)) (lf 864774695634010123)) (node (node (lf 8338730055520019054755) (lf 900814491930394668) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114362699792520) (lf 8634103157169387765832) (lf 114362699792520) (lf 114362699792520)) (node (lf 2007251) (lf 1130534361910591562) (lf 2007251) (lf 2007251)) (lf 981890277923356683))) (node (node (node (lf 4630585349) (lf 9150449835259330035736) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 1117021358502264884) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 9150639028225121796196) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293455) (lf 8781370837496880168982) (lf 3293455) (lf 3293455))) (node (node (lf 10134659219) (lf 918834384642424872) (lf 10134659219) (lf 10134659219)) (node (lf 9224218816401005428890) (lf 7822284280641524072506) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288977) (lf 1130507970141470742) (lf 6510288977) (lf 6510288977)) (node (lf 3342667) (lf 909820589123387434) (lf 3342667) (lf 3342667))) (node (node (lf 14698111123) (lf 1035953265466703912) (lf 14698111123) (lf 14698111123)) (node (lf 117111747322053) (lf 8412670166292385923136) (lf 117111747322053) (lf 117111747322053)) (node (lf 8120770601) (lf 1130517867088445482) (lf 8120770601) (lf 8120770601)) (lf 128649974317067)) (node (node (lf 10846928731713944436742) (lf 9150566939844758159404) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 128657491853515) (lf 8412697194487219961932) (lf 128657491853515) (lf 128657491853515)) (node (lf 2023543) (lf 828750301493461000) (lf 2023543) (lf 2023543)) (lf 1035944469373550603))) (node (node (node (lf 319495) (lf 9150503878454858579992) (lf 319495) (lf 319495)) (node (lf 12550856883) (lf 8265006136212335362102) (lf 12550856883) (lf 12550856883)) (node (lf 135254024700054) (lf 138001058430984) (lf 135254024700054) (lf 135254024700054)) (node (lf 3211559) (lf 6272613645666841002010) (lf 3211559) (lf 3211559))) (node (node (lf 14295441557) (lf 1035930175722176552) (lf 14295441557) (lf 14295441557)) (node (lf 12953575611) (lf 7822338323837052616762) (lf 12953575611) (lf 12953575611)) (node (lf 15369789635) (lf 1130512368456482842) (lf 15369789635) (lf 15369789635)) (node (lf 3391851) (lf 1071971067906162768) (lf 3391851) (lf 3391851))) (node (node (lf 4228128799) (lf 7822239236948668891180) (lf 4228128799) (lf 4228128799)) (node (lf 12027628456416746422278) (lf 9150611986836148224064) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15906726093) (lf 1130534360165761072) (lf 15906726093) (lf 15906726093)) (lf 100059182432267)) (node (node (lf 3288670217) (lf 1008906378532012084) (lf 3288670217) (lf 3288670217)) (node (lf 130305886871693) (lf 8412697198885266473044) (lf 130305886871693) (lf 130305886871693)) (node (lf 1153058410315284664) (lf 1071957875511640072) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1053968763756265483))) (node (node (node (lf 352267) (lf 8634103130781108699160) (lf 352267) (lf 352267)) (node (lf 105015777091751) (lf 8265060179407863906358) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107586635) (lf 1130496974353940492) (lf 6107586635) (lf 6107586635)) (node (lf 3375413) (lf 6125057710773940551712) (lf 3375413) (lf 3375413))) (node (node (lf 18143619768341) (lf 1008916274136809512) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115557171361) (lf 8486484160886587736122) (lf 106115557171361) (lf 106115557171361)) (node (lf 9003074083391570215076) (lf 1130525562998865952) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408249)) (node (node (lf 12953329817) (lf 837764097147093036) (lf 12953329817) (lf 12953329817)) (node (lf 4899528713) (lf 8265096218100487585864) (lf 4899528713) (lf 4899528713)) (node (lf 16040935654) (lf 1130514570298343492) (lf 16040935654) (lf 16040935654)) (lf 1026920777309929483)) (node (node (lf 1053944578930204834) (lf 1026930672914726964) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6375989319) (lf 1035944470984310868) (lf 6375989319) (lf 6375989319)) (node (lf 1153058959936815292) (lf 765688908372852748) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 1035911484024356888)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7379517368183718068248) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488437388) (lf 1117012562409111604) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 8634103170363527299168) (lf 14295916739) (lf 14295916739)) (node (lf 3178761) (lf 8191120062033862934548) (lf 3178761) (lf 3178761))) (node (node (lf 5435957261) (lf 109955995041832) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 1008906380545622070) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 1130514567077117972) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3473729) (lf 8781442902787499622436) (lf 3473729) (lf 3473729))) (node (node (lf 6789122479188201341064) (lf 116556688949288) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15235375299) (lf 8265042170506912530496) (lf 15235375299) (lf 15235375299)) (node (lf 843817) (lf 1130514568285077542) (lf 843817) (lf 843817)) (lf 94560953106439)) (node (node (lf 55528894308389) (lf 9150503889449974857772) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979623499) (lf 1035937873914544200) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 1130534362313244752) (lf 2023635) (lf 2023635)) (lf 1053947873035026439))) (node (node (node (lf 9463472261) (lf 8043681219631762702360) (lf 9463472261) (lf 9463472261)) (node (lf 35737416605713) (lf 7527109351664846848054) (lf 35737416605713) (lf 35737416605713)) (node (lf 134154714497220) (lf 1117019159881777254) (lf 134154714497220) (lf 134154714497220)) (node (lf 3211543) (lf 7231916392896497319958) (lf 3211543) (lf 3211543))) (node (node (lf 10403111059) (lf 1026920777309929512) (lf 10403111059) (lf 10403111059)) (node (lf 1548475) (lf 8633941019886220738618) (lf 1548475) (lf 1548475)) (node (lf 141302345490593) (lf 1130517865746268182) (lf 141302345490593) (lf 141302345490593)) (node (lf 3539285) (lf 8781505959779352690736) (lf 3539285) (lf 3539285))) (node (node (lf 10805797005) (lf 1053968763756265512) (lf 10805797005) (lf 10805797005)) (node (lf 117111478853765) (lf 954868682575216704) (lf 117111478853765) (lf 117111478853765)) (node (lf 1630363545429098538) (lf 134702523875376) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 819749693805658123)) (node (node (lf 127005875298467) (lf 8634085127377715462188) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 981896877409255500) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800631) (lf 6493992579054663139336) (lf 8523800631) (lf 8523800631)) (lf 1117012562409111563))) (node (node (node (lf 79790579942186610048679940) (lf 8634031073187070640152) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12550824083) (lf 9150449851752004452406) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332377) (lf 1130514566271811592) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195179) (lf 7010528444612839030810) (lf 3195179) (lf 3195179))) (node (node (lf 1237015) (lf 900825483422728232) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 8633995063081749282874) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 1130525562596212762) (lf 15504007331) (lf 15504007331)) (lf 3285391)) (node (node (lf 6375596059) (lf 8486322023603420708908) (lf 6375596059) (lf 6375596059)) (node (lf 13490512067) (lf 9150639008433912496192) (lf 13490512067) (lf 13490512067)) (node (lf 15906480301) (lf 134704134553680) (lf 15906480301) (lf 15906480301)) (lf 116553870114827)) (node (node (lf 10994520700901422022666) (lf 1008908577555300404) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1062963875027697860) (lf 981901275455766612) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056427) (lf 6272568601973985820684) (lf 2056427) (lf 2056427)) (lf 136347898544139))) (node (node (node (lf 9887797105876965343236) (lf 1053925884144992280) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7010591510958326464662) (lf 8043735279319965663286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 1130514566540247052) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522869) (lf 8781442900588476366880) (lf 3522869) (lf 3522869))) (node (node (lf 48930482233367) (lf 1117002666804314152) (lf 48930482233367) (lf 48930482233367)) (node (lf 141300197695649) (lf 8412724206189379584058) (lf 141300197695649) (lf 141300197695649)) (node (lf 7449927719) (lf 1103478676735262756) (lf 7449927719) (lf 7449927719)) (lf 3187075)) (node (node (lf 123158188531864) (lf 8265006130714777223212) (lf 123158188531864) (lf 123158188531864)) (node (lf 5973352521) (lf 954873080621727816) (lf 5973352521) (lf 5973352521)) (node (lf 663601) (lf 1130534361507938372) (lf 663601) (lf 663601)) (lf 864793387331960839)) (node (node (lf 24741897609229) (lf 109959619084340) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523156041) (lf 8412724223781565628506) (lf 44535523156041) (lf 44535523156041)) (node (lf 1720444884563640382) (lf 8191147079233580695564) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 774702702281457688)))) (node (node (node (node (lf 1335443) (lf 7379535382582227583000) (lf 1335443) (lf 1335443)) (node (lf 1958065) (lf 1117015860944044084) (lf 1958065) (lf 1958065)) (node (lf 1728659) (lf 9150621011627589025888) (lf 1728659) (lf 1728659)) (node (lf 3178765) (lf 909808494495481876) (lf 3178765) (lf 3178765))) (node (node (lf 3288604689) (lf 123151745187880) (lf 3288604689) (lf 3288604689)) (node (lf 1414164371814563866) (lf 1026920779055136822) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15034212570) (lf 1130534358286712852) (lf 15034212570) (lf 15034212570)) (node (lf 3227973) (lf 7453277332776530870314) (lf 3227973) (lf 3227973))) (node (node (lf 828750302635278472) (lf 1053962166686400552) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 55531042086981) (lf 9150485886046581620800) (lf 55531042086981) (lf 55531042086981)) (node (lf 827465) (lf 1130525563401519142) (lf 827465) (lf 827465)) (lf 102258474024971)) (node (node (lf 94569074278532) (lf 8486457131592242069548) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291233317385788735498) (lf 8043735291414593568844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056371) (lf 6051162634893771505672) (lf 2056371) (lf 2056371)) (lf 1035937872303685643))) (node (node (node (lf 10000375941) (lf 8633977029991542095896) (lf 10000375941) (lf 10000375941)) (node (lf 4362477585) (lf 8412553067204515938358) (lf 4362477585) (lf 4362477585)) (node (lf 14967005383) (lf 1130485978969063432) (lf 14967005383) (lf 14967005383)) (node (lf 3195163) (lf 8781442895090918227990) (lf 3195163) (lf 3195163))) (node (node (lf 1220629) (lf 100064014286888) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 7822320309438543102010) (lf 1564735) (lf 1564735)) (node (lf 140752589668512) (lf 1130491477735243802) (lf 140752589668512) (lf 140752589668512)) (node (lf 3293535) (lf 1071953475720118320) (lf 3293535) (lf 3293535))) (node (node (lf 10805747853) (lf 128651317035048) (lf 10805747853) (lf 10805747853)) (node (lf 125907840311429) (lf 9150566950839874437184) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407411962027) (lf 1103490772168654896) (lf 131407411962027) (lf 131407411962027)) (lf 918828887084204043)) (node (node (lf 22542605918217) (lf 9150611975841031946284) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 9150593979034708475980) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130743) (lf 828753600028393480) (lf 16712130743) (lf 16712130743)) (lf 1035951066443415563))) (node (node (node (lf 110511187370117) (lf 8486484142194890063896) (lf 110511187370117) (lf 110511187370117)) (node (lf 1387137825643986964) (lf 8265042165009354391606) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769417) (lf 1130525561388253192) (lf 66526963769417) (lf 66526963769417)) (node (lf 3375405) (lf 828759098794573850) (lf 3375405) (lf 3375405))) (node (node (lf 10256632915856673923078) (lf 1026926274868150312) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1441187619047604256) (lf 8265096210403906191418) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1876069) (lf 1130500274231050272) (lf 1876069) (lf 1876069)) (lf 3482023)) (node (node (lf 1318945) (lf 7379535393577343860780) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 8043699260418551283784) (lf 1646665) (lf 1646665)) (node (lf 8523735147) (lf 1130511271360757822) (lf 8523735147) (lf 8523735147)) (lf 136347495333899)) (node (node (lf 11611234467) (lf 954868679756480564) (lf 11611234467) (lf 11611234467)) (node (lf 1062963875027648652) (lf 9150593983432754987092) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056429) (lf 7453178237092054122508) (lf 2056429) (lf 2056429)) (lf 837753097467265048))) (node (node (node (lf 13758472325) (lf 900814488306286632) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651826838) (lf 9150539923744552026166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331803290) (lf 1130525561656688652) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3359035) (lf 7453340377673756033056) (lf 3359035) (lf 3359035))) (node (node (lf 48929945329673) (lf 1008918473160097832) (lf 48929945329673) (lf 48929945329673)) (node (lf 9445602264933595480224) (lf 1008908579568877626) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143526567) (lf 1103489671851704356) (lf 131407143526567) (lf 131407143526567)) (lf 3383707)) (node (node (lf 11208532131) (lf 7527172396562072010796) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614661) (lf 9150566955237920948296) (lf 114912455614661) (lf 114912455614661)) (node (lf 974899) (lf 134703462678598) (lf 974899) (lf 974899)) (lf 1026922976333217803)) (node (node (lf 1351106279510458380) (lf 1026932871938015284) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6510223433) (lf 1008926171754922074) (lf 6510223433) (lf 6510223433)) (node (lf 17249018049) (lf 7674701295563557027852) (lf 17249018049) (lf 17249018049)) (lf 8412490000317058220056))))) (node (node (node (node (node (lf 286725) (lf 954846689523826712) (lf 286725) (lf 286725)) (node (lf 95119232770189) (lf 1026937269984591924) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027423944) (lf 8634112174264247173210) (lf 14027423944) (lf 14027423944)) (node (lf 3252619) (lf 5903633724897170210836) (lf 3252619) (lf 3252619))) (node (node (lf 253963) (lf 1035922479140667432) (lf 253963) (lf 253963)) (node (lf 136902151184537) (lf 8634058111277509328950) (lf 136902151184537) (lf 136902151184537)) (node (lf 794709) (lf 1130493676355878932) (lf 794709) (lf 794709)) (node (lf 3211583) (lf 6494001601647080685604) (lf 3211583) (lf 3211583))) (node (node (lf 88520954929289) (lf 112158642372648) (lf 88520954929289) (lf 88520954929289)) (node (lf 5033746499) (lf 1035930177333149754) (lf 5033746499) (lf 5033746499)) (node (lf 1108012517094375590) (lf 1130534359360454692) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 83565568262155)) (node (node (lf 15235080355) (lf 8486403088396713525292) (lf 15235080355) (lf 15235080355)) (node (lf 936859236700815496) (lf 9150593976835685220424) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023669) (lf 1130517869235929162) (lf 2023669) (lf 2023669)) (lf 918839882200645643))) (node (node (node (lf 872488965) (lf 7379562404179991855128) (lf 872488965) (lf 872488965)) (node (lf 1958055) (lf 125352782102580) (lf 1958055) (lf 1958055)) (node (lf 5704933445) (lf 8634112179761805312100) (lf 5704933445) (lf 5704933445)) (node (lf 3211535) (lf 6272586621870053474326) (lf 3211535) (lf 3211535))) (node (node (lf 1812111379) (lf 837769590141796392) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150620029098) (lf 1116992771602710582) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690018385) (lf 1130496975025029142) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293511) (lf 999900283755282474) (lf 3293511) (lf 3293511))) (node (node (lf 10404369013426501148682) (lf 1053965465221333032) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 117111747289283) (lf 9150503900445091135552) (lf 117111747289283) (lf 117111747289283)) (node (lf 991305) (lf 1130511270018580522) (lf 991305) (lf 991305)) (lf 125351036780555)) (node (node (lf 125355869642884) (lf 8412697176895033917484) (lf 125355869642884) (lf 125355869642884)) (node (lf 1053962173263995074) (lf 9150539935839179931724) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2040053) (lf 7010438362724686807048) (lf 2040053) (lf 2040053)) (lf 1117004865827602443))) (node (node (node (lf 13221798021) (lf 8265060162915189489688) (lf 13221798021) (lf 13221798021)) (node (lf 3691421747) (lf 7527136373262611120182) (lf 3691421747) (lf 3691421747)) (node (lf 135254830104774) (lf 1130496974085505032) (lf 135254830104774) (lf 135254830104774)) (node (lf 3244321) (lf 8781505945485701529622) (lf 3244321) (lf 3244321))) (node (node (lf 117108257235091) (lf 981886979388424232) (lf 117108257235091) (lf 117108257235091)) (node (lf 11732417495893935570974) (lf 8633977048683239768122) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 7181492323) (lf 138001058578458) (lf 7181492323) (lf 7181492323)) (node (lf 3457381) (lf 936853182003937342) (lf 3457381) (lf 3457381))) (node (node (lf 103364831641740) (lf 1008900880973856812) (lf 103364831641740) (lf 103364831641740)) (node (lf 8412670172895966150788) (lf 9150593972437638709312) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9224435015574619766954) (lf 138000521166896) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 1053936877918584843)) (node (node (lf 26940786647049) (lf 1116987274044571692) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082829) (lf 1053954471447314508) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147481) (lf 855785093397463048) (lf 8121147481) (lf 8121147481)) (lf 1053967664244621323))) (node (node (node (lf 13423018121) (lf 8634085116382599184408) (lf 13423018121) (lf 13423018121)) (node (lf 11437512784544503578646) (lf 900819989488533558) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376087635) (lf 1130491476795719692) (lf 6376087635) (lf 6376087635)) (node (lf 3178801) (lf 8191291202118238208026) (lf 3178801) (lf 3178801))) (node (node (lf 12282159251) (lf 918844280247222312) (lf 12282159251) (lf 12282159251)) (node (lf 141300197744825) (lf 954865384040333370) (lf 141300197744825) (lf 141300197744825)) (node (lf 1099008066820260036) (lf 1130514567882424352) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3539315)) (node (node (lf 10625756967207516225560) (lf 8412553061706957799468) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 48933703852103) (lf 9150503904843137646664) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324303) (lf 1130525565012131902) (lf 69826438324303) (lf 69826438324303)) (lf 954863182198259723)) (node (node (lf 12550758563) (lf 918844280247222324) (lf 12550758563) (lf 12550758563)) (node (lf 5302214727) (lf 1026937271729553492) (lf 5302214727) (lf 5302214727)) (node (lf 2007277) (lf 7453223273088327909388) (lf 2007277) (lf 2007277)) (lf 981868287690604568)))) (node (node (node (node (lf 286739) (lf 1035911484024455192) (lf 286739) (lf 286739)) (node (lf 8707709976289488486564) (lf 1008926169741606964) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 1053962168028708954) (lf 6107603027) (lf 6107603027)) (node (lf 3449251) (lf 8781325800401094754324) (lf 3449251) (lf 3449251))) (node (node (lf 1140957193) (lf 100059182432296) (lf 1140957193) (lf 1140957193)) (node (lf 136351858475160) (lf 8486511180285328752694) (lf 136351858475160) (lf 136351858475160)) (node (lf 69825498701915) (lf 138001058529300) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375425) (lf 765702102512386084) (lf 3375425) (lf 3375425))) (node (node (lf 101715631349909) (lf 1035944469373550632) (lf 101715631349909) (lf 101715631349909)) (node (lf 15235326147) (lf 7527172407557188288576) (lf 15235326147) (lf 15235326147)) (node (lf 6913040425) (lf 1130507971215212582) (lf 6913040425) (lf 6913040425)) (lf 1035911484024225803)) (node (node (lf 1351717) (lf 7822338316140471222316) (lf 1351717) (lf 1351717)) (node (lf 114362699776136) (lf 9150611991234194735176) (lf 114362699776136) (lf 114362699776136)) (node (lf 2007219) (lf 138002668650576) (lf 2007219) (lf 2007219)) (lf 1008911876090232843))) (node (node (node (lf 1409392645) (lf 864774699795087384) (lf 1409392645) (lf 1409392645)) (node (lf 35737416605737) (lf 128651317035060) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704818709) (lf 1053967665586847844) (lf 5704818709) (lf 5704818709)) (node (lf 3178773) (lf 6272631657866327261206) (lf 3178773) (lf 3178773))) (node (node (lf 10403094675) (lf 954863182198259752) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 8043645209526441345082) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288929) (lf 1130511268676403222) (lf 6510288929) (lf 6510288929)) (node (lf 3375437) (lf 909828291610361904) (lf 3375437) (lf 3375437))) (node (node (lf 14698373275) (lf 1053967664244621352) (lf 14698373275) (lf 14698373275)) (node (lf 125907840344261) (lf 8486457142587358347328) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925227) (lf 138000118513706) (lf 1925227) (lf 1925227)) (lf 136347495235595)) (node (node (lf 10847144904496058220550) (lf 981879285223211052) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1053962173263995074) (lf 8486484170782192386124) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8523817079) (lf 7010483398720960593928) (lf 8523817079) (lf 8523817079)) (lf 1117009263874179083))) (node (node (node (lf 581639) (lf 8043735262827291246616) (lf 581639) (lf 581639)) (node (lf 12282388643) (lf 8412580088802280210486) (lf 12282388643) (lf 12282388643)) (node (lf 1108007568218308758) (lf 1130507969201946632) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227943) (lf 7453223280784909303834) (lf 3227943) (lf 3227943))) (node (node (lf 117108257235077) (lf 1053944574500093992) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953575607) (lf 8043699252721969889338) (lf 12953575607) (lf 12953575607)) (node (lf 15369789603) (lf 1130514567479771162) (lf 15369789603) (lf 15369789603)) (node (lf 3441003) (lf 8781650092559614853200) (lf 3441003) (lf 3441003))) (node (node (lf 6375612447) (lf 8043600165833586163756) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 1026926276613275712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726061) (lf 138001461477438) (lf 15906726061) (lf 15906726061)) (lf 102258474123275)) (node (node (lf 1400875) (lf 1053942375476805684) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 8486484175180238897236) (lf 130306155323589) (lf 130306155323589)) (node (lf 1153058410315284664) (lf 855758701897170952) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1117019159478976523))) (node (node (node (lf 614411) (lf 9150611964845915668504) (lf 614411) (lf 614411)) (node (lf 105015777091735) (lf 8486421108292781178934) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107521051) (lf 1130500272888872972) (lf 6107521051) (lf 6107521051)) (node (lf 3391797) (lf 8191120068630932701216) (lf 3391797) (lf 3391797))) (node (node (lf 13745439023113) (lf 1026930672914726952) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115557105825) (lf 8634058113476532584506) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099008066820014244) (lf 1130534359092019232) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3424633)) (node (node (lf 15100813465) (lf 7379562415175108132908) (lf 15100813465) (lf 15100813465)) (node (lf 44535120437257) (lf 8412670170690432434248) (lf 44535120437257) (lf 44535120437257)) (node (lf 909393) (lf 1130517868833275972) (lf 909393) (lf 909393)) (lf 1053942375476805639)) (node (node (lf 1417261) (lf 1035937872303685684) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 9150639019429028773972) (lf 7449731143) (lf 7449731143)) (node (lf 69826975096895) (lf 8191120057635816423436) (lf 69826975096895) (lf 69826975096895)) (lf 1053925882802274328)))) (node (node (node (node (lf 1204357) (lf 8043600154838469885976) (lf 1204357) (lf 1204357)) (node (lf 1450155) (lf 119855223881780) (lf 1450155) (lf 1450155)) (node (lf 14295916691) (lf 9150612004428334268512) (lf 14295916691) (lf 14295916691)) (node (lf 3211529) (lf 855785094202769428) (lf 3211529) (lf 3211529))) (node (node (lf 2214731785) (lf 112155286732840) (lf 2214731785) (lf 2214731785)) (node (lf 34638576050203) (lf 8486529194683838267446) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357932668928030) (lf 1130517865612050452) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522881) (lf 936849888569327652) (lf 3522881) (lf 3522881))) (node (node (lf 720660063086346376) (lf 1008926169741606952) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1613893) (lf 8412616123096857378880) (lf 1613893) (lf 1613893)) (node (lf 8121016393) (lf 1130517866820010022) (lf 8121016393) (lf 8121016393)) (lf 94560953106443)) (node (node (lf 55528894341157) (lf 8043735273822407524396) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979639883) (lf 9150639012831959007304) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023603) (lf 138003608223832) (lf 2023603) (lf 2023603)) (lf 1053947873035026443))) (node (node (node (lf 10000343173) (lf 8265042148516679974936) (lf 10000343173) (lf 10000343173)) (node (lf 4362477613) (lf 7822257256844736544822) (lf 4362477613) (lf 4362477613)) (node (lf 134154714497172) (lf 1117021358905032810) (lf 134154714497172) (lf 134154714497172)) (node (lf 3227927) (lf 7305703369191469744150) (lf 3227927) (lf 3227927))) (node (node (lf 12013756563) (lf 1035927976698888232) (lf 12013756563) (lf 12013756563)) (node (lf 12953559213) (lf 9150449853951027707962) (lf 12953559213) (lf 12953559213)) (node (lf 141302345375905) (lf 137998776336406) (lf 141302345375905) (lf 141302345375905)) (node (lf 3539291) (lf 8781560002974881234992) (lf 3539291) (lf 3539291))) (node (node (lf 12684894363) (lf 1117019159478976552) (lf 12684894363) (lf 12684894363)) (node (lf 125907571875973) (lf 8265123235300205346880) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545428901930) (lf 138001058758704) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 837764092583575559)) (node (node (lf 15503646887) (lf 9150593961442522431532) (lf 15503646887) (lf 15503646887)) (node (lf 5436448843) (lf 8412724216084984234060) (lf 5436448843) (lf 5436448843)) (node (lf 7986798647) (lf 7674584199774221926408) (lf 7986798647) (lf 7986798647)) (lf 119855223881735))) (node (node (node (lf 79791760533807327459983364) (lf 9150539907251877609496) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 837769598262853778) (lf 7527172402059630149686) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426865737) (lf 1103496267042521096) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244331) (lf 7453250302382673575962) (lf 3244331) (lf 3244331))) (node (node (lf 84022336846697872777953286) (lf 954868679756480552) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356162593) (lf 9150503897146556252218) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442819) (lf 1130534358689366042) (lf 15772442819) (lf 15772442819)) (lf 3375473)) (node (node (lf 4228112407) (lf 8633895976193365557292) (lf 4228112407) (lf 4228112407)) (node (lf 15503794375) (lf 1053947874377547840) (lf 15503794375) (lf 15503794375)) (node (lf 1067481769849749676) (lf 138002669437008) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 119852807651339)) (node (node (lf 10994736873683535806474) (lf 1053944574500094004) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 936861435992506508) (lf 8412724220483030745172) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056411) (lf 6493929530858903093260) (lf 2056411) (lf 2056411)) (lf 774702701744554008))) (node (node (node (lf 81000834017446539126980612) (lf 1116976278928293912) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651925158) (lf 8265096208204882935862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 1103496267310956556) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359031) (lf 855785095008075808) (lf 3359031) (lf 3359031))) (node (node (lf 48929945346057) (lf 109959619084328) (lf 48929945346057) (lf 48929945346057)) (node (lf 141300197630113) (lf 8486511182484352008250) (lf 141300197630113) (lf 141300197630113)) (node (lf 6912794663) (lf 1130500274499485732) (lf 6912794663) (lf 6912794663)) (lf 3219847)) (node (node (lf 1335331) (lf 8412580083304722071596) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 8265123239698251857992) (lf 48933703852041) (lf 48933703852041)) (node (lf 202317522141232) (lf 1130514570432561222) (lf 202317522141232) (lf 202317522141232)) (lf 864793387331960843)) (node (node (lf 26941055082509) (lf 954875276826345524) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465225) (lf 8486511200076538052698) (lf 5436465225) (lf 5436465225)) (node (lf 1720444884563509310) (lf 909828289194442764) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 7084324427007554584600)))) (node (node (node (node (lf 1597587) (lf 8043618169236979400728) (lf 1597587) (lf 1597587)) (node (lf 1400999) (lf 123153758814260) (lf 1400999) (lf 1400999)) (node (lf 14698569923) (lf 1035951068054077536) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 936830092259754004) (lf 3195149) (lf 3195149))) (node (node (lf 5436088337) (lf 125351036878888) (lf 5436088337) (lf 5436088337)) (node (lf 1414162721943142426) (lf 9150620988537844842550) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843297) (lf 1130488178931875862) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 792726998811541546) (lf 3162439) (lf 3162439))) (node (node (lf 1269787) (lf 1117012562409111592) (lf 1269787) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 900825487046672448) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827433) (lf 1130534359494672422) (lf 827433) (lf 827433)) (lf 105557411561483)) (node (node (lf 125355869642914) (lf 8634031084182186917932) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410282221763) (lf 8265096220299510841420) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859795) (lf 6272523563778688778248) (lf 1859795) (lf 1859795)) (lf 1117002666804314123))) (node (node (node (lf 11074117765) (lf 9150485864056349065240) (lf 11074117765) (lf 11074117765)) (node (lf 11215908654132547092496) (lf 8633913996089433210934) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14967005335) (lf 1130488177992351752) (lf 14967005335) (lf 14967005335)) (node (lf 3244315) (lf 855785094336987158) (lf 3244315) (lf 3244315))) (node (node (lf 46732801155093) (lf 864793387331960872) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738356244535) (lf 8043681238323460374586) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214564843680) (lf 1130493676758532122) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3318163) (lf 909831590682116158) (lf 3318163) (lf 3318163))) (node (node (lf 12684894357) (lf 136347898544168) (lf 12684894357) (lf 12684894357)) (node (lf 125908377182341) (lf 981890280339488832) (lf 125908377182341) (lf 125908377182341)) (node (lf 129207851638955) (lf 1130512369932877872) (lf 129207851638955) (lf 129207851638955)) (lf 981879282806915083)) (node (node (lf 2751782949) (lf 1026915281496997932) (lf 2751782949) (lf 2751782949)) (node (lf 5436448781) (lf 1008918475173527628) (lf 5436448781) (lf 5436448781)) (node (lf 2023655) (lf 7674593206973476683784) (lf 2023655) (lf 2023655)) (lf 1053965465221333003))) (node (node (node (lf 10201669764) (lf 8634058094784834912280) (lf 10201669764) (lf 10201669764)) (node (lf 169328347742228) (lf 8412616117599299239990) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332287234073) (lf 1130534357481406472) (lf 53332287234073) (lf 53332287234073)) (node (lf 3391789) (lf 7674638252865355120666) (lf 3391789) (lf 3391789))) (node (node (lf 10256632915856606773254) (lf 1035933474257109032) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 175926222913568) (lf 8412670162993851039802) (lf 175926222913568) (lf 175926222913568)) (node (lf 1603336999258325028) (lf 138001058627616) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539313)) (node (node (lf 35736342700049) (lf 7527109346167288709164) (lf 35736342700049) (lf 35736342700049)) (node (lf 44535120453701) (lf 8265060189303468556360) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960527) (lf 1130512370872401982) (lf 7449960527) (lf 7449960527)) (lf 8456142859)) (node (node (lf 12550774955) (lf 1008911876090232884) (lf 12550774955) (lf 12550774955)) (node (lf 5436465227) (lf 1008922873220038740) (lf 5436465227) (lf 5436465227)) (node (lf 2056381) (lf 8191048000041778364428) (lf 2056381) (lf 2056381)) (lf 864774695634141208))) (node (node (node (lf 112711552835717) (lf 954857684640038952) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653868811560468630) (lf 954863185017077814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020317460381850) (lf 1130534357749841932) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3391803) (lf 855771896036704288) (lf 3391803) (lf 3391803))) (node (node (lf 48930482233353) (lf 1026932871938015272) (lf 48930482233353) (lf 48930482233353)) (node (lf 9445602263833815416992) (lf 9150611983537613340730) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805726941383) (lf 1130512369127571492) (lf 135805726941383) (lf 135805726941383)) (lf 3408255)) (node (node (lf 11476967587) (lf 7822320301741961707564) (lf 11476967587) (lf 11476967587)) (node (lf 110514274869385) (lf 981894678385999944) (lf 110514274869385) (lf 110514274869385)) (node (lf 811091) (lf 138001997561926) (lf 811091) (lf 811091)) (lf 1035930175722176523)) (node (node (lf 1351104630041640972) (lf 1053954470104891444) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553310987325458780586000) (lf 8486529214475047567450) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248821441) (lf 8191291194421656813580) (lf 17248821441) (lf 17248821441)) (lf 8633850929201975492632))))) (node (node (node (node (node (lf 548869) (lf 981868287690702872) (lf 548869) (lf 548869)) (node (lf 97318390243469) (lf 1053958868151468084) (lf 97318390243469) (lf 97318390243469)) (node (lf 15034097868) (lf 9150621008329054142554) (lf 15034097868) (lf 15034097868)) (node (lf 3285391) (lf 6493929535256949604372) (lf 3285391) (lf 3285391))) (node (node (lf 253959) (lf 1053936877918584872) (lf 253959) (lf 253959)) (node (lf 105565532897432) (lf 9150566945342316298294) (lf 105565532897432) (lf 105565532897432)) (node (lf 794701) (lf 1130494775867523092) (lf 794701) (lf 794701)) (node (lf 3244351) (lf 828753601907441700) (lf 3244351) (lf 3244351))) (node (node (lf 101715631349911) (lf 981901273039798312) (lf 101715631349911) (lf 101715631349911)) (node (lf 13356277955) (lf 9150639005135377612858) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 1130496976098770982) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 774702701744422923)) (node (node (lf 12013887651) (lf 8633977040986658373676) (lf 12013887651) (lf 12013887651)) (node (lf 936859236700815496) (lf 1008916276150272072) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2056437) (lf 138002265997386) (lf 2056437) (lf 2056437)) (lf 954868679756480523))) (node (node (node (lf 1409359877) (lf 8043645190834743672856) (lf 1409359877) (lf 1409359877)) (node (lf 1958079) (lf 1053968763756265524) (lf 1958079) (lf 1958079)) (node (lf 5973385285) (lf 9150621013826612281444) (lf 5973385285) (lf 5973385285)) (node (lf 3244303) (lf 828750302432985110) (lf 3244303) (lf 3244303))) (node (node (lf 1812127763) (lf 864791188308672552) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150620029082) (lf 7379562422871689527354) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690018337) (lf 1130500273559961622) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195211) (lf 7453340383171314171946) (lf 3195211) (lf 3195211))) (node (node (lf 85232590957989897410068490) (lf 1117015860944044072) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840311491) (lf 8043735284817523802176) (lf 125907840311491) (lf 125907840311491)) (node (lf 991273) (lf 1130512369530224682) (lf 991273) (lf 991273)) (lf 126450682626059)) (node (node (lf 1368103) (lf 8486484153190006341676) (lf 1368103) (lf 1368103)) (node (lf 119860459299010) (lf 954875279644983372) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007269) (lf 6051252706886319079432) (lf 2007269) (lf 2007269)) (lf 112158642372619))) (node (node (node (lf 73735) (lf 8412634115505134338072) (lf 73735) (lf 73735)) (node (lf 3959857203) (lf 7822284278442500816950) (lf 3959857203) (lf 3959857203)) (node (lf 122059885166742) (lf 1103478674856214536) (lf 122059885166742) (lf 122059885166742)) (node (lf 3277089) (lf 8781532967083465801750) (lf 3277089) (lf 3277089))) (node (node (lf 14295408787) (lf 1008908577555300392) (lf 14295408787) (lf 14295408787)) (node (lf 11732696719620923932702) (lf 9150485882748046737466) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 15504023779) (lf 1130507970409906202) (lf 15504023779) (lf 15504023779)) (node (lf 3539301) (lf 8781587035567761784900) (lf 3539301) (lf 3539301))) (node (node (lf 2214846491) (lf 1116987273641361452) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 1008911878103760960) (lf 1630279) (lf 1630279)) (node (lf 9224444022773874507946) (lf 1130525564072607792) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 1116987273641295883)) (node (node (lf 3288670245) (lf 900819985864507444) (lf 3288670245) (lf 3288670245)) (node (lf 130305886871749) (lf 1117004866230616140) (lf 130305886871749) (lf 130305886871749)) (node (lf 206716307161176) (lf 936849886690279432) (lf 206716307161176) (lf 206716307161176)) (lf 1117018059967332363))) (node (node (node (lf 106507) (lf 9150593950447406153752) (lf 106507) (lf 106507)) (node (lf 101717107957927) (lf 7822338321638029361206) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087627) (lf 1130493675819008012) (lf 6376087627) (lf 6376087627)) (node (lf 3211569) (lf 8781587012478017601562) (lf 3211569) (lf 3211569))) (node (node (lf 100065759912082) (lf 954873077803057192) (lf 100065759912082) (lf 100065759912082)) (node (lf 141300197744801) (lf 8265123232001670463546) (lf 141300197744801) (lf 141300197744801)) (node (lf 1099008066820260004) (lf 1130517866417356832) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3252619)) (node (node (lf 10625756967207516225552) (lf 8633913990591875072044) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 44535120453641) (lf 918844283602698312) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291535) (lf 1130534361105285182) (lf 69826438291535) (lf 69826438291535)) (lf 981884780365135883)) (node (node (lf 15772115115) (lf 981894675969933364) (lf 15772115115) (lf 15772115115)) (node (lf 6375989323) (lf 8634112170965712289876) (lf 6375989323) (lf 6375989323)) (node (lf 2007229) (lf 738667310608580620) (lf 2007229) (lf 2007229)) (lf 1008889885857480728)))) (node (node (node (node (lf 548883) (lf 1053925882802372632) (lf 548883) (lf 548883)) (node (lf 8707709976289488486540) (lf 1026940568519524404) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1745107) (lf 1117012562812010586) (lf 1745107) (lf 1745107)) (node (lf 3482023) (lf 720657310145576980) (lf 3482023) (lf 3482023))) (node (node (lf 2214731789) (lf 102258474123304) (lf 2214731789) (lf 2214731789)) (node (lf 1116998273120780440) (lf 8634085132875273601078) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 69825364451407) (lf 1130507970007253012) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408193) (lf 828759099465662500) (lf 3408193) (lf 3408193))) (node (node (lf 101715094446217) (lf 1053958868151468072) (lf 101715094446217) (lf 101715094446217)) (node (lf 13624729795) (lf 7822320312737077985344) (lf 13624729795) (lf 13624729795)) (node (lf 991335) (lf 1130511269750145062) (lf 991335) (lf 991335)) (lf 1116976278524854279)) (node (node (lf 29140078370853) (lf 8043699245025388494892) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 1026930674659786824) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 1130525566220091472) (lf 2056439) (lf 2056439)) (lf 1026926274868150283))) (node (node (node (lf 4630618117) (lf 7527172385566955733016) (lf 4630618117) (lf 4630618117)) (node (lf 26941055115281) (lf 136347898544180) (lf 26941055115281) (lf 26941055115281)) (node (lf 12544182333624451366932) (lf 1117018060370149476) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227925) (lf 6493992586751244533782) (lf 3227925) (lf 3227925))) (node (node (lf 12013707411) (lf 981884780365135912) (lf 12013707411) (lf 12013707411)) (node (lf 12953559227) (lf 8265006138411358617658) (lf 12953559227) (lf 12953559227)) (node (lf 53332287299617) (lf 1130512368188047382) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178833) (lf 1071957878195994672) (lf 3178833) (lf 3178833))) (node (node (lf 119859250946194) (lf 1117018059967332392) (lf 119859250946194) (lf 119859250946194)) (node (lf 112713432342661) (lf 8634031095177303195712) (lf 112713432342661) (lf 112713432342661)) (node (lf 61030076604459) (lf 1130525563669954602) (lf 61030076604459) (lf 61030076604459)) (lf 8456044555)) (node (node (lf 10847144912192706764806) (lf 8412724198492798189612) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 128657491845314) (lf 8634058123372137234508) (lf 128657491845314) (lf 128657491845314)) (node (lf 8121147447) (lf 6125057697579801018376) (lf 8121147447) (lf 8121147447)) (lf 1026940568519524363))) (node (node (node (lf 1122313) (lf 8265096191712208519192) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 8486367065097252634678) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 1130511267736879112) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260711) (lf 6272640667264605274138) (lf 3260711) (lf 3260711))) (node (node (lf 14295408773) (lf 1116994970222805032) (lf 14295408773) (lf 14295408773)) (node (lf 12819325111) (lf 8265060181606887161914) (lf 12819325111) (lf 12819325111)) (node (lf 15772475619) (lf 1130517866014703642) (lf 15772475619) (lf 15772475619)) (lf 3457387)) (node (node (lf 2080595991) (lf 8264961094718503436332) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106405347334) (lf 9150620994035402981440) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15906676941) (lf 138001998348358) (lf 15906676941) (lf 15906676941)) (lf 105557411659787)) (node (node (lf 58827831877675) (lf 1116992771199516724) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724033677) (lf 8634058127770183745620) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905708437688) (lf 936823495189987336) (lf 136905708437688) (lf 136905708437688)) (lf 126452293746699))) (node (node (node (lf 1155085) (lf 9150620972045170425880) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 9150503894947532996662) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 1130507969470382092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424565) (lf 7674638256163890004000) (lf 3424565) (lf 3424565))) (node (node (lf 48929945346069) (lf 1035937872303685672) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288670369) (lf 9150566947541339553850) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 1130494776941264932) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 15101075617) (lf 7822284272944942678060) (lf 15101075617) (lf 15101075617)) (node (lf 5973286981) (lf 8634031099575349706824) (lf 5973286981) (lf 5973286981)) (node (lf 909361) (lf 138001863344196) (lf 909361) (lf 909361)) (lf 1116992771199516683)) (node (node (lf 26941055131685) (lf 1053952271081603124) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 1053958869493825620) (lf 7449862223) (lf 7449862223)) (node (lf 69826438225983) (lf 7674638245168773726220) (lf 69826438225983) (lf 69826438225983)) (lf 1116976278524985368)))) (node (node (node (node (lf 1335429) (lf 8633895965198249279512) (lf 1335429) (lf 1335429)) (node (lf 1450151) (lf 1026943867054456884) (lf 1450151) (lf 1450151)) (node (lf 1794259) (lf 1026943868799320160) (lf 1794259) (lf 1794259)) (node (lf 3227913) (lf 101165002588180) (lf 3227913) (lf 3227913))) (node (node (lf 3288473609) (lf 116553870114856) (lf 3288473609) (lf 3288473609)) (node (lf 1414164371814629418) (lf 8634103147273783115830) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12913288357382577569822) (lf 137998642118676) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3547567) (lf 828759099599880230) (lf 3547567) (lf 3547567))) (node (node (lf 828750302635278484) (lf 1026940568519524392) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 55530505183301) (lf 8486403099391829803072) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121016361) (lf 134701315194918) (lf 8121016361) (lf 8121016361)) (lf 3489988619)) (node (node (lf 125905692565667) (lf 8265096202707324796972) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979607107) (lf 1053952272424058952) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056419) (lf 138004682096728) (lf 2056419) (lf 2056419)) (lf 1116998268757737483))) (node (node (node (lf 11074084997) (lf 8412616101106624823320) (lf 11074084997) (lf 11074084997)) (node (lf 35737416572945) (lf 8043618185729653817398) (lf 35737416572945) (lf 35737416572945)) (node (lf 1098995421161226388) (lf 1130480481410842632) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277079) (lf 7674638250666331865110) (lf 3277079) (lf 3277079))) (node (node (lf 14161240211) (lf 1053942375476805672) (lf 14161240211) (lf 14161240211)) (node (lf 1581245) (lf 864793391492759610) (lf 1581245) (lf 1581245)) (node (lf 140752589668560) (lf 1130525562327777302) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211615) (lf 936845485422542896) (lf 3211615) (lf 3211615))) (node (node (lf 10403094669) (lf 126452293746728) (lf 10403094669) (lf 10403094669)) (node (lf 125908377247941) (lf 8412697187890150195264) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630361895557480490) (lf 1130507971886301232) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 837764092583575563)) (node (node (lf 126456052375714) (lf 1008900882987483180) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535388921869) (lf 8486511192379956658252) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130791) (lf 8191093033839028895752) (lf 16712130791) (lf 16712130791)) (lf 119855223881739))) (node (node (node (lf 79791760605864921497911300) (lf 8265123213309972791320) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 169328347856932) (lf 7822320307239519846454) (lf 169328347856932) (lf 169328347856932)) (node (lf 48933972287513) (lf 1130517864806744072) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260715) (lf 7674611231267590848538) (lf 3260715) (lf 3260715))) (node (node (lf 10256524826167014998022) (lf 981890277923356712) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 175926223028272) (lf 918836587021303866) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442787) (lf 1130494776672829472) (lf 15772442787) (lf 15772442787)) (lf 3408241)) (node (node (lf 6375596055) (lf 9150404810258172526636) (lf 6375596055) (lf 6375596055)) (node (lf 15503777987) (lf 1116998269160849472) (lf 15503777987) (lf 15503777987)) (node (lf 1957999) (lf 138003608961118) (lf 1957999) (lf 1957999)) (lf 125351036878859)) (node (node (lf 10994736881380184383498) (lf 1116994970222805044) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1062963875027697804) (lf 8486511196778003169364) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056379) (lf 6272586616372495335436) (lf 2056379) (lf 2056379)) (lf 83566373699608))) (node (node (node (lf 9887797121270329483274) (lf 837764092583575592) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 9076653869361651925142) (lf 8412670160794827784246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868874) (lf 1130517865075179532) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3408183) (lf 909828290536620064) (lf 3408183) (lf 3408183))) (node (node (lf 18143619751945) (lf 954875276826345512) (lf 18143619751945) (lf 18143619751945)) (node (lf 9445602264933595545776) (lf 8634085135074296856634) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029808136231) (lf 138001058660388) (lf 61029808136231) (lf 61029808136231)) (lf 3416479)) (node (node (lf 2617548835) (lf 8633941012189639344172) (lf 2617548835) (lf 2617548835)) (node (lf 5436416009) (lf 8412697192288196706376) (lf 5436416009) (lf 5436416009)) (node (lf 974947) (lf 1103496271203270726) (lf 974947) (lf 974947)) (lf 918836583665713163)) (node (node (lf 11068262641749675245580) (lf 981896874993221684) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436448841) (lf 8634085152666482901082) (lf 5436448841) (lf 5436448841)) (node (lf 1720444884026638398) (lf 1071957875780075532) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 7379472332187444281368)))) (node (node (node (node (lf 1597603) (lf 8412553050711841521688) (lf 1597603) (lf 1597603)) (node (lf 1564843) (lf 1035953265466703924) (lf 1564843) (lf 1564843)) (node (lf 14698569875) (lf 9150639026026098540640) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 8781587009179482718228) (lf 3244301) (lf 3244301))) (node (node (lf 5436219409) (lf 126450682724392) (lf 5436219409) (lf 5436219409)) (node (lf 11584834533905444192282) (lf 1035927978309894198) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510338137) (lf 1130491477466808342) (lf 6510338137) (lf 6510338137)) (node (lf 3211591) (lf 8781442906086034505770) (lf 3211591) (lf 3211591))) (node (node (lf 50031738740763) (lf 119855223881768) (lf 50031738740763) (lf 50031738740763)) (node (lf 97926681115941660810297348) (lf 7822338327135587500096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121000009) (lf 1130500274902138922) (lf 8121000009) (lf 8121000009)) (lf 116553870016523)) (node (node (lf 1026915284114751620) (lf 9150539918246993887276) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129206375243971) (lf 8412670172889455689804) (lf 129206375243971) (lf 129206375243971)) (node (lf 1859763) (lf 6493884492663606050824) (lf 1859763) (lf 1859763)) (lf 1026932871938015243))) (node (node (node (lf 13221601413) (lf 900803496814116888) (lf 13221601413) (lf 13221601413)) (node (lf 12953460909) (lf 9150422830154240180278) (lf 12953460909) (lf 12953460909)) (node (lf 14161600663) (lf 1130491476527284232) (lf 14161600663) (lf 14161600663)) (node (lf 3277083) (lf 936849887629803542) (lf 3277083) (lf 3277083))) (node (node (lf 10182836929063844724740) (lf 900822184887795752) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 69823350956091) (lf 8265042167208377647162) (lf 69823350956091) (lf 69823350956091)) (node (lf 140752589553824) (lf 1130494776270176282) (lf 140752589553824) (lf 140752589553824)) (node (lf 3342687) (lf 104465953390654) (lf 3342687) (lf 3342687))) (node (node (lf 103364831690900) (lf 864785690750517292) (lf 103364831690900) (lf 103364831690900)) (node (lf 7822338331541218279556) (lf 8412724209487914467392) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9224444023324234498250) (lf 1130514568956166192) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 1008900880973791243)) (node (node (lf 26940786663433) (lf 9150620983040286703660) (lf 26940786663433) (lf 26940786663433)) (node (lf 12248998395249496195084) (lf 9150611993433217990732) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16577781943) (lf 8191102041038283653128) (lf 16577781943) (lf 16577781943)) (lf 1117015860944044043))) (node (node (node (lf 109961364447364) (lf 9150566928849641881624) (lf 109961364447364) (lf 109961364447364)) (node (lf 1499191) (lf 8486403093894271664182) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 1130484879725854732) (lf 66526963769369) (lf 66526963769369)) (node (lf 3440941) (lf 8191147086930162090010) (lf 3440941) (lf 3440941))) (node (node (lf 100615582834835) (lf 1053947873035026472) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115691421881) (lf 8486457139288823463994) (lf 106115691421881) (lf 106115691421881)) (node (lf 130307497681093) (lf 1130507970812559392) (lf 130307497681093) (lf 130307497681093)) (lf 3359091)) (node (node (lf 53330676293657) (lf 7822257251347178405932) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933166964805) (lf 8412634141893413404744) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523735143) (lf 1130514569895690302) (lf 8523735143) (lf 8523735143)) (lf 837769590141796359)) (node (node (lf 15772000427) (lf 1026926274868150324) (lf 15772000427) (lf 15772000427)) (node (lf 5436465223) (lf 8486529211176512684116) (lf 5436465223) (lf 5436465223)) (node (lf 2105589) (lf 8781343810401557757964) (lf 2105589) (lf 2105589)) (lf 900803493189976088))) (node (node (node (lf 13758734477) (lf 981879282806915112) (lf 13758734477) (lf 13758734477)) (node (lf 106115288719513) (lf 8265123229802647207990) (lf 106115288719513) (lf 106115288719513)) (node (lf 794715) (lf 1130485979774369812) (lf 794715) (lf 794715)) (node (lf 3440955) (lf 936836689329520672) (lf 3440955) (lf 3440955))) (node (node (lf 88520954929301) (lf 1035940071326973992) (lf 88520954929301) (lf 88520954929301)) (node (lf 1597507) (lf 1026922978078392378) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 1130514568150859812) (lf 131407143297191) (lf 131407143297191)) (lf 3441023)) (node (node (lf 12013838499) (lf 8043681230626878980140) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614601) (lf 8412724213885960978504) (lf 114912455614601) (lf 114912455614601)) (node (lf 811059) (lf 1130525565549002822) (lf 811059) (lf 811059)) (lf 1053944574500093963)) (node (node (lf 1351106279510409228) (lf 1117004865827602484) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123709085556937) (lf 8634103167064992415834) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303889002688) (lf 8781587004781436207116) (lf 141303889002688) (lf 141303889002688)) (lf 9150359763266782461976))))) (node (node (node (node (node (lf 155659) (lf 1008889885857579032) (lf 155659) (lf 155659)) (node (lf 130304007577741) (lf 1117009263874179124) (lf 130304007577741) (lf 130304007577741)) (node (lf 15034097864) (lf 1035947769519194202) (lf 15034097864) (lf 15034097864)) (node (lf 3318163) (lf 828744804740546580) (lf 3318163) (lf 3318163))) (node (node (lf 647199) (lf 1116987273641295912) (lf 647199) (lf 647199)) (node (lf 136352328261814) (lf 981884782781349942) (lf 136352328261814) (lf 136352328261814)) (node (lf 696397) (lf 1130496974890811412) (lf 696397) (lf 696397)) (node (lf 3277119) (lf 7674593222366639472676) (lf 3277119) (lf 3277119))) (node (node (lf 101715094462601) (lf 1008922871206674472) (lf 101715094462601) (lf 101715094462601)) (node (lf 13624713411) (lf 1053944575842664506) (lf 13624713411) (lf 13624713411)) (node (lf 843877) (lf 1130500274633703462) (lf 843877) (lf 843877)) (lf 837753097467133963)) (node (node (lf 15235113123) (lf 9150485875051465343020) (lf 15235113123) (lf 15235113123)) (node (lf 110514207752328) (lf 8486529204579442917448) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007267) (lf 1130525565817438282) (lf 2007267) (lf 2007267)) (lf 981890277923356679))) (node (node (node (lf 2483101701) (lf 8633941001194523066392) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176731369638) (lf 1117019159478976564) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 5973385237) (lf 1035953267077333092) (lf 5973385237) (lf 5973385237)) (node (lf 3260687) (lf 7010483406417541988374) (lf 3260687) (lf 3260687))) (node (node (lf 3422773267) (lf 900819985864507432) (lf 3422773267) (lf 3422773267)) (node (lf 9224227824150619963546) (lf 7527136375461634375738) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332689952801) (lf 138001058545686) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244363) (lf 8191210146121038413866) (lf 3244363) (lf 3244363))) (node (node (lf 12550627475) (lf 123153758814248) (lf 12550627475) (lf 12550627475)) (node (lf 125908377182403) (lf 8265096213702441074752) (lf 125908377182403) (lf 125908377182403)) (node (lf 598057) (lf 1130514568553513002) (lf 598057) (lf 598057)) (lf 128649974317063)) (node (node (lf 56628540153895) (lf 8634058105779951190060) (lf 56628540153895) (lf 56628540153895)) (node (lf 128656552321218) (lf 8265123241897275113548) (lf 128656552321218) (lf 128656552321218)) (node (lf 2007253) (lf 6125039683181291503624) (lf 2007253) (lf 2007253)) (lf 1026937269984591883))) (node (node (node (lf 188423) (lf 8486421091800106762264) (lf 188423) (lf 188423)) (node (lf 3959873587) (lf 8043645207327418089526) (lf 3959873587) (lf 3959873587)) (node (lf 135254830104726) (lf 1130500272620437512) (lf 135254830104726) (lf 135254830104726)) (node (lf 3162407) (lf 1071939182068957206) (lf 3162407) (lf 3162407))) (node (node (lf 10268876933) (lf 1026922976333217832) (lf 10268876933) (lf 10268876933)) (node (lf 106115691405495) (lf 900822188511789114) (lf 106115691405495) (lf 106115691405495)) (node (lf 15772459235) (lf 1130511268944838682) (lf 15772459235) (lf 15772459235)) (node (lf 3359083) (lf 8781587038866296668234) (lf 3359083) (lf 3359083))) (node (node (lf 2214846487) (lf 7379517379178834346028) (lf 2214846487) (lf 2214846487)) (node (lf 56630151028807) (lf 8486529200181396406336) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906726117) (lf 1103512762401538096) (lf 15906726117) (lf 15906726117)) (lf 94566456066059)) (node (node (lf 2751766537) (lf 954863182198259764) (lf 2751766537) (lf 2751766537)) (node (lf 112713566560397) (lf 8265123246295321624660) (lf 112713566560397) (lf 112713566560397)) (node (lf 140754200477940) (lf 101164197281800) (lf 140754200477940) (lf 140754200477940)) (lf 125352782102539))) (node (node (node (lf 221195) (lf 8486529178191163850776) (lf 221195) (lf 221195)) (node (lf 101717107957911) (lf 8043699250522946633782) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376087579) (lf 1130494775330652172) (lf 6376087579) (lf 6376087579)) (node (lf 3260721) (lf 8781650062872800903194) (lf 3260721) (lf 3260721))) (node (node (lf 1253401) (lf 981894675969933352) (lf 1253401) (lf 1253401)) (node (lf 106115557171377) (lf 8412697184591615311930) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099004218327990436) (lf 137999447425056) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375481)) (node (node (lf 87046201075363972919787536) (lf 9150422824656682041388) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933166964745) (lf 8043735289215570313288) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943847) (lf 1130512371275055172) (lf 16040943847) (lf 16040943847)) (lf 1008906378532012043)) (node (node (lf 129205167022243) (lf 1008916274136809524) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731147) (lf 9150621005030519259220) (lf 7449731147) (lf 7449731147)) (node (lf 1941693) (lf 828755799320117260) (lf 1941693) (lf 1941693)) (lf 1026904284635398168)))) (node (node (node (node (lf 548899) (lf 1116976278525083672) (lf 548899) (lf 548899)) (node (lf 8707709974640019669132) (lf 1053962166686400564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698586323) (lf 8486529217773582450784) (lf 14698586323) (lf 14698586323)) (node (lf 3383707) (lf 765693306419363860) (lf 3383707) (lf 3383707))) (node (node (lf 3288473613) (lf 105557411659816) (lf 3288473613) (lf 3288473613)) (node (lf 136352328261784) (lf 9150593966940080570422) (lf 136352328261784) (lf 136352328261784)) (node (lf 12913153249393756454942) (lf 1130512368053829652) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440961) (lf 792723700276658212) (lf 3440961) (lf 3440961))) (node (node (lf 101715631349897) (lf 1117009263874179112) (lf 101715631349897) (lf 101715631349897)) (node (lf 14161633475) (lf 8043681241621995257920) (lf 14161633475) (lf 14161633475)) (node (lf 843849) (lf 1130512369261789222) (lf 843849) (lf 843849)) (lf 1116976278524854283)) (node (node (lf 55528357437477) (lf 8265060173910305767468) (lf 55528357437477) (lf 55528357437477)) (node (lf 50033081294923) (lf 9150620998433449492552) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023651) (lf 1103512764549021776) (lf 2023651) (lf 2023651)) (lf 1035933474257109003))) (node (node (node (lf 4630683653) (lf 7822320290746845429784) (lf 4630683653) (lf 4630683653)) (node (lf 3288703017) (lf 7379535399074901999670) (lf 3288703017) (lf 3288703017)) (node (lf 117112149942421) (lf 9150639029324633423974) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162391) (lf 6494019608349008805910) (lf 3162391) (lf 3162391))) (node (node (lf 14161191059) (lf 1008906378532012072) (lf 14161191059) (lf 14161191059)) (node (lf 12685107373) (lf 8412580091001303466042) (lf 12685107373) (lf 12685107373)) (node (lf 123710025113761) (lf 1130514567211335702) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473749) (lf 7453340386469849055280) (lf 3473749) (lf 3473749))) (node (node (lf 10805797013) (lf 125352782102568) (lf 10805797013) (lf 10805797013)) (node (lf 125908377215173) (lf 9150539929242110165056) (lf 125908377215173) (lf 125908377215173)) (node (lf 1630363545429098570) (lf 1130534359763107882) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 94561490010123)) (node (node (lf 10847144912192639614982) (lf 8486511174787770613804) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1679437) (lf 9150566957436944203852) (lf 1679437) (lf 1679437)) (node (lf 8523800679) (lf 6272631650169745866760) (lf 8523800679) (lf 8523800679)) (lf 1035947767908483083))) (node (node (node (lf 22541666230281) (lf 8412670144302153367576) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550824099) (lf 8633941017687197483062) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 1130512367248523272) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309863) (lf 828755800259641370) (lf 3309863) (lf 3309863))) (node (node (lf 954846693886673028) (lf 102263037575208) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565935583414) (lf 8412634134196832010298) (lf 105565935583414) (lf 105565935583414)) (node (lf 15504007363) (lf 137999044771866) (lf 15504007363) (lf 15504007363)) (lf 3539307)) (node (node (lf 4228112411) (lf 8412535047308448284716) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106338197510) (lf 1035933475868033088) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676909) (lf 138002266783818) (lf 15906676909) (lf 15906676909)) (lf 112155286732811)) (node (node (lf 58827831861283) (lf 954865381221548084) (lf 58827831861283) (lf 58827831861283)) (node (lf 130306155323533) (lf 9150566961834990714964) (lf 130306155323533) (lf 130306155323533)) (node (lf 140754200461496) (lf 6051207673089068548108) (lf 140754200461496) (lf 140754200461496)) (lf 1117021358502264843))) (node (node (node (lf 9887652990688889487364) (lf 9150638986443679940632) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 100617327796375) (lf 918834387998048310) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287405265141786) (lf 1130512367516958732) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3473717) (lf 792721501253402656) (lf 3473717) (lf 3473717))) (node (node (lf 18143619768329) (lf 1053952271081603112) (lf 18143619768329) (lf 18143619768329)) (node (lf 141300197695665) (lf 981886981804605498) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449927751) (lf 1130496975964553252) (lf 7449927751) (lf 7449927751)) (lf 3539321)) (node (node (lf 123708011454617) (lf 8043645201829859950636) (lf 123708011454617) (lf 123708011454617)) (node (lf 48933166948361) (lf 9150539933640156676168) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449747505) (lf 1130525565414785092) (lf 7449747505) (lf 7449747505)) (lf 100064014286859)) (node (node (lf 26941055131661) (lf 1117002666804314164) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 1117009264277127252) (lf 1712209) (lf 1712209)) (node (lf 1720444884563640414) (lf 792710506137124876) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 83571339755544)))) (node (node (node (node (lf 1597573) (lf 9150404799263056248856) (lf 1597573) (lf 1597573)) (node (lf 1564849) (lf 1053965465221333044) (lf 1564849) (lf 1564849)) (node (lf 1728707) (lf 8634112177562782056544) (lf 1728707) (lf 1728707)) (node (lf 3293449) (lf 855765298966937620) (lf 3293449) (lf 3293449))) (node (node (lf 5435957257) (lf 119852807651368) (lf 5435957257) (lf 5435957257)) (node (lf 1414164371814629402) (lf 9150611981338590085174) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321435) (lf 1130525562193559572) (lf 15101321435) (lf 15101321435)) (node (lf 3195205) (lf 8781442903887011250214) (lf 3195205) (lf 3195205))) (node (node (lf 828746454143238280) (lf 1035947767908483112) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 55531042054213) (lf 8633977051981774651456) (lf 55531042054213) (lf 55531042054213)) (node (lf 991333) (lf 137999850078246) (lf 991333) (lf 991333)) (lf 100059182333963)) (node (node (lf 125905692565637) (lf 8412670155297269645356) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 1117002667207360584) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056403) (lf 1130534363252768862) (lf 2056403) (lf 2056403)) (lf 105561572507659))) (node (node (node (lf 13221568645) (lf 8486403077401597247512) (lf 13221568645) (lf 13221568645)) (node (lf 4362477609) (lf 8264979114614571089974) (lf 4362477609) (lf 4362477609)) (node (lf 134154714382484) (lf 1130484879457419272) (lf 134154714382484) (lf 134154714382484)) (node (lf 3293463) (lf 792716003695263766) (lf 3293463) (lf 3293463))) (node (node (lf 7748434236364146507923) (lf 1116992771199516712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548461) (lf 7527172404258653405242) (lf 1548461) (lf 1548461)) (node (lf 123709957996704) (lf 1130534358420930582) (lf 123709957996704) (lf 123709957996704)) (node (lf 3277151) (lf 8191291214212866113584) (lf 3277151) (lf 3277151))) (node (node (lf 12684845197) (lf 1117021358502264872) (lf 12684845197) (lf 12684845197)) (node (lf 117111747289221) (lf 8634058116775067467840) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307900137643) (lf 1130511270421233712) (lf 130307900137643) (lf 130307900137643)) (lf 864785690750451723)) (node (node (lf 26940786663461) (lf 8486529189186280128556) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 8634085144969901506636) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040055) (lf 6494001586253917896712) (lf 2040055) (lf 2040055)) (lf 1026943867054456843))) (node (node (node (lf 79791760605869320014209030) (lf 8412697165899917639704) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 169328347856916) (lf 8043681236124437119030) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526426865689) (lf 137997836812296) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309867) (lf 8191120065332397817882) (lf 3309867) (lf 3309867))) (node (node (lf 10256632912558071889926) (lf 1008911876090232872) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 175926223028256) (lf 8043735281518988918842) (lf 175926223028256) (lf 175926223028256)) (node (lf 8634112179769926238370) (lf 1130496975696117792) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457393)) (node (node (lf 6375858207) (lf 7084387488397454164012) (lf 6375858207) (lf 6375858207)) (node (lf 126457260597442) (lf 7822338331533634011208) (lf 126457260597442) (lf 126457260597442)) (node (lf 7449960551) (lf 138004682702958) (lf 7449960551) (lf 7449960551)) (lf 126450682724363)) (node (node (lf 10994736881380117200906) (lf 900825483422728244) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1062962225558880396) (lf 8634085149367948017748) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2105595) (lf 6493947545257412608012) (lf 2105595) (lf 2105595)) (lf 819738698689347608))) (node (node (node (lf 11610988677) (lf 864785690750451752) (lf 11610988677) (lf 11610988677)) (node (lf 9076626847213796245654) (lf 8634031089679745056822) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331868826) (lf 137998105247756) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3424567) (lf 101165807894560) (lf 3424567) (lf 3424567))) (node (node (lf 48930482233365) (lf 981896874993221672) (lf 48930482233365) (lf 48930482233365)) (node (lf 9445602264933595545760) (lf 9150593969139103825978) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143526599) (lf 1130507971080994852) (lf 131407143526599) (lf 131407143526599)) (lf 3359103)) (node (node (lf 2886000675) (lf 9150449846254446313516) (lf 2886000675) (lf 2886000675)) (node (lf 5973286921) (lf 8486484168583169130568) (lf 5973286921) (lf 5973286921)) (node (lf 974931) (lf 1130517868967493702) (lf 974931) (lf 974931)) (lf 981886979388424203)) (node (node (lf 1351106279510458404) (lf 1008918473160097844) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6510223437) (lf 9150593986731289870426) (lf 6510223437) (lf 6510223437)) (node (lf 17249018081) (lf 7453340366678639755276) (lf 17249018081) (lf 17249018081)) (lf 8043555118842196099096)))) (node (node (node (node (lf 106663500726404) (lf 8633913979596758794264) (lf 106663500726404) (lf 106663500726404)) (node (lf 1958059) (lf 1053967664244621364) (lf 1958059) (lf 1958059)) (node (lf 1744981) (lf 1053965466563592288) (lf 1744981) (lf 1744981)) (node (lf 3260685) (lf 999880487445659668) (lf 3260685) (lf 3260685))) (node (node (lf 1204243) (lf 128649974415400) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 9150639002936354357302) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338129) (lf 1130493676490096662) (lf 6510338129) (lf 6510338129)) (node (lf 3227975) (lf 855785095679164458) (lf 3227975) (lf 3227975))) (node (node (lf 10404224882845061103626) (lf 1026943867054456872) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 117111478853827) (lf 8043699256020504772672) (lf 117111478853827) (lf 117111478853827)) (node (lf 8120999977) (lf 138001058709546) (lf 8120999977) (lf 8120999977)) (lf 119852807553035)) (node (node (lf 125355399856260) (lf 954857687458938924) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314784459) (lf 8486457149184428113996) (lf 129207314784459) (lf 129207314784459)) (node (lf 1728691) (lf 828743704423596040) (lf 1728691) (lf 1728691)) (lf 1035940071326973963))) (node (node (node (lf 11074183301) (lf 7822338305145354944536) (lf 11074183301) (lf 11074183301)) (node (lf 12886352044) (lf 837769594705231926) (lf 12886352044) (lf 12886352044)) (node (lf 16577716423) (lf 1130493675550572552) (lf 16577716423) (lf 16577716423)) (node (lf 3326235) (lf 101165136805910) (lf 3326235) (lf 3326235))) (node (node (lf 10182981044251920580612) (lf 918836583665713192) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823350956087) (lf 8412616119798322495546) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859683) (lf 1130496975293464602) (lf 1859683) (lf 1859683)) (node (lf 3391845) (lf 114361558040656) (lf 3391845) (lf 3391845))) (node (node (lf 103364831690892) (lf 900814488306352172) (lf 103364831690892) (lf 103364831690892)) (node (lf 8412634141899923931268) (lf 8486511185782886891584) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224444023324234498218) (lf 1103496269726875696) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 1026915279751708683)) (node (node (lf 3288670247) (lf 9150638997438796218412) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082885) (lf 9150621000632472748108) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023607) (lf 6494019600652427411464) (lf 2023607) (lf 2023607)) (lf 123153758814219))) (node (node (node (lf 13422895236) (lf 981868290106933272) (lf 13422895236) (lf 13422895236)) (node (lf 34638307581975) (lf 8633977046484216512566) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426767385) (lf 1130485979237498892) (lf 66526426767385) (lf 66526426767385)) (node (lf 3457325) (lf 7453340374375221149722) (lf 3457325) (lf 3457325))) (node (node (lf 10268893331) (lf 1116998268757737512) (lf 10268893331) (lf 10268893331)) (node (lf 106115691389105) (lf 8634031091878768312378) (lf 106115691389105) (lf 106115691389105)) (node (lf 125909316706469) (lf 1130511269347491872) (lf 125909316706469) (lf 125909316706469)) (lf 3391859)) (node (node (lf 10625612834976808763408) (lf 8043618180232095678508) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 4899528773) (lf 8486421118188385828936) (lf 4899528773) (lf 4899528773)) (node (lf 69826438324327) (lf 1130517868430622782) (lf 69826438324327) (lf 69826438324327)) (lf 837769590141796363)) (node (node (lf 102815948431523) (lf 1053947873035026484) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 8634103163766457532500) (lf 6376005711) (lf 6376005711)) (node (lf 2105581) (lf 6272613637970259607564) (lf 2105581) (lf 2105581)) (lf 918817891967893528))) (node (node (node (lf 112161729912964) (lf 1008900880973791272) (lf 112161729912964) (lf 112161729912964)) (node (lf 136902151184567) (lf 8412697182392592056374) (lf 136902151184567) (lf 136902151184567)) (node (lf 745557) (lf 1130488178797658132) (lf 745557) (lf 745557)) (node (lf 3473723) (lf 8781587015776552484896) (lf 3473723) (lf 3473723))) (node (node (lf 84122774184073) (lf 1053954470104891432) (lf 84122774184073) (lf 84122774184073)) (node (lf 4765294659) (lf 8634112156672061128762) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846534) (lf 1103496268921569316) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3473791)) (node (node (lf 15235063971) (lf 8265042159511796252716) (lf 15235063971) (lf 15235063971)) (node (lf 114912455598217) (lf 8486511190180933402696) (lf 114912455598217) (lf 114912455598217)) (node (lf 679987) (lf 1130534361642156102) (lf 679987) (lf 679987)) (lf 1116994970222805003)) (node (node (lf 97318390292645) (lf 981901273039798324) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159329734856) (lf 9150612001129799385178) (lf 123159329734856) (lf 123159329734856)) (node (lf 3162371) (lf 1071933684510818316) (lf 3162371) (lf 3162371)) (lf 900803493190074392))))))
set_option maxRecDepth 524288 in
private def p33596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x674069862f0c0219040b0849b094a3d6a7bcc2211a360d1c62d8fa701ce01247d28085040a352404c8f7302b217541678f8f05a2041c0af8cb70c820674300862f01a90d1e7d28085040634bc1108d1b02ee08146a480690baa3de416782d1068d3de67d28085040a35240de82031a5e05dc12e8f831ef13e9e7d2803b00b53e960428fa3842e3be27d0c6f30c713be62ed85d9043a08321adc3af0ba6174478a83c7078635fc6b88d9100960f7417f835b1f3a365c24c849b1df13e7e378869a9f3b0f74025815101123e6e31286031f331a7c1a44085810a355a7cbc6011f2b19040b04f938c8e1bc43204f9182be02247b686409f1f176c2eb85d5059e3e3610b82fa9f17180430880509f1302247c3c6251eff180c31980d4810b021410e8d2f00d2176c2ea8221042e346c6a4817703da07bc6818c7b00763dfc16782d105c233ac1a38c5b00b606640868019136e04f21a3c34701ce03d40778c99196e0fce05480e4868f06f404c8f730092057c32086430c02180c31086470c2a02240d5805700a213b41a383f3005235fc6c88ef11ae13dfe10e8d2f010a085c6a481ed1a0607bc63d82211a3605dc12e826b1efe32da7c1c0490352191c3008611012a3dcc7c180ef000201427bfc03b033200644db8cd3029a02947bf813919d63e0c62d8f85821a016a7c1c04901de06f406981a91f0318d4368864c9eff334c052814d0092176c64c813d1dfe316c0758025037a02542e4c0d300a218bc3788610810b02142e48221042e346c6a481b70336340a7bbc05d06fa110a7b0c3af072d18b61708d568c1f026c6c841cf87860ea20cec09f014a3d82042c19d0ba222142ea8875043a34bc0e785c90c1e130438887130ba621f444480850b32163415c862d059e097411082171a3609dc6a481a90c96180c3128f770112023c04c809518f633ac62d8f7d821e3dee018805a9eef3bdc1c985f50a5e1b2637d86678dea1b22316cd5705a21c44389808505c20b7c67586671a9106762ed85d70346067409e80a90c5a085c17d826b1eeb040407249bb8c9e022430386288c5b17544dd82ce834717542e98f70810b3dcc675808519a6053465b819d817a355a0cdc19b002a068a05ec5d504d60b8416740859ee633ac04180810b92183c2ea85d3025a04bc09880130032027c0588c9918f632dc015806f0c3a180c3168085033a340c0c88f7d01793dce2ea85d3028a051c7b9460582ee06a2042c0850baa174c110821d1eea346c6978d9702ee12647bb82cf04ba06a432686050c6a3dec669812d013e02c40558cb71932035c7bec0ed1b293dee0a68f79937632da7bbcf7719a605140b68cea9eef17542e9812d02da02c46758147196d3dd62ea85d302aa05447b9ccb719a63dc6058812c9edf08ec04486631edb1bc431046678ba6026411d86630cce180430286210c8a022477b8d971ed712647b4c49b02c93bde2e985d107d20f944a7cd7f1e2a36222e4c5c90b2a163411082171a3635240df88870a02143444146d78b2e3bda2e4c5d5129e0b3c2ec85d70b2a16342c284e509c6172402182df033235240bc8d1b0a0206fc44184f30ae235fc7788d908c1b183436b4f678bb216542c28035006e13a27b2c017003a06627b1c0371ddd3d864db8cd29ebf11fc4d4494f9376253a7aec5970b0a0cbc21849b78baa174c096494f9eba17642cb85950b1a1614271850108923bc46c882170ae23522307c94f0c1e26e44db8f5d84d2355a4ddc26b1aad26de2ca858d0a0214344db46f78b2e1634224460f93760ae44a78f5d0bea1bdc307868b0bae16342c28f470b9636544b9828104d60b5c3fc80f1196d3d762eb85970b1a161424485cb04d6111a7adc4991b2d3cbe2ca858d0a01253e11085950b1a253c28089b6929f253c1108f2f1a353d662d383290861182614b86790cf6183c30486690cea09540dd82609e673ccc33c4f578b4e172a0c0c181030616827aac5a30b8d3d267a486f69ea7038413b4f518b5617ca7a7c6e91e9b1bd43354f4b8d1e0b527a4c60f0dce17127a3c5b90b4617e413f85ca9e8b16ac2e24f439e12007a7a0c60f0d153cfe24189969e7b16c42f94f3b82ba0b5a79cc60f0d160b5a79bc2d704c61a2c339c6f90ce519b62d3840d019210ca305c66d05ae182c3474f358dee3cce37c86689e63090c12b4f2f834e2202370c6e10b013cb601f819c9e5705b425e4f298c1619dc1314f278dda19b2792c0190036135a791c5950b0e3b8a790c54d066a0f4278fc5a508613c76009801b06793c6e0be817b1e253c661528f17843a3c4a78ac30d07590aa62ea82af05513c4e2ea82a89e2316dc2e64f0f856617a2786c10900b93c2e36886349e1305f40bf85a09e0f17441d64f058b6e171a781c58f0b36111a2e7c5f90b9d3c062da85cc9dff043c02d4efd8b46173a77dc5d10baa2c1a77cc34907f61a6c37886ac9def16342234ef58bae12f2259c4b30bd13bce628846d18b1111622384450b763bc2774c3071dd13bc61bc830506ad3bbe1bf805e9ddb12bc24c4eeb86fe0172774c3bf07493b9e2d6845d0b893b9615b85e89dc70ad42f446bf8dea1afa770c5510bd13b7e2f886e71dbb1be437b4edb8b36164476cc5031daf088c27f4ed58b5a1712769c4110826007a768c24705760a52767c23303ed3b361fa83f91771) (ReplayFast.packedGroup 6 0x6943f580f101d2333c8128c94834b01d42ea81a505a20b3c12e85d1119624e40a380d10ba6246439485990b1a088413b82810e4e24dc44f86790d0216ac12286f90d2a19a4345870104ae0b542f980a1013215da0d2c5d111ba0694817d02f0df6415637a867b0e4d40be2e985d1123224e42eb902f126e3d44244848b20a712e4491502f8b0a16342eb85ca91ff03a412b41a5834a1c9a237c24504ad01d62e885d51196176c2eb8cc519ba068c6548075045211bc46e82f7113e0694442c245052d06962e889390baa232c2ca858d0cf219f434086f90dda1a5437386770e021acc45a82470b6209840d285f109e2155428089308d6709fc13e89370fd616ac07885c488df17442ea88cb1e8240ba03accdd0ba2176c2eb82f91a6a23741198d35013233140d18ca9028e174c2e8891912721ca42ed85d9110a11bc1068135191a0284393868100ea1a5438086b28e4f17442ea902f11951ace2f885f50b6215de2468fb288df17442ea88cb03960a6403a821f1ac901d634086950e021acc2e985d1123224e403a83ed07ce17cc2bb846e80eb174444285d312321ca439380890c421bc430c848111fe01d403e8c6ca08f0b442e885d5149e411c77d504d8ba21754826505199a633042e98efb0bda3344827ceed1f5925d62e885d512ca270415e8974a09b293c55850498ba217548248964a09732f466285990b1a17442ea8c9b04f6097c5278a3aa09327041608952949f174452782bb05822d4a527c5d115420af45274f4185aa3d0433c5047857e28ea822c1d70ca61b9432590439faa41062768568a07f091412a503d9aba0f9c6b2503b8ba217540f49039803226da81bc0ab025940d60e582ed0262319463581f119e540ce011802518da04d46465031848e0b0414b502f852e091444f502d997e14b4665502b8206016a779cef3187540a61f483e5200d409e0e18ceca04b02ac4db501d844a4072811c5d505060a04167502199c6051c657500f84d60392800c24520013fde7fb8c9b028a3272632d00f18ca31a280fc597089140762b68084a03715bc6c1501987d60f9c1f08c6f1f5231c46c1837d1ef300c402f46038ba617446938f151a490d1e02480890c4a180c32585d102ee3f541a384ed1ee63de280bc5d30ba20ea463783af004601c280ac0a51f65404e07580d2a02302540478c34987f06dc0de8c3ea01f07cc0f78cee8ac315bc67240bd8baa09ac05e82cf05a208742b08099011e3fec631900580621596083805a8ac3068c7d385db0ac2335c2b280e7020e04046218c8702be3fd430ac6430c031b9430a45618346176c2b08565a02203922b0c0e7020e04042b086010c2219040af8c3d1fea32022b0c0490ba21884323808907ce0fac80281bd1faa15842b28938a00b174c2e88c511e2a313a7fac049037a3fd27fec085044217548049005201e3ff40d1826b017a32f41678cd505a2051480980e501ce041c62080451f21404e0d185db202302a409e4ffd8442403c80280850ba632847fe814702aa335468c8eed0ade344a807c069043a3412802c099200a33527fec22119423ff402380852012175404486250c0618cc8078cd505c20b3c12e8fb2a01f403c0788d16a01f3ff4806c04701a9402e2968d10a013174c2e883e707d6401e6888f151a1d3ece0238fb2a00b02540478c411efa319a7fec09f014a3ff2801c09d0111400612a8f33052d3ffe37c86789ffb26dc65e4c6f8ba6174478a83a918de0f0c6bb4ffb8132025461e4ff987fa05c27fbc147029a32e2632c1ed18c93c360198f0c9feb0094028466b8cd609527f9cd1109ea35ca332c66500e53fc62e985d1197a332c27a8f1519913fbe6bb84411b193fb6637844118f13fae2ae8fe98aae302a0e9c069009205dc7ea81d30c921bcc3284fb79f6e192a7f3c16d05f53f960248fd49fc7022403886210de21862581c5d50ba22c0c2ac8afe9fc3176c7ef805d020603fc09e4fdf8bb600c401981409f530f9c1f58d728c0f191c32786010c0e18443518fa89fbb180c31280889fb7022431086250c02180c308869f1f533ea402a4fd98092012c6874fd799d202f46aa4fd582ee06aa7e9cd3b1f9f13d47e741cf8ba617440e74fd18bb6175c2ea85990b1a09dc17d82ce9f9f0c0c1a74fc98baa09747e482ce9f9b04c466c4fcb82da12627e4c2e11a653f1e2e985d107ce0fac7e2cd3d1e2a34ea7e1cf151af93f066648f1519953efe028800101a53ef62b78d528ccb186c37986649f733ee40444fb59f6a02227ddc6e50c653ee63198fb78dca18927dac6271e16034a7d9c0890c4a180c31980da9f6315bc62a4faf8ade32c27d6c56f19993eae0a6815119693ea6002834a9f4f019c0348cbe9f4b33040a68ca49edb02247b686109f071b4431e4f798aba24e27b9c5d5039a233c2af88c89eb7175416f8269059d067610b862c810b021410b8d48810b067404285db0bb208a4316c21d04150d1e02485d501123dbc31282d10c060b3c325825d03510676316825d1f4a02141028d49068e316c04a8045033a33ac1018d2f044204e468d8c99037a181401286470c0218440288d5701d609ac65b462d833a33ac2ea862d059d0d1e0ce8ceb1f4a00ec77f8d56833b3e9404282051a92174c7b980990442346c024834718b63e9c0738f7904ba355c1358cb71b2a)) (q (ReplayFast.packedGroup 6 0x333a36bc5db05da04f22bbc6d70aee30ea3b5c6d718761dac2bb8cba8ed701d42e8819110d23d9c02d45778aee016a36bc109198609fc03a85d10dae149443746d781d603d464d8cb904da0bb4304ccbd037a33022bbc0b90bb60dfe01d814082c70d8466341098bb60dfc0ac8109027a175c2ed8609208e413415c837f02b20be40848075042a058c642892b0376320a0b1c6d7136e027c2e980750c1215dc084837f116a174440a876b208e052407480d30c5e1bc432081630936126245ac81502b222d42eb85db208e413415c815912560be245ac5d10346175c2ed9047209a0ae417c8c9f1396063411e8952902b068c40a85d70bb6411c82682b902b20be410a8ca1125606ec64f48158582175c2ed9047209a0ae40ac82f904be08540ac85db0ba6050c2e88c0b145624ac676818d138201f42408bc28daf068c36b467982be3dfc321437f8c12411c82682b90bb6175c1bf867905f232e40d18c9d04be085466a467982121824823904d0bb6176433c8c7f034604c463e8c5d04be322c64282ed04363224643820d03de412233cc5770c120b0408485850ba2165c45a86090aee411c82682c102d219e42e880bb14550dfe3049047209a0dfc0b485d10ba62a0c55081090c12411c826881502da232c54648158c1215dc33c8815208e413407580f9199e17442e98a831542068c0b68a8d0916126465a4815902a18242e88aa10ba62a0c823904d02da2a34245849918b1205608485770c12411c826807502d216142e885970cf2016c01a80371ece10d454a89cb14ee064405d8c8286ff04243049047209a0ae42ed85d705ee32e464081a3193a205461e837f00b63ff6018814286ff32042c285d70ba2165c1418a9f0866339c53b8429089e114c66f8a8d06fe297a40ac5d1021201340758113102904268128108992b3d7464a4f8f8da2189a7aecf5d193a03ec61c4f5d81e603c461e4c959966339c0778c5682131824823904d0572176c2eb8c9502120bd408582f88213182415c9047209a32540848f39987601d40e08215197904262ed85d70212043417b4c958aee18241f98c9b0cf2325477dcc3b195700cc02d4c9581e6333a33cc5d1102a0b0443845778c12411c82682b90cf215dc64d8c95015203942ed85d7020203f417b4c958aee1824823904d0ba6325466884990bb605b409e4c958aee174c2e885d515d63bec3049047209a0ae42f6848b19a62bd40b685db0bae086417c4577a04a16142cb8433034619e463e85d10baa1824823904d0bae2b7c2bb89d30176207c0b48283160a32cc22784530852044c57a8ac319560dfe1bf84bc8cf317442ea85d315d619e4336847f15bd2d4e0b4813c8cf317542e88a3b103e182412f9047209a19e46618cbd16a60bb4111905096a732e40788cce8cf3409433c85d50ba2207c5a98c8101e232525a9c5d50ba2174c5758efb02da2bd4465c48b0932325a33cc5d10baa274c40f85850b2e02e405d86788c1301d42e885d50c122d4c0d28cc51a9640946468f39103e0a1407488cb05da337279cc5d30baa17440689025191a04b400985850bae165c6b0843315be10a46ac8f3915ea05ac0898eef09793ce62c2858d0bae17442ea844f0b8e2c12465c5d10baa274c2ed85d70bb234d417c88cb026233dc108818d12c92d4e03a8221042e3ce45a98d091a6606dc67a4f398baa18242e88a3b00ea085c11282210b2a163439481a70a022bfa33cc43315bd18262e886091396174430480750b0a16542ec8245052e19e437c866904aa062c0c884e515292d4e7c78cc3042e26dc098801900263be40cc4939897a1262495c5d30baa04b42ed8019002602ac10281989197176c2e985d70bb2175411482f9025a04c400c801302d2066402d820d189606f410d8d0a840b08140a147299ffa341a304c60911961ca433a48cb848e16c413180d111963cf437d87298dea19ec8184609848e01d42e88729186616b43048a2a8e53091c2e8872916a601d414b86790df219a44958d4b0442085c5158d091a6606dc12a492b8b0a17442cb8283145621c412b80b9017622d62198bec8e5301d445a82470e5123fe2d68261037e0b52465c58d0b2e122422348b58ba201d44e582450e530a5c33c86f90d161c9e11b82d48dd73ce433c40758baa174403a88cb0dd6237449c82bd02b20b5c82a868c8dd701d42e885d3123205b423e89228d671bb437541a5998a068c65440758ba2175446589390bb6175c03a82b9057a0b0446e88b505ee09fc13e8937113e1fac2d58245034a1acc39382570ce21a5437785c508ae117c48688ef1eba145c49547278ba21fac2ed85850b2e02e405d80f5121a10d409e8143007a068c02d8c388d6709f43f5889f0d663d3c47f41a58ba21754465893900ea0b0445a85db0bae0ae415e88dd05ee227c13e8cb9034632740d29025190106962e887eb0b0a165c05c80bb01d6243461e8435006e17443f5805b01d630f203ac075034a089410b80850ada33620d2c0750ba224e42eb81a50fd640bc81189370b561c9c33c86810df21a5437387010b8a3d44252848920a5069607381a500ea15dc39480f520ae09ac64d8c39136e004c02d50578ba217544658939116a091c2d882630cea1bd433d82968e531ca40d1826b01ca02a463f47299936409463e4577994e068c66141a58ba2) (ReplayFast.packedGroup 6 0x40ba83fc2251ab941f6149907d043e416a83ec29308da047403380450ba617441f4907907de087c693906d20f70ea40458023075e3f8a83cc46d0ba6174483a83ad05fa3e7483bc21f1a513e76033809706ca3e7283ac21f1a4d41ce312860100a941c663c81cf1b1941be63d81cf1b2140be6b18d5f18da11b4817506d9a5a31a4694846d039e349a835ccb71aca02941498124a0d332a4657906783ae0e62832c6270da21adc6908cd71a5a34bc2f68491094a34aa645c5ed191541368269063996a11b46575061996e0f9c657505f8c060f9c697494f8ba617444a7505d8ba617446ad8d631e2a11b46ae505b8c0611b469644958bda125282cc3af0751415e07580d4a0ab011407780d4a0a701d4816d02d19a50e662968398872b176c09f41d7852600340078125072a075a828c1c906d23f6e0228fda82c70bf4183816306914136052811ea09707b44b45015a02a328a824cf151b0d40e62358aea9f533ea46bf83e31b1140d63108088a05f073c6ae495785a60a4c4ab50299f4e32fc0bb89ba9f83174c2e883e507d23f02811c5d30ba20f941f48d5d1f873c546ad4fbf9f86361a7dbc52d1f6d3eee2968aea937726ec0d54fb787323dfe00681209edb0afc4674a8d8ba617441f383eb15191b7e37a86df0b013d9e32786bb0c6e036a7adc2bd11452a562e985d5152a0aec15f8aee948f174c2ea8a4716760b04555415f81de057a7a8c00101a93ce602281b9004e014277dc55b15050b0e14982c29def3db402b4cf586de3582676c11f1efe18ea655c0ef012606f42e44c8b8a5a361a641c023004a319c09a8c849903174c2e890288b93011462e86bb0c9e06a400580030b91317602286170c6e3efa5e1c3ed1ded2b0e7db81ac952b174c2ea8a87057a28d2546cce31e2a3382515c3e50111274e69a825f194902fe052814d00d20a4c12f811f017e3eec31d49cba08e2ac24bac62903a21aec32b4827904e334a0e1c17b0385209e1498d2e8d331b9434c47fb82f6083230ec2131a0915de054900e8a5300ec10182fb82f6066216fcd1d052634d20e1c5d10baa07fc0f4419d808a022c03780530223180430e40bf814a034a03ac07502120b7c07b87fb033a40e417d8577009a02fc088827d104e067c2c285d90b2a138c0d185d10baa14a408980ab003e0c845618b17038627b217dc1a30bb616642c685d902623e8c4e9419d8ff603dc0ce813110e1067607b81a30ff6042402685db0b3216342ec80bf033a09ec10d82fb041d06762ed85d90339203610b820a8ff7272c07b810900ea013451587fb017e044440681a30b32163413d8215039233ca335c6f50cd520564db80ab02851fee07b81a3139628ac64f903b00ea04242cc858d026204bc64180eb19ea1fec0b4880d04f633dc4ba8c65042a33ca406c21704d233cc0de8cec8ff703dc81d8cef0ba220343fd9035102928ae07b8827207206624efc0f901e631f24e0c22b05b5209e2e985d5002604b216fc5d1145603dc16f81310ba2175458389cb0346042441389c10bb616642c685d920020ae44e9c27b043608541064827936e004c00c8131034616642c681eb207606646328cf3042e209a4e5c1c700e9254e15e82d490e3176c2ec86098422084c107457781ee042402685d1017e15dc0888281145115de16f8109017e03dc0268111050209f403a85d10baa2d4458281c3857a070a17dc13502250b7e03a810901ee013405f81110ba20a0461985d3181616142ca85d90a52147c5ca8c2b09c60cbc23f8bec83870914800829703863d02088c1a3204a044205fc1090aee0bec13f82d1008a03dc12e85d30ba217544db809f01561824438881f10b62034437824505be057c6408953017e034a4a9c15502a63d4414b867b8df618ae37a867a817f009431786f10c5611fc05f415f808a024c0a3815f01a63eec32142df8aee0bec2e880f70c1220342ea881f034601d42ed85d705be329417c81c30572400216fc0f7034604242cc858d05be209e10a827a85f715dc07b85db0bae0bec4958075038e33d22bbc0f700ea17443048577104e254c16a81c3102a20324a9c5d30ba2216c2ea881f10e2175c34686930dea1a5433d8701052e15e42f98489091612e44314609809a068c64a40f7821201d42ed85d712a633044e58609197203dc61d81bd198632f4134826d198a0be464d80ef0aed03de4e580f7195631fa304c9cb01ee31fc77d89cb12a6330408480750ba616342cb81bd198632f4304826d198a326c667844701e63f2c2bb49cb80ea03dc63f89531982272c0e48c3a93970434661495381ee31fc08485990b1a3ce4019805b021a03fc10b82748aef17442ea857681ef042403a80f7198609f44a98105021e30ec304904b03920854660460984d2085c30449538bb602e409e48cb842e330207bccc301ee232a36bc6b30d1d03de36b80f7021217442ea89d31456277c40682bd01d633141358c9a8daf1b5c465c2ed18751b5e36b80f7102a22d607c8cce902b17442ea8871103e209c3b5c2bd20011b5e07b810900ea17442ea8cc305da30ec0e181b9198232f47ad826d198a326c075857790e2207c15e882685db3f7c02d40f7821201d42e88cc30dae20342bb8cbb102a0bb465c80f7199d1b5e66180b9021201d43b5857719761b5c40accc1036e32f41368c9b01da))) (q (q (ReplayFast.packedGroup 6 0x195410a816703aa08cc6a4481f8ba217542e98499057216642c6881f04323ea47d58d1b0882097c13d8a3a903f0ae424485db0ba616642c685d70ba2175484e844104f6411c55882f902de3bb440f908f01e6362a84ec2b90bb6174c2eb85d10baa35dc69d8eed19c20be430ac2d31561015e2e984990936053c022834507c60f747d486651b063bb46718d850432088c07d8d3d1a2206f416980570c2a059a0afc14f058a019c02280890c4a1b94319815f08d635cc2208caf014a03540798d84a13301147d580a501aa03cc6ca5097a0a215a2847cfef1961414602284ed038226ea7d5cd7f088232da686c14f00ce3eaa0afc11100ce053c02280890c4a1b9434f86230de60a4c235866502be0d22332c3671b09057e31c8067001a047a088c14f058a019c2e985d10baa057c1c68f1507520eb41d7801d060e3434848821b043e07a410981eb0222253c6878d3b1ace0f840de802918de199484741118ba2174c78a83eb07ba35c483790510052044403950918ba60e3408d85db0c060f74694908b839e3f76776813e9a1b174c2e883ad060e0bf478a80451fba086c10f82130112188431286f10dca184434f90511a1a42446874d0d808a0d241a7836109ea34327eec5d30ba20eb417e838d008a180c84b8fdd0d3d057e0a782c50ba63f5c0af908b07d63ea41f083e720be11046c1821b20c23bb4804825f19c632ac1098d3ca117053c1628067008a022431286e50d3e18cc845821b1a4e426484dcd250882328c05280d501e634aa84cc21b0606425e022834906ce34aa845c15f00ce053c02280890c4a1b9431982c520e2084c845909508d635cc2208fab195d42560228d0f0882328405280d501e6345a849c04513a6350c65280f301b1424631286e50c96188437886630c2201142e885d51a7606f484781eb03d200640b9817b035233ec12e825f1e7232b407380e4a11f174c11d82d30ade33847768d76a117019c0a7804501121894372864b0d3e0d148458d111fe634f40de81ab001e0d3a845c067008a022431286e50d3e0c0c82c834906ce345a82cc303008a022431286e50d3e4162838c067029e011404486250dca1a7c6938d05211634942209070a11701147e7415f858a3f5c15c85d30b3216346978d890436346c8458fa907b60e4c2208d9104f632dc7769047014a097c0af8ceaa11734bc10d8d1b029e019c02280890c4a1b9434f908b1afe11047d58cb6a1170c0c845908d86ce3652845c045069142261098d2e9faf088c0a782191fae3f6c220821f1a0a34ac68e8ca301e606f412f85c89fb73f6c83fc3e320e93f5e0a78067008a022431286e50d3e3f5c7ed9079829e019c220821f1a0a41c67d58ca29fb7087c6924fd7808a41d4181834906ce087c6954fab814a097c7d942c58ba61744162846720fe3c546be8fdb20e2421c6b190791f5605147eb50799b2e41e41f58067008a05dc10b84f5211226ea843d07100ce053c84350718116025c83850879b2e17442e98f151afa0fac02280890c421bc430c90871a8a15bc6c681cf208a31e2843c5d10ba63c548438d971afa0fac02280890c4a1b9434f82151b2e35f41f580451a3213d41a64fdb858a119c6cb85d10ba641fc78a8d7d07d6019c696821b1a3213d4845821d1ac6053c7ed508b88ce34b404a82131a893f6e10d8d19210e17442e98f151afa084c7ed9089837a3512843c5d10ba63c546be836106ca35bc7748d8ca1071414840c4f515fd41fe233846b1b0d41e61108d18a0b313d41a7504583de416482250738e5234226b2c0851ac941460228d1b1afe35246b881bd00520d8402a5045804601ca817c09520fd18060de8346858b019c02285d30ba240bc16290451e2a087c1d68d7d1a5a0c1c6b7802906c241446c681cf18f2022c10c82231a8a34640f78177037a074402a86010ca541460338045012e0f7410c8223044a351468c8d63037a053c8395045858a40bc03380450ba2361c10c8223044a087c6a28d191ac634b404a8177037a053c8288393208941460228f9d8ba24202162c0670ba617440a8846d0432088c112821f1f3a0b14690905d1aba34d41d483bf075a025417e904121050b167ce83ef043e088c10c846d02a240bc03385d30ba2414478a83a9039e0efc1d682fd20f2421402285d10ad213b48418d0f058a34ea841c04507d23f748415085812a022c6355083808a1a7c325834b06c2343469b8177037a06aa83cc46d02a2019c022906d1a3a180c6828d230116008c1f481bd2109414610f8223043201146938d3d1a220254162c1bd05891a1604a83e909e64142162c1770ba215a427681ab1376192c24686e50ca61a140e8823305893e76111821908da054403385d30ba241e48418f15075a0bf418390411f3942161b09073a0e602227cec15100ce3e746898d411aee35ac0de809507d20d847ed4f9d82a2019c022809707be3e746878d3b02ee06f44dd5083808a17446c18d3d1a22025c1ef8177037a420682089baa0f3087c2369078a0ff085c69e495798e208340f78956a0fb07047ea507b801a0d2283cd0790c0540be817907b044a358a83dc293043e34b2817d07d205e089482e502fa0fa11b408e8067008a174c2e883e920fe0fbc112902f20f6357283fc46d20fa174c2ec85d120fe0ea41d682fd060e0f6403682251f3a) (ReplayFast.packedGroup 6 0x3c546ae82191aca022431186f30c721a943948f7e9fbb174c2e883df07b63efa7e8c21900ce053c02280890c461bcc31c814f00a6019c58386270da21adc0a7805321123c1c2f684910946084c6954fc98ba616542c685d11afa35fc28285ed1fd2301a7d2c04501121884378861100aa000c4dd4f7f87320442783c2131a5933ee31186f30c72053c029806719574224583c29302451ca602980671efd0d1e0a78067008a00140eb80551a4a06e40e18cfa858b019c02283dd06ca08641a38d6302a20b121a3c21906ca0f740338045029e0b1604486250dca1a7c0afc34506920d3417e83031ada3fcc6c441118426348205ec14f00a6019c0068303024a0a4c83a4053858a04440298093012a025c1c18217103d014e0298221160d014e0af80530ba60b1424c849b0912046c02685d10baa3c1c2aa8b071f4a3f2477680bd1e2a11047fb8fd1192a1ca41a38a8d1f8e41840528cab20aa097431782cf0de20b447a8c64102cd0d1e03380450112188431286f10dca1844319821d1fba06f41a380511ea2328a7eec81f194a35360529054817b16342cb8d0f19c234ec2248145017a35327e4c0670ba617446898d411aee423c0de8f15029a360c1f38347043a34a27d2c217160d3c1e0888d65044a2c1a77bc2251ac92c1e16281110ba612640af8053093601346ad8d5f1ac20e0c2208eed1eba051465480a520aa3e5c317415f8222057c1118d6507c20884583415f87de014c2e982c5093204442eb815f1aca0f8458382171ad6110425e856f00ce046c7d28ca5014a3f247d94b0780a60b140888067008a0e8e6ad844119523584052814d01e63e220afc1110432014c2e985d1044a356c0af8f1507b635720afc053058a044403380451a16356c69a81bd088232a46b0814d01e60dcc77b4053858a0444033804502be0e8c1118d6504420fac6b0838306ce051407d80890c42189437886e50c221a7c0298b03800a0d221d1c15f160e0d1408882c500ce01142e985950b1a17541d18d650a0a0fac332869f0dca18940448145023a207c5818eed19aa13d40de88c8960716341a285950a0a344c27a8b028707174c1c143a382be0e8c1f182c50ba6044408d85db044a357c6b3d08b1ab90e8e08883a306ce08946b043a382be2c1c03380450746022431086250de21b94308869f06920bf400283031ada015469e81bd1a210e8e08882c50ba6051411283839abe3bb466e415f960e04440af82231ace35920afc36507ba2c1c2e982c50932126c0888067008a362c6b2815f023a02241c183a282bf16341a285950a0a057a6c5c36507ba0114112821f1a42342c69a8177037a345c1a482fd060635b46ae4d178ba21a8c35d864f208206aa583c21502220b140338045043235941f58b070cca1a7c37286250112051468b821719b9345e2e98eed042e357a332c3eb068a011468b82fd060635b47f98665069935b62e98f069a2f0fac0228349069e0d9c27a8d16960f044410c8d65160e13d410b8d0a960f011416285d30932126c0888345043235941b28b0707460fac2c685950a0a019c6b68b0287470fac1a285d30ba2188431286f10dca1ab434f83fb06920d341d782fd07463fca583c36502220d1410c8d6507d616342ca85050ba60b1424c849b00ce011418183490d361a7c37886e50d5a18941fd8391160e35b608e8088960f17442ea8b069ad715bc69d4d678442318e2b78d34960f2c0c2ae8b0687071894372869f06ca0114181834882bf2c0c27a856f1a0d044616285d30b3216342e885d50572044404980950116025c40f836b0526057c10a8c6f07063bb46718ce119aa110410c827b193a33ac12f852d14750e0e15c84890b3216342e885d51b063fbc8478d1304f6097c10c8a3b0a5a36420afc2c50222024c045809718c6025440f836b052601342e985950b1a17442ea8345042a08640af906f0a0a073c1d48d13078e13d40ea83831581318e2e98c751dda318a0afc3450ba616542c685d10baa0864282815f1dda338c6758cd50a5a42020afcd831b2214b40af481f8ba633647768d4086d7174c1ad8eed0426335a1adc2131a51057e1a285950b1a17442ea90831a25044616285db0ba617642e885d50222072c149815f071a3c5440f835b06d6085469d8ced18de088c84e806d03de253c2b1820d12d133b61f08223129d0dae2e985d1058a0eb41838f151ace0bf41d483af0236176c6878ced043234ec2ff81bd005201141b580550c261bcc34b847f063533b62e885d31e2a0e3408d85db129e0f842ffcc6f1aee01b47ee435b903e0b140af811107d60f741ad82230023174c2e883ad060e0bf400d82190022073c77685db023604fa008c067008a344c6a08d6b02ee06f4014836100aa184437885ff0c8e004430280a3014a09746498cb101ca04046a9435b8ba6174416283a900ce046c2ed835b1fba364240fc15f0ba6174416283ad060e3c5424c83a9075e0bf4033814f008a022431086f10d5a1894372869f103e186424d90171af60dcc1fd481f808a0d240eac36706c235b20afc1110526053c1628067008a057c02b81d51ae611046578d85014a03cc676463b8c661b9431d811e83ab0b14088815f00ae174c24c849b0526053c033804d07ce0f6c1c9881f04463ea484c8d91088218bc31a8eed0de21b446758c950c82)) (q (ReplayFast.packedGroup 6 0x174400780bd18c6342a05ec067008a022431186f30c72014c583400f9af600346c580bd0e52087c3018d051fd20d6403380450112188c37986a500a617442b490510806003c7b04d8b829e05141c183a2817b02f4394805300ce011404486230de618e46c58b071a15362e31286e50c9601142e881bd208502f6394805300ce01142e98d7b043e34840a780891fd2188c1ac83610de6348c31c86a51dd202f483a8397075e100a6bdc00d20ed1ca6006816700a6174c2e88d410e5235ec6a482211a0e362c55d8ef7843a32ac68e4d8b8442341c6a485db0ba616542c685d90ba217541a284f50a0a300c5748f5d039614b40e68d3d134a073c1064d7b8e520ae42aa8ef68e53059c0298067008a34d40a78d8b1a92022431186250c4e1bcc37286d10c72194435286330d6e1ca469d8abb1af6086c8338d1c9af734d46a4814f00a6341c7bf84951a891ca60b38d35029e019c0228d8b01121894372869f1af6086c3944d7b8cca3522394cd1d0e520d9c6a1400d82ce014c2e985990b1a17442ea800d07ba0f841ed8fdd129e33b41128abb1af63c542208d5d1a223d447eb4d7b87c20f741ed894f1fba014c2e985d51a1e356c6b981bd043e35ec8484f5184f632bc581c29304be28d255dc5d30ba23f12006c00d157602142b78b029ad706f48394b039606059c0068abb044202146b58d071ea23d7610e8d1c9ea317442e98f151a7a014c655c52d0382246255dcabb0ade0034655821b00ce01140298b0315763eec0a780890c461bcc35286510c721884378861102363d72655cabb001a2c0c6558fd1029e05347a883a29fa32aec2b7800d00ce011404486210de2184455d8d1b037a3f0c02a83731b293f0e03380450112188c379863900a600040904f5d929e34bc41381d71eba0fd41cb4cab8ade35fa55dc167001a2c0c0298067008a34d469d8d491576053c10d80891a0e189437286331efe32ac6a24f7f8882424a655c14f00ce011404486270da21adc655400d844a088c581800d029e05341d18d5b1ea31104654400d80ce17440068d0b043e318c690400d80ce01145818d8b0112188c37986a50ca218e431086f10c22014c2e985d10ad23d441498f5d024a003400583f520a20e5c8034f519b16087c1ba8fe89b17059c03385d11a6a053c10f82231a3a341c631c177212d2c0e0b380530ba616542c685d1068a2c0c6318221010a14142b783471a0d318e0b38b0300a6318c10d8abb1f862c0c631821b00a6059c7a84c6382ce2c0c03380451b1602240a78c631ac9362e31286e50d3e3dfa581c22502ce088c581814f1b152c0e1b28067008a3f4404486210c46189437886f30dca184431c86510d3e1ca47ae82931a1606f458180548e53019c022816701121894372869f0c461bcc31c81cb00a60b7c3944fd19fa20d9410f8fe980ce174468281bd20823e927e8c1671f93087c68e4fc3829e3eea7a8cabb06ca019c02280890c42188c37886f30c2218e43288f511eba0a4c7ddc56f1ac93d760298067008a0494000800b00aa08bc0e84abb8ba617442ea82df157635227a8cd1d0ade34ba77dcd351a9a352234dc0550c221bc434d83489af70a4c4614167842a059a6a6c5d30baa0a4c2f68aee99f7011484d4c8b8ba617442ea8d7d1a5a365c78a82931f76361a603c05300ce365c69690871b0e2b0e181839895772bac2ac8aee8747053c0a88d6282cf085c0b342c5958602220b3c0530ba617440b382c5043240f41d18fc2858b0b140b3805300ce011455d8d630706051410c83a30112356c31284410dca32a43198d4c9577059c0298067008a174c2e881510432359404486230de618e435283a31ab63c546ae82131f6e34821d1cd651fd2342a0b3c2c500a6174c2cc858d0ba2053c0b383a30932086424d8abb0bfe3c54220827b20c22a54603900904be3bea603c04d0ba6364484c8d951dda18bc7ae8ceb0de23d422ffc5d30236176c2ff8fa89577174c24c8053023617442ea834507d63ea46c883a91dd20ff410981d5104e2aea1d1c5d30ba208645e18d9707d60f9c8248fc882cf053c03380450746086404486250dca1a7c319815f0cca42541d182c5029e019c02280530432022431286e50d3e18cc0af86650c421bc432085d30932126c244804d0b321634686908f1dda301c220827b193a325454a8166980f33846bd80fb02c1057e0229099211a057a1d1c0530ba6175410c83a31a32346c2f68aef052618721d1c14f00ce011410c80890c4e1b4435b80530ba617442ea83a31e2a301c67d829315d6322c5774cfb9e0e053c655c0530929301e0a78067008a022431186f30c72014c65543a380a6174c2ca858d0ba214147e48cfb068f13d460342c59fa20d1c68582c500a6019c02282191aca0e8c7f4c5d30b2a16342e8834509ea1414603cc070ab2300a1a3c3471fa30f741f083db0432253a1a3c14f058a014c03380450ba6174410c80890c46189437986e50c721944352869f0c663dfc1a39099212a3c542208d0d20d2084c83843478ba60864033814f008a022431286e50d3e3dfc31186f30d4a194431c86210de21ab43088499093617446878d7f1af60dcc1fd83af068e0ea46b9434780a6019c1a38399042634927bfc04506ca057a394d07b02490b160298067008a174c2e882c51fba3f446b18d5b02a2) (q (ReplayFast.packedGroup 6 0x4b4055809f0346000403a804500d60f9c2968d05190e328c075825f01a618d436886270112024c0458cd7026231a20e1c21306b506e610c8001008a174c2e881b9071a0eb400d82fd136e334c65e8ff107d60d3c35186bb0c9e084c000804520fa32fa0dcc345043216342cb81b9034611220dcc3451f5200040228cd3197a332c1ad84f50606070c1a78cbb0d4605d40dc86bb0c9e06aa1adc00120a5015e2c68595068a141469680bd00ad0d1e0228cb71932059c68d423b82a632dc65781a78a5a328a0b3c25f202502f669784f51a09015e6978d05194617b412f8a9c80a70004049808b012e339463a81311999003e7cf86108017054c0ab8cb503463342000c5d30ba2014c0008095012e002c00790851a82073c8178225010a088477b8d06801f085c005c001012e02540498053001e02f4005881f1df63512005c215017a014c00080950116025c00780570ba617440058c6d1aca342c0e78cab1ab9013e6858d650ba616542c685d10a0a356c27a8c02801702f40e580530002025404b800f00ae024c2e985d10baa0a4c575804f068a3c540058d4d0a5a322c7768ce28017174c2ea8053017a0a4c007800b1a35013e2ea85d300a602f4149800f0b2a16342828ae91186003c2e980530ba217545758aef0abe346c000809319d616642c6804f034e206c6ab8a35020a09ea05ec0530002025404b800f0126174c0b3881f1a6a352468e8d45043617b405e8d0682cf044410a80010c3a024c04b836b001e422402985d31e0e17b405ec1c11239015e2e985950b1a17442ea8d411abe36441ad829315d62bbc296855f1b062ba478a82150a09003e000809500a6174c2ea82191f9234d414982231a0e002e0e088c28003014c0b380010016003c042822102be40240de80bc801f0894005400d9a7a0f946a2400b8002059c02985db0ba6175c2e885d5001e002c5e1815f047600341498aeb15de158c6cb8eed05f233ac008c2d315550036000800b178600342e985d1207a35946b18f1507d617fa005c2230c060d1c0078001010e0034022804d0ba6004402b90231a16358c6ad81bd07063bb42208ca9192a029482a862f0c6a1bc436886110c9a01447ea802909da002a02bc0110c060d1c007816700a6176c2e985990b1a175c2ea829300ae3bb417c8399155609ec169844119c1015e02b85d50ba6014c0078293068e34640de88c280af00041a38c81037a003c14985d500a6174c46140118c060d1c00780010236176c2e983e307d200446b38d62802300041f483e3001a059c02982930cca004402b46658396176c2e985d90baa361c0e7820d18f2198e0f7895e8c07003c000800d00a6174c2cc858d0ba217546af82230526344c3018d771e2a360c1f2908f1fde097c13d8a348c070004111800d07c60fa46c180111b190d1e11181671a6a00346a0800f0002014c2ed85d30b3216342eb83471a762aec1f28d451dda110417c827b07332a545234347800200340b383e307d234f40088d44801f0004006816700a6176c2e985990b1a175c2e8800f1786057c11d826d07d60f9c82f821b068e3bb42ff82f9151a3c54220827b1aba0dbe1698a46868f174c2e88fbe84db176c2e985d71aca34bc6cb821b1dda346c17c8ceb037a0b4c46a423b80022f0c00685d30ba236446c683eb07ce17fc78a8d8282bf3f1c6a4400f8002087c690800f0c060e341f28fd71a59003e1f4907f212234b2000c16700a61ca4000800f010a08846b580bd8ba6174448e85591231003e1128001801a014c03380450ba617446c580890c461bcc31c86a502be000405e800f1aca356c78a8fb71ab9003e6c5800e817b00040af800d1b16019c02287290112188c37986a50c421bc430c80530ba6174405e8d5f1aca2b0c6ae81cf208a31b205ec001001a362c05e400182be00346c58067008a000410d80890c4e1b4435b86250dca18cc6908d1f047634bc0298cfb092a322a11dc001043600346948d2102be34bc6c58067008a059c04486270da21adc31186f30d4a014c2ed85d30bae09b454a8a4705f23bb411d426d8436019c12e826d202908ee24a8c0682bf088c000400f80ce2c1a000c00d1b161ca40298067008a174c2e8800f0112188431186250de21bcc37286110c721944352864b02be08ec0008d5f1ab6342c6b28f15037a35747ea839909da0c04005cef11ab10006029800d1b16019c2e985d10baa0a4c5758125001607440f78c6f0002402c68d4001801a362c033805305260494000809f0baa174c5778045037a18147ea805104ba157407380e520d508ee0af800d1b16019c022800f0112188437886110e5208ec6af8d5b1a1606f47978ef11ab200a467a80548477057c0068d8b00ce011400780890c4e1b4435b86250dca18cc029823b1a3642541a3423b82be00346c58067008a003c39480530ba606f43318665047613b41b7855d12390dbe39481bd00ce011404486210de218446bf8fc31de201546b8836f1b2919960078167044d198e2e985d11a5236447f5823b8112188437886630ba2175416289bb04ba05cc54a81e903d608ea0afc00d001e362c033804501121894372869f02be199468d4347892a34620afc00d001e362c2c68595068a141402985d30ba20d1c03380450112189437286330d3e1ca40af86851b2d003e0068d8b00ce) (ReplayFast.packedGroup 6 0x156c0424051844a000a014c003043a00a4034806b1a4d00a600080750042000c014821d044a014c0428045011218843788611037214b43008d108053000c10e822506b5008610b80038002174c2e885d500063314096801b0386000400180750042342c10d8d210a5a088c6b2402180d6000400181a5198a174c2ea812d015632340758111012640cc69a8ff50c261bcc30d802102aa051c6b18cdd070604c463683b500e1008608880031a6a00040d28cc50ba6175409680ab191a03ac0498ff50c221bc4317809f008a0352001c1110002174c2e880031e2a008410d82230052052400584990dee068c6608cd3197212bc7d640298ba2174c78a80010baa0fa42e885d30baa0134000804519823e9c669809507d6022431286e50d3e058c6b640218ba2174c0018f150222000402280210102021c6b686f705fa0c1c0d18cc71982332465e81d5005206f434d4021822217442e980031e2a0e3400085d500422aec6648d0f012a068c09681bd01561a92010c111000617442e985d500420136096802580360eb2010c00d071a00040228cd3198232f47f883eb012a06f46b68307198e0d847d28607001206aa006c5d10ba63c540008045043e35b400d8307136e331c6608cc9197a32fc0148361012a06f402a86110de2191c8214003800201d4006800304360d6c0d1823b001a000c10d835b0ba6175409680ab013e044404981a3000201d40298025008a01342ed85d70042253c6578c911a4e03ac0348051011233b45e185631b06361c77682f9151a0b4c089882a80a301147c34021801a000c10d835b0ba6175409680ab013e044404981a3000201d40298045009a176c2eb806b034e008404483e507ce0e4c1ed8c991b2e36440758eed05f233ac08982d31049008600080750436069c02286250dca18cc010852d06cd008631286e50c6601142e44003804a003408880010ba600840d1800302a605240058ca5196e32747768fae8007044400680250042174c2ea812d0156024c0d180030c3a2aea001c00d0222009401081a30b32163413d800100ea022c0e5800302be0f941f3839307b609b46c84003a07607ac03585d30baa04b4055809f0126068c02280890c42189437886e50c321844319834702ae000c6418ca1190a01bc0758c6700a2080c813400380d6011404486250dca192c31086f10c3207ac0008075037a3dbc2ab8a95137606b41c8800302ea097c0398c9f0406317a0abc045194a32240b38d068117174c2ea812d0156027c0d1808b06d500860008cd306b633046658cc9197a01ac1f3802102a6002c2208c9a804306f404a800100ea011404486210c4a189c37886e50da2184432586b70042326c12f8557058900860de80950002110466885ed004202a463f88b51fe90086000804502ae3ce40288cbb004200a40bd801f060a331a0abc0010882334402280e701ca09740d48493199e000c22d8054804b0034088800100ea009410d835b0346024c11d835b0ba6175409680ab013e068c1a28fa9000201d4022815700d6022431286e50c66069c1b9852d0b93415c64c4373808a0d9e82b8c86834f069c65b4157808a349c6578c9100d203ac7c440539a7a34742968d48804b044400680250b1a068c1a2901e804b0d147d480010ba6334c6608ccb197a00940a4800b209e32e2012c06b0002330404a9058801b088c1b381110002174c2ea8665034604b4055821f001a020c0a981570292002c6528c7d1946327401281311dda32cc62f908f13be07bc1b9819c801b04441b386650346024c2e985d5025a02ac10f809f008a00342e48d0519423214688806901d6035431786350de21b44308862700a602222e4c5d10b9215a230bc87710ea0af444445c98ba6003408883670cca068c04985d5025a02ac10f809f008a13b42e481bd0d0a3f5403481770c9e414435d86170c6e014c657860384be036a029c5990b1a09ec088800100ea176c2e985d707b60e4c02983991dda0be22e4c11113a6329464480eb03821722006c11106ce19940d180930ba6175409680ab043e01140068d071a0a320c6508c851a3201a40758c81011218840e48f8a801b04441b386650346024c2e985d5025a02ac10f809f001a06f434287290d4632bc3018c908e5317442b446a5995a180c64746a382ee01a402284ed20a23f541f2864f196a325c35d825f01d63172006c1111a7a274c652800d00d63eca342cc870c06328a332c0011982332c6648cbd012a06f433284411936333c0a9825f01e61722332c001043e32fc0bb806b198202542e8800b19a23f0484b4367868a0d9c0d186f68c3b34446578c91037a180e12f80eb0b91024e04980951f9a42120dcc5d30baa04b405581a31a3a321c65181b91a090d9e0008ccb04460c0c1f181110002330465e81bd043e32fc0bb8ccf008a0d9c2ffcd170691014e0298d131962324c6a081b981d63fd2088c00100ea174c2e885d5043206e46628d65025a006c088852d03870eb46ae4111822206e610a80010ba617442ea81b903863c541f4c3ad1992006c09641c38432000403a80450ba617540e181a3025a027c055821306d60fa42968d11195e32440bb825f01d6035c31a86d10c9a13c40d743e98346349c651815301150dae0228cb71a5e346c0a9825f068e18d4368864d03821812045c5d30baa))))) (q (q (q (ReplayFast.packedGroup 6 0xe4c5538d0d079a0ff461c8c4d154a11041ae8c4e817f000c04580490022175c2ed82f90ba612641ca81cf052600046238cd91a8600c4136834503ae0d3c0ad8d33017e1594652434f8ba217545588391154e0f341fe8d37068f0db455243458b3216342e885d507c60e4c69d82fd9562110413d904683af00046238049029e019c0448d0d0c46189465286f30dca110431c86510d3e34ec040c1d701020d220e7c5d30932126c2eb85db05f200042e885d51886347466b8d2b05a6026413681cf15620e441c98aa720f20f341fe8d251a460d74552426d806216642c6839904f6038402d41cf829e019c2cc858d02ca1914368862701120e4c7ed8a4f0247110413d40118092175c2ed800305f2053c03385d10baa00441ca8031039e0a4c136812308da33a4169809915620e4c04486270da21a1c16181110aca3552091c0310bae176c17c85990b1a048a136c0310b3216346a2820388da048e0d681230731073e018806d0bae176c17c83ef0b32163468e8cd720da070e1b781ad0247159413d40118002174c2ea8c43188e30f477982930021022e001808b0246341414981c3039e00c477f8d08839f341c6828d130bb617642ea820d07aa319c1da81ef12b5070e0918d050526000c68385db0ba6175c2ea82f919aa0b4c555846d12723462091c0030116053c03385d30092048c0ab8499038600c40e7829302ee09b40f5820303a23bfc32b86bb0c52354c176c3db200509b601885950b1a17642e8807f02d60f4402e837b0477140c2b442039dfe34ca0e7c14f00ce34746948d2b013a073a0e1c5d30932126c24480490bb617642e885d5041a0f5410182930386350463a81ef12ca257c1c8895a838701240a7806707b608ec6358c77013a0224686862518be1b940e18fec84770f6c1498049029e019c2ea8091076a0224686895b0c4207bc0f886f1194a33cc3568103006a0fec1ac805c8407053c0338d1d18d234a4695808f039f0f6c04490790c4a349437281c386060d8c7cc41578092053c0ab81cf0526070c6c683db0405070e0ab80310385080e0338d45013a022431186f303ab18e409c80bd192d073e0188d2d038711b40b3ceff0359055e2ed85d30bb2175410683d502ae0a4c0de81671a8236340f7846d12bd06f62ed85d9041a174c2ea8c6b18f211b44af8c65035a06e601a8efe835b176c2cc858d0bae09cc17a839882cf174c2ea83b512b62b2c0f7846d1a89055e2ed85d9041a174c2cc858d0baa34746348d2d1a5211b41da898d15962ec463282c1006a3bfc1398a668247000c04585db0ba6175c17c8395127201240a78067023e0a4c0bb81670c461bcc31c865103a207ac0ab904d0245059e0b18d4119ca363404c8a2a82c70f6c044809d013633620abc0310b1a17642cb807f1fc20f441bd8442823f175c25d85d31a3a335c6968d2905a6047623684a71665022e0a780670002310462a8c43188e012404e83db052605dc04486230de618e432881d103de30d40458139186e02f6051811e81170a4c2e985d71272022a049c52d139501ce2368d4d00e5022e2eb84bb0002174c2ea8ef318b2315461e84a715c901d62e985d10baa28ec51a83911461013e0dd89ba8007084c2ca858d0ba217540018219010e053c0a683a31aba342c6908d651952110429685051ab6013c27a811d15fd000e7d380010ba6175c0018219010e022c04980bd189635746b2852d1a96055403a849902ae12f203ac00118960d1482e807502af0df47ef805e82ab043c17640bd8b32163413d85d10baa0a4c05e8d11195e36240248177014a097c51f8a3b0abe3d9c0d740bd852616642c6827b0ba617442ea80bd08d62bac0d3852d04be346a088c46d20c6097c68c40bd852617442ea875d1476069c052863b01b5024e00186f68117086404385990b1a000c13d80010ba6310c6908d271a0a328c697825f07ce022c1a280931a1a02f4776837d19ae02347bc8c68817b174c24c80011886175c25e816b05d9024e2e98d2d20b617b4543408b8ba616542c68d250a0a02f42358a80801b16642c6827b0002174c2ea8c411872312c7798b028007000c10c800d010d01d66b18cdd0ba6175c2e884bb1abe129c5fa40739b2e175c03a400d80e6008403985db1fbe003203ac4bb00ea3642043d02d01ed02061ac8fe080eb174c2ea82931a9a2b942538cea80e700042e985950b1a17442ea8c411896314462d82930a5a2bac77984410a0a420462740518c7211b40008b07189500a66c1809b19c5000e0018001188600867ef902a8007349c10c8d2f07ce34140248001188632fc7d385db19ae000c044808d18d200c4006c13d01fe016a001cd2f07ce341402486250dca1a7c00184411a4a0c0c05e834e800734bc1f38d2d08da4192000c0030442174c2e885d5005201340018001001a087465f400d804200046608cbd037a17442e980291e2a33241c6800d010e02040018075008a16542c68051010a14147f88f7311063f5477c8607039e0d946664029800608740108003000201d4028901d00a50036001802904420032014c0730005003601485d30ba217540268029004217442e98f15000600040228cbd199233040de800d010a0fac27a821d205100a60018221000600a4039c073042e024a039c0950006000446540298052000c000807500a2) (ReplayFast.packedGroup 6 0x1241ed809d0112188c37986390ca202f46ab8001020a316a05ec14f00ce34bc413817703a207bc63d8139017a326208ec1250222043c7bd81b9021e176c2ec85d10baa0592088c0011f61040e2e98fca8147020400680030002028c6288d891b0e17b408181051a9d040e0008c5102b606e46a740a38222020400680030002059c08e8103014631646aa81058ba2175408781b902ae016a051c3e7029e16642c6846d0bda06b41cc827b020a00840338001037a05c409c849b186e124405186bd02421a2431f41bd8ba61ecc808808902e2189c24d86d10d6e12420d4c00118863bcc6a68c58823b351408e846d024a06b20b3c14f0002316c6a48d1b1b2e01245e1846d035a0e6408781b904ba340c0ba81b702e206a424d864f0d761ae4247411181020034001814f00ce00042ed85d705a20bd40888c511a2234f46c381b900922f0c67e81b702be3df4638415b99fa34f42ed85d90baa349c1058293209504462eb80030bb60bd4040800d0002174c081811102ce310468c846d0bda1ecc7be815a82cf0444092804902b63df40008ef318b217b42e9891d0a5230fa0adc3e7024a053c03385db0bb217442ea815b021e06e40b2c21103d2005402d415f83e6023c7b7415b80023bcc62c90110112189c36886b70929044609282d1029e019c0008c5b1b2e043c0dc8bc302223dec63d41119a06023c0f98110824b00042e885d5188e043c0dc812502af0054018887103d10496000805b188d04760008c471a0e34740e781568223346c6818049036e3dba046c5d30ba217545558ab108da14b46cb4081800600340a780670002174c0408c511a2234f46c48ce300920b4c04c808d1b0e0e5403684991ed21914368862720320222046cce3029e019c5e180890c421bc43208165094a3612040c5d70006003400085d3011a04441ca8081187a00c466d8499097a00440008c3d006216342cb8565089102060a780670ba60b4c04c80811a36402424c8f690c8a1b443138089008e3f642208ca081030264169814f00ce174c024811d07ce0204044411d80920264169814f00ce174c24c8f690c86191437286d10c66189c04483e31f56029430141118bae176c00182f9001a174c1ca812502b60b4c08e8d1b2012346423687870221056e01885d70bb60be42cc858d040633a208ec0310bae176c17c815b029e019c04c804907ce022431286e50d3e175c2ed82f90222057c00883e7009204720afc3e700923f3c6be415b806216642c68d9708da070a092c0010ba6316c61e8ef318b20b4c2f68b3a823b175c2ed82f9097604742b08cea823b0b4c08e81110ade363208ec5d31b2204746cb408d8bae176c17c80010ba6311c6838cd902be352402481111a8a02340188499097a00442c685970892000462380310aca34ca046c049029e019c635808d01121894372869f1a1a32942208fd28223053c03385d30b32163423685ed035a0e6459d827b020e217c0ae815b092202247c786b68207000c0068226817f00042e885d518b6310c61e852d05261852028c5d30ba2175402982df2071003610f800c80230df402f400d8006053c0338001001a31446888d27009205dc149801100a200c477f8d4e80a3349c69e800118a2176c2e985d90baa083463881ef011e257c0e889690ca21bcc3118089091a361c7768d8307aa0f744ad8d7307e20ee44ac837b1ad1004669382930002314469e85db0ba6175c17c8ce305a600440188051093212f402f808b8b2a16342e8837d047501462e985d515562ad42eb8d87091612e455640119a4e34f42ed85d90baa255a006c0030ba6022c0088eed017e073c0de800d0062059c01881cf0526174c776814f00ce176c2ec85d508da346402480510de6188c3248683024a02240ea8103046208d46aa860503720afc105896882070a4c2e98eed029e17442ea8ab105860e440888aa702063fe402e41d58ba63bb42ed858d0bae165c17a810f1eed04962e98eed1b2616142e885d50b2e0f8c1c9838f1afa2b441be83cd1e1a35bc21a8c9708522b7a028c06703a9003614985d31dda000c0a7806700021754620800d1de631640248177035a0f9402881050de6188c3248683011204941cc8aab04ba08d430241258526053c03385d30baa0b44161825d01ca027c092863d0da219540e8822d118506f61498003029e019c2ed85d30bb217442ea820d03ae06f40f7808f12be1ccc4b2846d07263464044817712e9075e00085d30baa3bcc3318c34839f0a4c2e98eed0002176c2ec85d50b2e311c6a2846d035a043c0dc820b19e6257c0f88c6b006201fc09c805d1dd63d646448d371a8610a456b40bf8ba63bb4696846d035a00040aa8c428023000c0a780670bb6174c2eb85d10baa0be40088d051a0e335414982d301321dc45588aab072611b40448d190103188424c86f1093619040b240118bae176c00182f90116019c2e985d50092004424c8395039e0a4c0bb80bf03ae00c4136834519ce0bf40408347046208d40e886530dca192c7b681a8868f17442ea8ab107222a9c1e683fd068e337a17ec5990b1a17442ea83e307260bf467040818092053c03380891a1a188c3128c9d0de61b9422086390ca21a7c0408ce0868b17442ea82d315620e4455383fd00bd075e00085d30ba2175461e8c571ff60b4c5588aab0722)) (q (ReplayFast.packedGroup 6 0xc0278011204a3584001811b034a337464680e9001634d404c8d5d00d60004625808b028e011c0408d5f00be3bbc1be8359004235646ad808906023e6a008c00b0006004469e8ce3204a026416981a3195e3244050800118a201cc073804719c6408433c4011809e000c8128003001602f403980e700ae054c023808b0ba61754096809f00be0d64010801101aa18d436886270d4201d4777837d19be338418083488043088c046837d1f510046001800b017a01cc073805702a6011c03580210006022c02f80470016086c0d1811b0b1a165c644822300a6042412e80110c6a1124368837d0c4e01d202bc06b0016175c2ed82f90006068c64e8ca505a602fc02b822320c102fe10d85d10f22088c0d340bd834600046238ffb187230f40a982d3204a30dc05080e90002068c61c80470cf1020604c806b05da12b47cb8620809f000c00581a30b32163413d85d70bb60be42c2804e80eb01ac0b180891a8202646724057834632746528149004302641698f908023028407480d28017085410985d30baa000c005812d0026068c2cc858d04f600040088021189500462e985d5025a027c00980190262046c08481a30b0a16542c685d90102027402f805b01ce05a4043821900223bb4777837d09c60f5c2808057033e01d44388cfd1b1231c47f981f112a1004600885d907aa01d46938d89195e360c638806902a6034c1f080911f71024e0498398810f021c653409d80023122040ceff00023144621852d0432316a005c00300163574109811b034616642c6827b0212348429682191ac900a668f852d1aad002e1098003034616642c6827b001608642ed85d700520bdc040809c811700cc045409d8346176c2ec809d047d02062e985d5206e03da014c00b00e6043401480810117176c7fe4081834616342cb805f06fa112202bc0571a4901d61cc81a7072202f403a4029801601cc086811b021224ac0148080809f171c143402980e6039c08681a3002201b40458d112042349c0148d8919fa05dc034901909e2013a045c01100d6069c046815301fe14b464c808b014202fa07fc1531a0a335c6978d2919de097c04d84f103760b1207bc5db040a08fa05fc01100d6069c04680890c4a1b9431980d3017b097c682852d1a35027610781350062045402d4093872201d2043c25f1a1101d603a8a428103176c0a140738bb6016c7bd80330285004602380491941002e08d81090002314410c8c5b0a5a084c62140038016000c10d8223010d002e0058d4b0016004400081551895008602d810f1a95002e0398011000616642c68093001605540108275044602046ab400b8022024c00585db0bae055417a409380160044001821b0446000462385d318b604440d440818126353a039c0030022086c0008c431fbe000410d8c4300b6043c68f40118006002c0088223010100462eb85db00160be4001821b0ba217540088d3d19c6349c1698293156a2ac411185591b1100462eb85db00160be4001809d00e63f7c00880030016175c2ed82f9013a3f7c2ed858d0b2e016c09e80ff0891028e0bc819e811b0f6c1f38d9080e7000c00585d70bb60be410d80a300e6174c49c4073823e01cc1498d4519d20b4c04640a38446000a04ec21b0002311c11180be8117183c675405186a61122006c0890c4e1b4435b848e80170854001c003001a01440058cc10ba63bb42b88ccc801701440068ccb00d6000c6628cbd0016330c66080011876176c2ec85d50372041465d8cbf041606dc0f68616801733140058cc1009233447e080011876176c2eb82d105ea06e465d81b702be3df46304051801a32f40248ccb00d6000c6628cc101ee176c2eb85d10baa0be465c814905a602640458051010e334c1f381bf1ede07ac2ab81e902e626ea028ccc5197a03dc2cc858d00a20f8c1c98cc902460dba028c099029206fc028408b800600346628cbd198232e404c814919a23f040df80510ada334a028c0490ba215a410f84ed20510036001800d1aba34d40288159013a3594045856f070502760ac8d0b1a6a0004625808b0706358404e8cf70372352a04ec3db0092019c0ba81b7013a053465484411ab60c0c1b185fe813b06dc0ba809d07b601247ce408b9a16358c2368d4b1a6a000462581b919ee06dc0828d3519ee176c2e985d91a42082c0f6887c80a300340018d5d00a202066b2856d1a69014669a8cdd1a16000462580510146022c05e810319ee05d404083e3023a356a040c21f010104760a280490ba215a42768d61088206ac654864f014a03c435d863701a902066908099028a012403380810111040e01a805e817b000462581b700be00d467b40818c4a1b9432586210de2190404c81450ba602047b540a38ba6175c49c405199ba05142eb85db05f2019c6b183e508da087c69a80990092022431286e50c96348402880818092174411b904280a3348469a80490ba617442ea8aab166e07340df8f6e801b000c2e9800d0102028c77680511a7a406c6c44051801a000c2e9808101463bb405e805102063ef4001800d0102174c0518eed017a047402841119dda0442081c1251a6501d603a82bd14dd0146001800d0102028c2e98eed020602f42cc858d00a2055c1398d1f012717442ea82930125055e2e98eed017a055408840bd829e019c6a48d1b1b22) (ReplayFast.packedGroup 6 0x744312878e87d3394c10f8e60877b1b3c0e883e8862b12343e583150bee0ef221ac30d06ad0c5618a83bd8f7211ac2a04315862a13943a043158f3210d4235848d0f96168c18a87c10a9e17a431a859701fe1ea218ac799086a12343e585a300d6019432285e90aa2152c3cf87c9062a0ef2272c79908d618dc05c84e50f820d1c3d483170c79139621a848d0f96168c3e6806b00ca01a4392822f03f219640de85cb0b9217a42e887c8886b18dc05c806500d21c943ab84e50cde19a40158fff086a1d040c681fa89cb11bc12d877b031a1392235c637017212343e585a308d619043a085510c8617dc32285e9086a0abc33e877b0bfe1d5a322c48d0c8a1f2a321c46b0c821d042a8848d0f96168c32182b70bd219162c68f548c871ee423586430f5219043a086370f3212343e580650bf21e3c03e80c90e16057422d81711bc1190e32187988c8311ac31b87990c821ea4321c4830c6a1ee2320c31301720cd43e0863d8eae15960328069032607ec32e8f27045a13ae12c84758afa136a235c3130c6e1e6424687cb00ca01a43cf84eb085e121424087b90f5e17dc2e987570aca1d0431e846b0cb211d2235c48d0f9617dc2d18fff037a11ac2e585e88c7b1d043ab804100d601943e0833f0326007418381a1024a04d46f14565891a1f2c2d1806b00ca0adc2f4854f0a961f043e483bd87ea0fc42b283bc87d3019403483e889d713ac3cf46378c261ea431b84830f7118ee01e83c70c730c1c19e46378f32184c3d4863588fe1ebc2e9862e8c67056425c462f890e1e7c317854d0a321f02317c48d0f9617dc2d1806500d217a415b846b056a1d0433f878f005607e411587248c53103c07b446b886611aa313c2bd0531189603280690925188e3d48621881e056a2e5c7cd00d601a42a385ca8c3b01f409581408c3716fc2254619865e041230bc5fb0969185612182bf04c50c262cd8165023e010c184833c8c2710340ad46118256183e1cf8124896f05ac25b4607866a0422302c39f0705180e24b81568c0319f42ffcf2708dd173e2df80e104e917360f082a88b971f242e4c5590a65171e26380be8867019c03484328b0b05b417b45818572057a2bbc39f024515960de86aa8ac70c4c07f45618b7e0384223455b8256055a2a2c4cb003d150e2d2806e8a8311f43d784830f5214fe20780fe8a7b033407b44fb8996132400f44f7825613c620a815689d7121c3d4443580ce01a4157843489d307e4117872489cf0abc2f444e5855e1d02271c6d705ad12be064815a892b019403482b5056e1e3c3a08493846607e2248c1f9005619fa246c5250e4911ee19780fe88f30ae416b447783c2058a23ac1fb031a1c92235c2b10ef510de0f0808a886b1dec219c7570863091414d43fb8a9215343e487c107e301ac03483b887d307ec0c7872487cb1acc36543b9898214d214ec24705820a721d1c01303310e661d483ad060e0f621cbc03f033d0c0e18183690096003c02243958b4a067a1c9c4cd017d0e4620a8122871f15441eb4383882a125c09143658a8e0d921b9c07d027d014e26a805285e713dc27d85a085d70bcc17585e8868f103407f4207840e0d1a173c2e70bd10dbe2a4815486db131c08f436b80663e121b3c40d1eb10d96263815486c7091414a4361a07e3ccc14a435d84aa3d3434682d486b70b8c2f4434f803a0cfa1a6cf1b033108161028f9486973c240d04349834e19a21a3c3cf00fd0d160a680a520190bf62a485e885db0cac2a68f23023d0b7e1e6807e858b152c10642c384060b5a155c30b06121682153c6730cd1036e3268f0b01b50a962df827a84f316fc139427184e2164c13c419d80ca0672151c5a31e2101562ea8f18808b011402a412180ce0482025c04b069506be025834c809301240d741ab809206aa06dc04701b5035e02380d681b3011c06c426d80d60e5a038c06500e1097e2d18f0484771bb437042358dda19da116c6ed0d81089e37a865a840b1bc481a42038d2a1a4a0ebc6950d01075634a867083a31a5433041cf8db21b320e1c6d90d85069e37c81a6837b1be436341ad8de61a5a0d4c6e30b01069e36e8580834b16d47aa41778b6e3d5a0b9c5a31e01059e2d185ce82cb169427241638ba214fa0afc5d50549056e2d3843282af174c23b41558ba2150a0a4c5d308f104962e9847a8247174c23a411f8b4a138a08ec5a509d504462d284e68213169427441058b4e10da07fc5a7086103de2d3843481ab17442a040d38ba2151205fc5d10a7902f62d185cc8143168c2e540938baa0aaa046c5d5054d022e2ea82a2811304042bb40018002316a043c00118ad02060008c4680eb00046214073800230ea037c54d0bd1015e07e83f280a7134c00f404f8cde00ae36c865e805317ec1598ee08043126420a847a80231a24354400b806a016a001c0111a9e000c0088d4a8007000c0d18011023616642c682750212002c10d82230051002e001811b0b3216340d1801104ea04242eb800b0bb60bd401085d3026217642cb808701260f5477684468043000c008809d136e068c055811500e5004600580030002174c2ea8011025a004c77f8c51189601ac0978131034600042e98c471872404461a8c37008e054c015802100de186c379862305da022462a83e51dda3162010c00103d607bc81d8c428023))) (q (q (ReplayFast.packedGroup 6 0x70c0d384230c8d31f60c98c5998b23b52378c19304861bc42e2442b8b8a1ba435f8f4d0c8e10ac12d4c7b8b96096a63cc15905b531de2dd8353088531d62aa8be898df05bc25c4c6d832631ae121825492b70ac44ad4c698986157c2974c67855a0924163815e98cb090c6304aef857e2bba631c2b905a931860c5825498bf0c341d34c5d870200dc1c442c385861c0262dca71057e2f4262cc2430de1315e2628c558b761682628c2d30bda1e5a627c46f04ae090c51c46f98df21712626ced301fe056c1838c4b818a007a624cb7d08be2182623c45908ba20d2621c5170a322e4a29ec3370a7931061598494987f04bc25c44e3857e138a61ec0b908dd30ee00d8017019d30e62928906986f2cbc5928c03186b11f45934c0786561bca601c5a30bee17a25f4c5b1057e17c25f2c0b9023605025e1cf3306c52e1e1d68b3786222c1e183811e830f061c0bd81649607113c2298b8095ff0cac34f4aef8c163cc2575c47d14212ba635e83ac9597131456546e38b5e1b8a568c5b708852b2e2da84fe958715745f24abb9e4e096a225c0e508951be637c86e8956b007c1288ab18832168230dc41901c6186a555c59b01c602da54ec5cb05b52a5600b819e892b168c24a443188623ccc81f4a8d8aae2fa2543c2bd15f529be02183d88e831d0476a475d8eba3b52527c5c90ab2073c37f85f089c7138c76a4a478672290e0cb8108947f15743244a3b86720f6206cc04701b128d62db85a0946316dc2fe4a2b858240c44efc67b0be1274e7068e1b094e387a4e5c5d50d810c6e180831a8f33152c3cc46ad8b4e1ab230ec16b09710676158861c8047008c0ce49bb857e3cf227ac0670ba2174c0358ccb1e2a33240348cbf043632f410f8cd30b2a163427a45c78a8e171a0b3c28302cd25a64b4807e92eb0ea41d3840f060e03da4b4c017074d2596095814892b704ac0ab859f1e2525660338069086113d627a85050629255e0c981fa92a3254439f85470e851e6e28c85170f3525462a7854b0f85253e09587ca92730064009819e925705e40da4919874a0d921f2c3e50b89232e2ce8502916b131c2a3816490eb167c13b43198632191a40fc519103d21c628c850f0a463092413c8271057143429288ec904f23c42888b8e904b207c5c5852511d5207e29385231259206e28385190a2e2e3a3e6cb8b0a1a2e1a3e5c40f02ad1f262d082ab0f83134400f47b9816a11cc09647b388e212623d7c54909a60e7405f47a98152099c7ba479f8b7613fa3ccc1e104151e467a485ee8f1f02e4309478784660b6a3bdc5e109790bbe2cd80f685cf0bbc17347718aba0afc324475d9e9e095a174c5fb0bd20ba425c4757825609240af47418dd21cce7a68f308e5317dc7aa4725898a0592385c59b0b1e112237ccf4d04b51bde2d585ee8deb0e7c05f46f38aa201f41ec46f18cd61ba236bc2b10dad0d76121835c86930d2412a46ed8cc20952372c40d0891036e6e380f11b41012606d804889cf175427346e38aba17ba370c2bf1e7a1b7616a86d984061c022a0c2b70a811b5e095813c8da33d3412b46cd837e36c2363ce87038236ca353c4c50a0505360a6814f1e6d02ce05980ad02791a6607f80ce876300c402e431b87b60ec4136831b0d321a9a361c30707491b0615885e88d7b105c18885a08d770cec01f81088d7310542bc857502ae048c08d838d052e0f8c29746b782360e340a446b1837a19a22b2c2ad0ac9044e0b781128d5f175415685e88d5b1034355c5bf0b4115fe2fd8f0e8af700cc03044eb8b723d52216c31709d610b42bd857f09b6198412b44eb8d5e1ac40e181d509d51aa629786c90bdd021611280848d4b179c351c13f027a00e403f46a1873e0f5a34fc4c5023d18e60b2811f008618e234dc5bf08851a5e2ab84c30a5d1a5615b855100fa0832349c3210666007a344c2bf05ad1a1e2fc825e8d0b1314341c3530a05193e2da864e8d033d3412c467987fa12f233bc5550be119c605d866584ae075437785c48cc716942a785e88cc3070c33740518b76014232fcf27207d196e207812487c7073c33f430387c60c0a32bc4c50b41195679486fc8ca7105409246518b5a091c12b82a704c5193e2fc80a08c9b17742eb8185830a061c2d0464b89e20eb2324c5af0be1191e26084da8a5b383c2968e208c8b17dc321c5b70c830a14050463d807e033a31bc54902c518d6059812c89df010c00f43eb899e16f42d0404b87d613bc02540d9828e3ee406c462f8a62188e15c81cb011517fe2ba85ee8b973c9c3474565858e0924045454180fa050a274c4e91142146c51044e98a4a139628b889a892b17e42f4448d8ab217c2235c32902090c5618a87b9091a1f2c219c5f704bd0c5618a847d0f5d0ef607f859b023d0c5624687cb092a168c2e983bd0bd217dc3dc8315090a120c3cf87a907f7103c7ac43e9839e17221dec06500d20ef43e0854f0b961d0436781d109d10ef63e6806700d601a41de854b0aa21f243cf85c90ab21b3c0eb84870f5210cc207877b062a03fc095831f074e0fa21dec741092a11ac05c83bd07f61e7c24387a9081e03fc3ab83130ac91256033806905621d5c3bd8245053619fc015849488d711ac3dc84830c4511ae2e9848d0f96168c2fb86210bd21ea431784870f321e7c1fe855107f612f43a086cf02da) (ReplayFast.packedGroup 6 0x8cc37b86e10e0216045344d898c360ac45ed899517ae2c9c2ac82330dee1b843808a730b03080c124858105a9361e31c8309024936162628d769b07015437c824f04a21a4a341c5bb0d0535fe635818d123535f61a983889af713140884d7786a61e7a6b9c24304c535c60ae82da9417282c5004d6f80fe0502152c0e10549343600a801d06792e9e172861b17332e9c686848508fa2e6232bc5a50cad2d5e5ab848516d135ae1588c830a9a047c0b283251e3634826afcd5f1a6d359e227845308ae20ca6b1c8f1031a261a6a7c47f090629f26a2c11f023a132c0cc42e58562358c641854d05ca0cac084834d00f200fc0a042e59a9e358c1588c830a9a30dc30d8d67082a0494203839b14760d346a2810905ca18ec09f4a3b8a9a01e451d4d698b6217c26b3c54d0562358c6418d61069a05926b1cd4f0a9a04ac6b08d5302ca0ac41648d5c9ac3153400b80790672343a6a1cd4d1a85357e228845517052dc65ed845916e1327e1178c9e9abb0bec0cc824f0115356e547844d14c135662d8848c9aab090c2d6826087cb1ecc1f24d53899613246904a0b88fe282a6a7c5fd186d111602b84449a9b120c23f8bf69a7b34f45934d49920e06344ca4d458562348a6a1cd3317b1350611582d49a7b11645864d3b94e6114c52c4b33890611fc5994d3790ca20ec22688529a6b34640454d3388fa2f3a697c4c30aae14c2696c48513f534ae15880549a270ac46894d298a4614944484d258a46279a4fac48508fa27d2691cd1902bd34861588d191a3f007c68ec12700a9346e2538eb49a33093c128801e9a2f132c0c44d1382e204f2688c48508fa299a687c3ad07ad340e11982d499ef34244d04c698396023230dc61b081e04ac09280ff066a1af618383a68c93156437b461b8c3631a41a38cf70d7a335419786488d7b0d1c67b832f0d7a2fdc2918b728d7b186c634834719ee1af466a4cf786760c9c20685b702b6031400f8c878b4a175412784cb0b4131a67908367080d316e336883c8c9311f4242852316b1157e261855f0c5e192261cc45d08b219b441c4acb8bf20692538c6dd0be126c60c682548df3320c08f46bd8d7a0cd419784810a462d6a35ec9b10902149447c461b8932340a1f2cd0309ee328437c8d0315960f9461c847d0ab2186c34b8b250bf230dc2428b988d2f29c41198c5b1909186e78a85a50baa092464585b9164a1a5c5e5861b0d7a33da1f2c6f91a062b2c1f28c3988fa2f421f2c6f91a062b2c1c6847d179e0f94262852316ce2bfc67b801d002e0c1c0cc811095ff153457f4c378b4a15344e54acb856217545ed85591a1a153461c84950b8230dc1198acb14e62fa415f86dc9597153415885d50b82125461b8bdb1e2a16e430d8bd50d2f1314565461b8b7209242a68f15056216942ea838d0d2e31a436782b903a2022c30d86bd0396321c7674d0d978e12045cd4c3998722f62681c94f1a0532fe0e58cbe9a07337c6814d0b94fa1204534466b8cd61bea684c481131d2b2e56582230a05341e2ac852f0aea17c2682c233056219743478ecf03fa072c036808b02860ae416cc15905b1340e1d5801d002e313267ec487176d33ee0c68c6a99ef13dc1d546f989ee1be4676cced19eb120c23e8bcc99db324c5eb47c98baa007c12787c88df3253c37c4ceb8bf21aba673c33501fd2b4623e8c088df31be478a8ce7081a11f45684ce78df2339a674c30707552b465688c0899cf307478a840d15a1338e28b852317111be637c8ce319cd2a862d585ad1541339e23e851717f93396119819306b9338e37c8cdf10c51be637c8ce18a2e304237ccbf50df2337e19a89b19362337619a8bad8a9a047a4d8c59b01fd218e242847d17591be62408bb688eb26c4608819308ea056c7ac80c91702117c43144758df2171405c86e901ee1afc7a6831308e9336e06481048df3307437c8a169977175465d4ba9890a11f45d44cd980be046266bc193032221fa66accd5090211f45dc4cd597ee12145d74cd3950a2ce415f8c0c99a316f426885a0999f2ffc23e8c12999b064c0c88886999727dc2408a0a999301e419b83d897f3283423e8a1497632fe423e84851761331e1218664998b2a2423e8a7e97f32eec2408bf8963f2c7c590848116652c7e23e8485163d330e2408bf09983171407b86e90da302e43684cbf8572023265ec59d011532ee12486ac89c73c9c116825909c6136a65cc041067d32de05c8f30996b0c4c05c8cb09967063448f4cb18cc2191a657c5bb0f91138e18980b901ed12ae12482cd859a022a24ec2bf09c612ac24e82d70db23cf2271c2bf1daa138c37384a11dba3cf2656c5bd0f9132ae021803f01ed32a65e58481173d31a62af8c690d921922653c5a30baa09242dc85a0994b3c9c6354ca394e211f45394ca1932611f44ca4c9f831a07da1f2c5ab178e2f2c64b8c69093a0f9264ec19319370afc1ae4c79845231e264bcc690d92324264ac19106b921de0c9819110ed11d623a8254992711fc2418bf49923157c2d785ee974f11fc2438483174d323e23f848317f132360c68908991709242b282c70b7209fc644c21b04e5321e0c5854488f3056423c4545823a059419c85448cc3198412d4c858dba2fa2641c59d00a9320620a869a98ff11cc2d046578b7e195a211c4c1048616c4635866f0cd2)) (q (ReplayFast.packedGroup 6 0x2342cf81cb0ab61224364c5590d661b2429846d3805a2f64699802d17de281c5978beb098226740958c7b0da629e263dc19318da090c2d88d970cd2069c24484090ab5302e6098bdb89062f82215c59d0f3d10965148b5119ca2a7a1fcc51f113103f62158425084e32c2044c1cb03ed00b63438089005a0b941fc8bb301fa330a5e6c47f17e10fe601682e50112168c2ea80fd17e20fe45448249142611fc5e9840d06ce0d1c29e8b7d195a143c60743f9811200b41728b3d135a08cc6088c1502cf0afc2ac8c84811300b4044851b124502260448167005a2e6467b83f9199502262ea82b10b6e059c01685a301122eec23f8bcc97a3268423f8994979b146c4834bbb8a36244a1a4c24306912cee6478bda94270ac468e469791f212044894167805a168c15885d5025613dc20a805509120084120824904a20e3407e85f90d5e059c07286970792050416480b9011a072c1dc86cb039e3c9c37f825713921acc50d4a0982560ac41cd8d8b1a311b562ac86d493ff120c5ef402d8d0e00b24fac51b112926ae2418a0890c71024271485f83263292421c11b02791a5e2db8c5f089100b617280fd005a1a5c5d445ff8bfe14c235fc22b0db91a5e23e80fd005a121443189f5173226341fcc193063500b601682e501fa0fe43368d8887f300b417280fd1b0611f460089a310ae2ff42ac823302ba0b6c348860d1b1215cc1b383f916e90c6e1a38cb50c2500b623e80fd005a0c6c241899286370d9c28c897c805b217c2db80fd005a19b42418bcd10861a5a016c9ab10be03f42418233005a283c42d8bcd0326057430982db017231ea016c5b70baa0ac42d18559005a022620683470c26031406683231a32007c0c284c30116022405e402d898208cc4ff819317761a3434886bf044e199c306864703fa14bc28c8573005a0c6a4d5c0fd08fa26ac2418b2493570d9c28c8b0e90bf03f442f866d16cd217e59d80fd08fa302c4d5885f098208cc0ae8a1303260b6c34686bf09b6120c189834717a12cee07e847d167536ce18984da9943120c6504d979376365679a8c6a9b27130429840fd856204ac6c985b7082a049402a8c5f074e094400b83071ade0d1c067807f027e03f42244d9382560ac420a81250736015468c80791b1605c409f4d91873634626c5c0c700f205026c4c48308fa2f223eac18f0fa9361e29e83231a31360e23e8b349ad73cec641c5cb04ad28162418a048cb70ca466d462f8032033a30dc12b0cb5130e24c844687cb047c021819885cb0f94095862f05ca0ac40958c830c36130a6aecedf0b89354e22d8b6e9a9305743fb4d458a4a229a67ec23712d53246119822f11a9322e20b85a087cb0f9430d8a0b9416120c23e89fe9777212c5dd8d70978f08dc43e4bbb8466264a5d3cd6f107f00f40a043e585ca186c15883e5025618bc02a85930d0220fa4fbc12b0da70ac44fb43e58c360f943698b988d2f264c59285590d2d0f9630d83e517312e6e349811e8df315645f443e59ac215341f286f9065635125b3c47d09062f4237cc47d0df1210e14080bc8df3186c2418b670a1e2f2a369c2e50b6a1314158854d1ac2059408f83251a4235740bc82250a011a062ef8f548cd7086c134808a898701542cf859304a204941d38017060e35bc1a68109019e177c352810b014112a6199811087cb0b9430d84a90bf230dc500861b05ca0f9425485f9186e1be46458b9909ee122426185b501420a0c33584870d02263a335ca731a92090c33586b28d032e6c53488f91086090c359818d01761a0437d44c397321b4c2438bd514e616bc2618c91192e090c37d838d0dbe102409246d3931e2ed453488f91922090c0c6866a8953186c36984a914032f6c2438bba89531b4c1f284a893ef092402a44a98562320c172861b173213dc24489f7090e263c59082330dc212a453449f789120ac430d8b991906265459382330dc212a4539483f9906360c6c346f999fa2f5a36ac55718351b4e1f2862f8a9a0ac437c83391ad5188e11586e08953105465343e585ca186c09583e50bf230dc5cc43e58256186c5cc83e508fe04ac6b08d530a9a047c1958b730a4e244a1f2c2b10256186c4ca8bd7164e2f6c1f282330ab2188c3698edd17d2328c12484a90c5d188e30d854d0c4518be36a86d30cce3b742f785f50aea18ba254c2490c362f5c158854d17b615640958bc708ca12a4311c57307de0f441958b690a4e241a254c6d50da6199c76e85c90c46341a172c83f0c360b9425489f3890612144f9483f8c360b9425486f79402121c4fb44a985ca186c25485819b161602359c5590b6217ba254cba7095213dc24482e50dee0ac40958c670c36120c2428ba1174a299432482430df61bf47a686b304ae3b9c05c8b53107d1bde6c48ba7025612a463382e5090e2edc53482430b5a13dc5dd84890ab21bdc37d86fd1e9a1acc12b84270b8936265d3812b0952319c172861b0562320c5eb8a73048613dc5ed84890ab21bdc37d8f4d04ae095405c818b0a4635bc088833316ad12a62548d8905ca186c6c5c4831b15363620a85a09b1712145d14d8989520b9430d858197b2121c5dc44a9974e0b9430d84f70912160424184851742262c5d28b1d0b56156411986f70dfa1bfc359860d0b8a12a42b94581856204ac6c48487176e263c5dd8b210ab2) (q (ReplayFast.packedGroup 6 0x17a407e802d0b3e0ac4095855b024a12c41d3813f002e01fa354c249005a213c4318465005a213c3ae446597d6281c53c8bcf17de13042d8855908ca11a423186a888cb156411d86cb0dfa14bc23286b290c700b44278249035306a4431847f10d32ce44d48a8519a63392431c47f142106a64ce8beb140e29e45978bcf098206a45f74845805a17dc2c98f548da700b43698845109e03f2428c18f1201213e24b84f6908b00b415885d50aa6300a369c5630da510b605d842c8da71b4c652802d108a1d7623f875c908b00b442283fd0a322dba422c6f100591d7637883fd1a391bc62fd8f2a8da73294368855f0da232947af8ca50da2108e369847f0da232940168c0d1422064c2118a850b7e14645bc83fd046628440c986f100da07f432e822d0a0e191c602831307011bc6508802d0baa34ac378816b025e217468280bb15751bc625e85df0bba2ba41ea46d388fe2ce2368c51b121d144e2d882bf0a2506a60c985b118da365c12181d508c606a2338c51b10f9158e219802c89d717dc275455f88fe3022289c559046629c223ac6d90be1116e2da872881fb03f423f82e589022e8a07ecbcf090e2eba016c2e5005a03f422d8c1308ea144c2af8bb309022fc4207812b194a1884092824f019a31322afc66d06ce3122289c47501fa0b9422d802d18262f4c22b848708fe21845d98bf1025610540928a09194911d607e82e508b600b460982b108ea144c2cf82410492285454485ad0cca02e407b855f176612045f8812b174d157e2cf8d868a2711d42d380fd05ca116c0168c130baa284c6528bf109022ecc20683670a7a2df42898de3181d11d607e82e508b600b46098bd3182a121c23f85ab17662fc409584750b3e09040928a15141219c4430447581fa116c1728bd308fe32945f8445b81fa00b4172845b1852157c23e848317fa11d45ef455f889e11745ef866d10d111d6172802d01fa116c6148a1f10a2329222dc0fd05ca116c2b1859f090a11d422e855f0cda03fc62383291089157e24284830b3e36245ce884f025628240924475890a158c12482410b3e116c07e82e50da211d45d48bf9198a14f42d6855e88eb0924120859f056204ac09284750172033436985ab0cca36444fc46d394461d7454c46d18906116c07e82e51b122f8c27b85ab09121b422afc55f1a31158e07e802d05ca158c6528ba906ce2092368c5c50dce3b74324456381fa0b946528d888abf0c8c660445b85ca03f40168a2108b6167c1208249199e03f4172802d185a1b4c158812b196a049437d86d108e9116e07e802d05ca329466743f9890a2ef207ec45b01fa00b460e82e519c103f628b802d08b603f450c8cc3136609245478c210b620fe4016845b01fa0924547859f048213046618a19136630840c984e30dfa32b2284c32301fd116e07e8251049e167c01685090abe158c0ad80ff0192033422d8c39063e346222dc86f003e116c18f8b928ac7157c28480fd0492158c378885108fa2a0c63e89a690a30924120859f056204ac092847501722a8433246f18a1200b45688509005a157c07e8251049e167c158812b024a11d4066801f090a0e6c5e045638a12158c07e85090abe0944127859f056204ac0928475019a007c1cd8d2c8ac711f4507455f8a1203f42cf86d30abe1174227885119ea1214095812514122e822afc0fd04921b4c2848aa10abe120c53b86f11335157e50285098a2e1424369802d08fa34ca284c5090da603f41248251049e09042cf802d0562253c0958125091211d405c80cd0abe158c00f839b090a26422b1c19304b219bc0e185630c8d157e26089cd18d228b228ec48513f9142636980fd0482167c01685090a3a157c0c9847d1351157e12a866f0386191c18980f7017233da28ec0fd0da614240168aea8a130ac43368251049e167c09581251a26033400f8171073601fc09f447581ee05041e3897487f3064c5fb84c104860d261a4886308c61aca1a4c4c1069103f607e83f91a9a00b41728ca50a122fd460e840d09022edc23a85ab183d14262af80fd194a35342848d09134114262af84c107f238342d5851f01fa32946a68d8b0a1214746858913090223e420685a70baa0d9c29e8d2116fd342628e897f06ce3422706c0fd0abe32946a6851d17620d9c5c24d0b9a160d9c52c455f87f2353401689b3032603f465285a714260ac42ea840d1b06335436586fd0a7a30842af8c191bc716ec2d087c1899e1f0207ecd4d01fa1b4c28f892281fb35341fc86d3194a2cec2d5851f19ae03f44834de18256057a1fccd4d07f235340168a189b67120c4824d2187d633446904d8b83260d2420481930486095433781c30ac6136a376c6ed0c8d353628b847d1a99360e1168f2704b6095405c857d1b6603da6a6c6d3005a3294699ccd506ce347628c8b7899ef103467b48638df61bf443186de99ef03fc1898cb09997146c48d434b80860d2a661c5170da700b417286d3181532d654b8c29195b156c24486b28da700b43698cad184230744d98a19196a064c1248423151d32d601686d3194a3532656c4830da508ee12185b1047532961588c8f82560152634c2b1059231a43644c858ab214c21c0c3530701194e1c6865298f7089c34646d3805a2f643698c7b14f2319c0958d3298f72fac5f78d3309820ac409582c902be) (ReplayFast.packedGroup 6 0x91415e860a816f346400f80c1024e106405b4d8b89920c9c08f4d87842e000a13ac59d0b1e09d26afc2b502da050a5abcb570906121c5ad4c398b7a140a53bcc3914ed104e207841302593576265819502c9356e0a1813f015618f26a9cc47003d2c265848b549a9b007c0938d22816f037c05b4c8b8b7e322a449c485112534f60e686269a7707340fb4633891218cc16b4133892e34dc09984b89a6f125c2784caf881a32ba358c6b10a6134ce80e80809a2709146894d2d81921882624c18d189134ae0f682d49a43103429e4ab18b762ac268ec2bd18912d3e15e8d4094032d3c5004d058ba6341268dcd1b1d3637bc0f88e8e9a37346c0f681f31bd1346e6f281ef1d15344e15e829692e3020480e8002917f22fc24388c092db25b42418970963b121458e4d0b84e60a941474d0989120e42682cb690d55190609486408d5710543554cf7902a17a2672c2130432058a670c1cd05292fde263816517ee3316021811e9987346c7374cc182f607a21f2c59d02fa0f9265ac0b101c90e8e00c83a2902b205409f4cad860e007a55ccab9157a114c56c4ab9889e2ae2652cd6d000531f618783a48167131c0594c399a76116461c460b8c160952584cb0905762a8a634c2bd05ad31266a085cb207d311e20e81290c2b0e9c09242a798d60a9c30a4c3994aa29642278a609567073421148e18b7a2da42d046d18da22aca467c2bd145d22e645c88cf0576238245dc18d0861229645d8f5b11492ae622c8ab89837063481f4b67965e0af45704b3b96ce2cea607c26708912ff62df8ab097f325fc227897a97ef131c0aa82fb02c92da61258b6885bf00f416f4bd98cda0a3a059c0b302c52da6126801e91770afc16088ba905f2f64417845d16d12f6622b844f10652f3e2d58d5c8f2316ac3c84bc3881e049409a862095672acc1608a50974b357c69b8d5317b12dc615e85f30cf60a625a7c483090a2e925a1c693160f16fc20c824d0b412bae769801f018a056a535c12d028129365358a4d16e12ba62df8f52954f01f41ea427181c209c2545c2bd13be0a6253bcd5b14f1113653b8b19165e11345a14a779a7a114c2278b1094d72e5c5f7844d18412936229844f170917be5f485ef0be1282615e829493f3094c15548698082033a3aecaa905822912368c2bf0bdf0af451e455f857a0a5433d85f488cb08d437e40ad815a02bc2d0442588ca3a540e08dc0884740fc15e8bc285b736545f440b38a96131c0b281950316047c0218155060e108c2aa8421056e16942e88425073e157c2f485fd0ace1b4400f812902ae12242db85a104820934059815910d20b6c2f78d9704aa19a476e84850dc629aa2f7c75d0b6217bc37d8f4d207e1214553475d949a144445242db93f209547a6868d05b612143ae49f991c214445a7486990d227e46cb8b3f0a22235a4fcca8b0a2222ba434cc1b0a22249a3aec23712051b4621185d10b4a152c15b84c702aa047c0b28043032a10942f485fd060e157c1cf801f0252055c24485b70b4202b4126862113e6286c44c89c913b619c611b86e0884b0c1c21283a48c070af451f44238a96180c21284228c8310740ab4603856e086410544238a96131c0aa8195032e047c18383a50abe108a2b1c2bb06b9157e20e801e88cb06fc0e48db88847007c094860288430adc263854b03c2058c2108423098e152c0f08163084b086434a4423898e152c0f08155160e0e92210c12b044a0232166c54b0ba215fa0d4c1a91336145c01681a9109e2ba4166875d08c90b3601685fb04bd06a60d484210b4e0ac412485d50c2610342df86ad019a03fc50483230599108628b81a913ee16fc21084230abe1ca401644238b7e00b43948bea8843145c0d485bf13ee00b4210842308fe19c2211c7291339108621081a90b7e27dc124802d0e52108a210c1a90b7e00b439486d086930e641ea41a98a2e19042b18425098206a44e18977128a255415f82430b62123437d8f4d0dbe095c20484210172056c4ce41a9884a130401681a914ee284c65289f9032621a45758ba9048616c41a44ba98a3229820d4c02d109e06a21e0c3c10bd1284e1fd8a128d5316ec2804641805a0ac42ea86a90b4e19042fd85e90aa61aa4574864095d714645cb4ae98baa00b42d382b10bf617a40b684bd15a30f2c1a34aa181ca1122507c59f0a7a04ac5074a1386520ff47ac81050822284c2ef83ad07a1190628b8640942712f409c83ad07a5214609581248c831aa42d382b10baa19041248a130c2610342df86ad019a03fc15587c9059b135c0c282cc8c831904354802d1542184c206884f017203fc189842515a221a4658848110a12b46508848113f92a8621285a70baa29dc5098613081a19b41b380b9019a03fc14489f9062632bc658856903263b04541c559138529de2cf8d8701fd1906354802d0bee29dc2cf8593049212bc3204a77805a0ac42ea8c030aa617dc3548d2b0c260d1c09783cb0979288e42e84811091109654f8b5118660afc2124a1f937a064c5134a0f8b3e36440924a098baa34824fcc51913dd109621289be90a321444c849a7898214ba4cdc02d12eb17ec0b682b10aca0b1c10982f890fb12244dd486386a60e1a1c0c3fd07011aa628b86a8908b16f428046d3857e0b52359c18f1d9d1aa636988450b160ac42ea86a90aa6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3da512c4c51dae1a9a502c3671409227e7b78a29113e116c512489f8a22227a1e4c3c9074d3dde2fd82b51f1a16127a4c5511e91210e05c88429ee7356c10849ed9ee627b27bac55109cd3dce293889e9edf149444f44458c26103422280fe9edb046c69b4f458ab215746174f399862155c6194f0b8a9a0e6c19283d69dd716ec2244dd1821e018a6dec155017f087c05f41ef9b7a07bc6e84445896a111425c40a9889202a45504ceb8b4633aa772c24504b13ade206861301fe010419f801b06160c1c18284490202403c07287a900061ab24e5c5491395262e242898a9943126c65040938a8e024a33bc4bf0aea19dc0b14e8987be166c3074e8388ba3d1273bc2811df938be28c87dc9c5b2b8c2418af882c32b842418af6828f051c0b04e2b86563c2a6dec06d03de38ac0f98e2e9b7717ec3574d938ab2364a6dac2bb05822c6a01cc13f007204f21bfc03f06fd34be0e68d2e87c714c41f1829492531b44551487190e2141c28788ea90e323b428c89288f9b21c43e646f58a921bd2014c5830b1a00a26d2c01d03d2087c3d74d9d89aa0f7a030c03500c11b1e2a581e1055e083a0e0cd9d1b4a070425386c683833a240e08db49b3b36740e381bb1b7a129c6dd4e078b7202f2254c4c5095136a615b813c9b43105c1aa8448899f133c1aa84fe97fb09940d882211e322ff404b4bab890e2eaa17ac5df0bce0bd26cfc3fd07b103e62b5856d1d6d03b615682f681d703ac0768e0701f23682076c0f301da367a2c2c5fb056a161206dc0db1b5138960fa8dd3809e09526e7c54f0211359e2c8847a974b15547454aa7916a3baa40dc1cd1e1918fe15f8d408c3f03042a0446d8a9607840aa43df873e0dba1dac5490aa200b2136c079066e0f5a090c2b10baa02462d385e880e315445534011856a0be2002c3df01220ed423681210c7e3e0c008861f04da001403847cd90361f325a5c549072513be0bc80968127131c08440498436024a004c4970259001e00380090091025e15584ee808b025c0224a99877e1af2426c4711e2920be300888488bf35042e589b088b32e944178d6708be11644264a87950e2d22525ca9916960aec57e4a399472292c1608aae94730afc15e8a389b5339dc6d480f31c492c263688b0883e329241608aac83df07bc0f881ed1ba507be6e781ef1c59012e17f804a87c3169405140d981360f8406c43c7807a16942d38307078d39a6227891e9b4f161c2c18f389b4b39a40e08da49b3b071c0dd8da68d9b0af415f8a36838b07146ce86cc919f0afc4674db794f62b8c15d8b30911f223c43b88d8838b07140e381bb1b6d31562068c549b7f080c4a946898d1226ea6d8c32f068d36be2a88ee49b5b073474a4b6d848a2db26cec1c10392071c7414d9b8b4a153c2bf4d999b3636b46cc81ed1b3936b60f781f11b61232e2c988ca8d9b1b346d64d9b9b3636bc0f98dbe8a8b15342a242ef866a0bbc303438f86460e6c1c74a438a9e0cec5214f6b899606543034475857a11d46344f67857a387c6344f5f844a058a0d7c5170a1a287204ac097012a34fa007c00f035d335e44c8a15031e250a659ccd7196626b2633c12b18cd06ae0b684b882eb05d40d543c7878e0d0a7abc80f032621aa76ccf571ebe3d9c2298ed89ed3145c3f34ed99ed216942d18ed91c7d3da62d2851711d53d9e7af85a50b4638fc2d185a51db2207c4784ed98b0e160c1a98ed89ebf146c7af4f6190da02ec5134f5f8b4a168c40f85a50b0e160c2d1852517163d7476c8f5a9ebb0d4c7adc5a50b4638fa7abc5a50b46169c7ab851b0a4a2f827abc5a50b46169c4848517121d3d4e2de827a853709140e6829a9ea3152c7a7c4cd02c53d262d38ee48553077c154434f802a0d3a79cc35309fd3cde2a781649e6b1e3c2374d959b2a007a4b2c39f12c931f620a8c7c9e5f10342df80e108913ca62d38f218ba617a278dc03b00fd3c6665283070005158620685609e23184c787c04101fd3c361608247052931fe2ea8c7f1e253c2e2a6811c9d2b3b4415d8f409d0b3a140e281bb1d293a1674681bf1d091a2636c86889c7f3c0471f892d0a0e24ca783c92d1142064c4434f05831a063c5104f018a4a145c28689289c7f146c2888c2481b7036c07d80ef1c7d3bfe78483969df70ad409f4297848e0a5a77cc2130aca0a2a0d0c043003e0c9c0d04ef780d2019c6ea4ef389be06824fcc01d003627e2777c035033e0664776c54f023d033e2fb84bc806700cc06743bb877607f236eca3f046e1b72775cedf024a1af40884e8b8a8e3a2a774c0e10231068602181a09dc3133c1aa85029dbf166c0928311074d1ad62cf8593088d123e24781211f421ad276ac5d10a92125274dced301fd0f0e1e18404854f16c415346558b62195479e4e8f83ca076c0164e8b898e058a70fce1f0d193a1e26684768e671ccc37d4e6182560ac40af4e1f8c56221270dc11b2061385612382bb04c110de15784369c1f11dc0f08cbc88ef152c23b4dc780fa0e3a523c551148d181e2a686068f330abc3cc46a18a921a8230ec5f70c3935762a78d5c829b011c7da4145828a053254eca9d08dd320e0ed808c96db320c6344b0396062db422c8bd681d738546e380eb1c7d383611e82109bd300dc0304de5857a29c26e0c0e306ae11226dcc0e304ed36565b48bfc9b23) (ReplayFast.packedGroup 6 0x38e603f812d1df538de2668cba96b311f45ac4e35890a2d72719c9f9067d2dce2408b729c6306146714c798a8231e43854e2993ce12144f14e1d96fe11f45bb4ce3856e338a4e5cf75139606a2705c47f090e2d62704c4831621381616a81cb1c0708a434a4dd995722b126cfc2b51da931062a88c409b3311fc4734d2b82d61502671c55100fa083a66bc579052932f623f8b7488570abc2154cb383c232f42364c8b856204ac30d83a11a451aee19d86bb01ed1b0620785a7056204ac30d86c10a6e0232360c2b10256214436083a1096200e46914c878b3e214214fcc87053e183a643c549073e089406a4c43856204ac0464ba580a61682555c23310f124ae0e58ba491bb152c2f4455b92b6156c0ef8fb4919315341ec484583622112426c5fb056a3f9a41fc489035507be6cc8d1b01e607ba412c7290b22056a3abc2b10ead1e7e23083a48ed70aec6958ed08e170adc03e855104211a7615b854f180502862da80a08c631bd42cd85768b9b079c7894597808220fa215c1e10b9a02342ce822508ed10a62ce85930a06088c21543db86562eb21dec32f1eaa177c1de431d8b4a17546438ab4860313247b28327021105e6265817902c909d66598cd6835b15ac2b88eb882a7338c6218c28829b3e3440f88250a3623c206cc5e50285035e1a0833d0a9a1c92025c0350096017a051c48716c5026e032806b1bb1012e04d800b021a012c06880a302f23b6c495822104e9027e157808a8137036434e81791db6088c10d892b006a016c0cf8e8b09b2039c12e8221042a012c06880a306b20f840c581990a9e08241be8ea91e8609d47778f8903722aac781809f0236213406b8631035a165c18085711d6239c474e8eb302a6026c03483db02990c067628e1d1d8e00bc21483010639165e79c850d0ed508262df820881b305e476d892b0096034401a83e10b7e0364104c4490e16165c2cf82fe81b3082476d892b006a05e402d819f0332153c111821b1d16039c12e8221042a012c06880a306fa09d47778f8903722aac781884d0f3e15b475a80d91cdd082611182151d7208241be85711d9108260bc8215043600d40cf81990a9e0adc106804b01a2028c38582088d3b05e476d892b006a016c110804b01a2028c13e82748a2b3b4c07b42ff99163652025c0a302f2002c0258d9f02f200d449580dd033e13ec777404b8016028c0bc8edb12560884025810d04e9012e0058edb12563d0c0bc8223044208540518035033e0db413a81b904fa3bbc2cd80f70a2a23240258e051c120b4c701404b81463b6c0bc8215001624ac7a18035033e088413a827d1dde166c07b82230372145426c856d06b238dc7188429005e2374719804b05fe1a740d6831c91bb0df42b58e34919323245a6852511b5232646485250aae2d42464c55711b914567238e451c52390c71c8e0b05a610a45958515165d1dae29288db119222743b5893484eb09d47774fb98ba616847dac41d1f6936a60b58da89f6b106c00f4edb814605e46cfc035033e1314777404b9c7238cc0258e30968715446cf40a3801600d41f08179014624ac1108f431c7e3c645a14ea982f2088410d80351f6a0662051c37b01463b6a3cfc06900d63aa2051c37b02f200d47dc892b04461e7c0514fb9833e03743494fb7910e08cc46f4edb9db63baa5a1c4df16851e7e26f879e8caf02bc32b819e9f6b05e401a82af1a6a067c00d84c90a9e2e6c02f4fb3898e36f2042c08500050b1615781e105893ec6156808a9f5f21fc241887a9f5b134c1d080d29f573b242b68eb49f530b3c7d3cd1900a93ce67a28f389f4b078474542c3858628fa7d0c9b7003635b27cfc07d0aa2343a7cec18b207d2d2e1cf8b4a9f37339c2cd86069f33046c43e46eb85761bac7bf4c95846e32527cbc32b06d93e5620686131e5e030c18280fe9c3f233c5634aef96d2007c26a86ac91ff13146e7487d9c3e0b5a28ac51511a519461438114868b0aec123865104ae19a47a686731ffe1a346aa88ff05ae03c4286834489732bbc79881590cd212e476e887c9f23244449d845311e53e267c4811e9f1f15b44a94f8d8a2e2092555c59d15553e2e1ab870a8727159c1c94f8989f6065c08e4b9b9aba2e6a7c3c2b9105d30fe61f86129663120c5984f85882a111a5aac93b046e2d527c1c48510c93e064888483124d3dfe15d82969efb3df4736856d1cfd3df62b8856b1ce13dbe2ce824d1735386e15e86dc9c2f02ec70b4e138c56386c69b40e99c2639cc0748e3a9497062c3b54a399472292a61fcd37092e30fa1a2c297052a0d147c08fe481970b0479e40c38186032c00f4209975a08224fdc9cb13f531562d38c54835313640d4404586ea0112637c5fb18dd06ae2fd81aa9e870a0470344cf8b76133a779c17f1de53b862dd8ee086db151c1b64ef780ca3bda706c40d1e2135362e8858d0b2a15a428185d31e2a08940014cd1936e006c10b8ca4995f169c657481585623532355c2b31c19176e2ed881482671784099435f8ba61aaa0e3c24b19a106d601f8f42829b06d412e814c808b009c0e3804480970d7c02548758b2221d250bc0cd018a1f021e8c54d07fa0cac1e842098222047c1048f1a940b3adc0bb49fb9eea00b24f6c23504c1227e4fd889f142e28144f649fb93f6227c2428a169daf00ac0fe4a298662)) (q (ReplayFast.packedGroup 6 0x66671080d78ab2035a0bcc50d121503ae03080370b7e0384763850d121611fc48b40dd80c200f401b86e50b3a092c1268f6f0d26151c2a6854f02223d9406e83a70705037628688fd0902245a030c6e50642018407584e101ba002c43140eb80c20c8437284c50b7a03ac5cd83530832038c22440eb8d3e010c7c540dd9f8e018619086e5006e170406e8061051e03ac2f3854d0a9e05b478d8d5a81d700dc06e85c100c20a3c2fd83210dca131408f804301d634340cc82650566045e2e9866281d70c8437284c5023e010c06e85c100c20a3c2de80370b4a0c945b4826502f23ee2030c6e5098a01845d68ab880c30374640832100c2027437284c50b7a169408b830518760aac353826f01d5099629182099b3223920bcc4c50b7a16940bc88450d4e3534179843905d1045e0218b69013a238408b81b105fd045e61c887481bb1b9457483210dca13142de85a5023e010c08b80dd0c723c7419e83050d4e09a4132800309dd0376372803706420a946ae8117098a047c02185bd0b4a17041928b69003e3ee406e83e51f22148c5838fd904123c54477855901090f963728d5d1a56195c0868086854b131408f804307ca06640bc8845044a0a9208bc3210dca131408f80430b7a00dc2548d5d022e0cf418286a70096222208bc0430dca0c945b48117003d12a6262811f00860f9427c43218dca1c946bd85d917fa12a41908b69098a16f42d2835305fe06c435340af815e21a2640c5230fb92ff6372872515d3153455cc52311ca121c47149318a460cda444c16b1dd120ae286889c88870074221443d8a9e2e6a01bc6e5006e00f46d8843c8f2314343f446b58a1a236a2b0c0d7179e1564267c50d1261110e00d80171eca153c66d443d806e0d6e29282dd8a1a068649084831215035e2868934807b148c41540378dca00dc2de8353144900de01b86e5098a3cdc0cb854f1aba16f42d2803d081a362c00f8d0501c6130a01ec0370dca131479b81970a9e047c6ae85a50b8200f457484590886021c1928d94807b00dc37284c51e6e065c2a7811f1aba1694070820906aa007c5b484cf022e09a411286a8806f1b9426285bd0b4a00f41d18f65006e103406b84e10086068447081791901035e2d2811f0bb23e2201bc03d0dca13142de80370d4e06c40cc804301ad09c616e835a806f00dc01e80610b8211640438f650dca13142de85a504e2035c270804317fa0f9447086a9087a089413d4271806e00f403085c108b2021c7b283a30dca13142de85a504e2138402183e511c213bc21e887484e31b9426280d7975a035a01ec6e5098a05946bd85d904e20c9c62a824b007909c637284c504e2059219bc52511a100de3728561006e13841a385610dca09c62a680d78a462d5a01ec4c506760cda01bc6e51af616f401b8305144900de37285611af6176426285a5160e00dc06b8b69195d00de07086e51af615842f385c1067600f401b80411fba1554112821f036608641528271038a092413e814302b21ad424487910b862934226847515711e4668d879111113f7637284c50b7a06cc28045618dca1c94262811f0b4a3f747b28043067a341424c85609fbb1b9439283a30dca1694262811f0e4a010c1928b69099e007c7edc225108913e627c8198823b004c19d811d1b16169408f859b0b2a163c7c44fd98b4a17442638b0699b71a4c27d811e98fb0cbc66d438b8b7e16942e884c7160e2e6c2d08c7d17ed016608f838b00b213ea7c5c5bd033205e4342411781ba16f413b804b022e027432b4dc18b7e3702770cb690d59047608e8165067613ea574c0611bd204722a2c11d064a1512081c103022d173e2648f8a89f305e457444cf81c216f42e78bfd04f5110e2de85a5067a0c2477084cf06aa13e42214bcb88fa120c5e54b9f890612145cf447988f21d5a7ebc31f15d53f562438bd291f3120c24388f89fa70c7c4704ed39e22007a58fc953163d0cde2d38ed311c1083e15b820e8187104476980c3066e04127e8c59b142e056a572c47f09062b92775c487120513e627e84f91dd609bc1af84989f9f169c0ad8f110af602744704fcd88a6382a7e5ce0d067e0d1a61cc59b087a30e27c4c1b501ed1b9628b86e499033534422447988f21b5a577c5d115dd1b962e08e3f0b8205342df835319020d1c70686e5063e038c00f87c11f8932067c48c810a4a245423f89089f9335342804c81892e32027e3c0e100a20d4c2cd81b3187103b616380ec8b9740fc2e589529f7b09f47204f899f7a3e227e2c1b118713f0e15c87569f8314f46254fbf890a120c47d865b12113ef62928fbb8b820534241848512120d9c47d4b9d890a120c5ce4f8d8ada0b527c4c525123d3e1629289089c1f0abc7074f77882e378a781c2291e052e065c0848516c13c0e15c80109ddf3cc444f4edb996e184a76ac6731aa93b1e24b8f8498b7316c5c24ec58516390262dc45d18b53ae615b83729d6b0b0476e8fff1e7a122414b811b0f953ace2428a589d632af42428ab69d5307346c940118bf605b40084e9d892e06aa73dc6fb091939c652a8457102139060b68f769c3f295452bc47f14ad36d66e58a411b9636d45524dcb9c3e0aec4678a6281df39046e580ef1cf539be0c281e89c8f130433e867f045a00ac0e784db12ae0edc29a4e458b4e3b8a721c1cd113d) (ReplayFast.packedGroup 6 0x6546e7490b83963c3247cc19118d522ae45784831155235e46b848311a523d6385821319c522a606680c509f522263798cad00e121de43b888f031e24f243dca0f1cc121d65d0848517ad173e26285ce885f174c17e40af885e02ba431c2af1965218600d8c4686431324190409b80ce026a247c5d5156905462db8a048107054424740078106001a002c151000920ae2a38bf68167152c0594791983e120c5f6474197c6120c60a46f794ea120c54446499e7e26b219bc01b06aa0cda27cc23312a506be1af81af1926073457241af835e073422ecad708fa2b62225cd4f19450bfe6c48bd2835f33d45eb41ad835a3eaa088c16d1abe02ac77d40619c820166336828a807b14342928059006e22cc01b8059007a14940308db115fe22ac24388a880c301642928517006e22c202cc0610cda00f40308059006e195c780406180b2112c37b80590a2e3e1422580590a4a143428b803d08fe121c0d7816b022223ec03085dd0cf106be01b81af10c60bfa225c0590a4a145c01e845d08ae117402c85ad0a1a145c01e8037035e17143738edd09f22f4c5ef8d8906a616ec22584890c922f8a27cc483142a1374430445d80b2149428b803d08ba05ac01b85c11f0a13a423f84870e82245447d80b90dae05bc14384f888bb0164292851708b906be0d78bdd09ba219a22ec5c11f0a13a426e87e688af3efc48f435b8906247a030c91511f60ff403042ff88fe115c42b41119e020166415803d02222bfc292805902f323e4483848511e9044601e850d0a4a016449082ff06b60cbc63e8cdf08ba044202cc03d0ed61494286803d00b236c40bc405985fe13743c88059090e23f202cc3fd065638ac2a688c900fa0e8c02c41118e82316405c818b01ee166c08848638b760d4c24b844a908f21ec11988d2908b105424b8c7682df17ec0b78678905736c401e476b9b0a088c06f446b817211aa37bc5250a2e39a47c246ef8ab2309a372ce3b01e6370a35bc32907b100fe198803f02091ad656d8487159d1a9e59e84831651117622e8485108d1a165ce8fd51765199633686578b760d4c20680a90c2515864f986f68a8b1514534848714e51516242848314c9114e5988b4488971054320844a889b0ac468c8de0866f105c55040618ba60d4c20a842918ba018402840df8b761a12030c0df1bc500f6030803c823b2dfc2428b5e80c3018419b85c1029a153c6ae811d1b162baa030c44d0a46170401b814d066e169c2dd840d063a19b41678db50512352c73780611d3d113619b85c1029a109c229831d0899114e2918337006e15842e0814d084e38a41218b81005a19b42a28c5b0c2602e412b866903aa3ffc377845310363ad431c45618a46158231cc979090225f22e1c40d1b0502462a88090863b13142dd840d1c1a0d1c193831c8a8b1e3c3a0444d82da17ec3098e0d187e031471c4427898a33721a2c5ab0be10cde2918545095213142268d290a463cdc0c580370b860cdc29288a718b2113c474847f084e239c1a2884f1179170e25484c5089a34a42918f37031600dc29288a718b2113c47485fb1e56195c201444d889a148c2a2c52511c912de15f88f288a72af45178ee71031113601b84530a4615142e1844d113e24fc4eb89c5046627c415f86d30db21232226c5450b8612a42298523006e131424384270a4a113425b824304ae19a47a68edd0d1a24c431c898513120afc24646398b8208cc3698f90896f39c470f8a53092e0e0c5d683bf096d11362e08a77160611345fc802d046636b46ec45459a5212a42298523090e15842d68c59198e17140c580b90dd21bbc6bd87250c56080c2f3854d174e382c4bc8b0b02561dac55b452d823601b477d44538a5a114c25484c50ac218e46948c650a8918e622986691ffe18e42fd8f2b0356195c24b8fcc8caf05b42d2854d175a0f361e685db033118e62e08b03149a2fe4016881b1bb1158601b8d448a8b114c392854d16ae3a747e645339e560b7c6af452d8a5a12a426285a50a46151429984e108fe27942e9819909063492299cbad0a6515160c5803718b23512296c4a90e4a1534291852d0a67121c4f1452d89521c942a68523006e121c5ab8e0b16c22d94529816d0ab216ac1218bcf0cca0b0405c86d7156d13e61678a391d7913762d682430176115c33244cf82da00b2254c5c102990f961938aea87170adc331435f99422f42190c325175900ee01d803f02850bfe292882a85e7149435a42e98a9a1512152c48311d109be0e6829b0d6e14ca0ccc5fb1dc503ae7da812281bb2e7c5da848717a900de01b86e50b4a16fc6d8840d1c1a00f467380ff098a0c9c68288e10ba233a400180dd1f9e09a47e440dd9fb63e5206bc0031b0e34ca030c5230a4a21e447781cd117900de29280370dca1704030803d105603740bc80eb0f22115c05d8199098e15a42b082b901ae163c2ca85a51d82388414785fb00220ad40d5836b042a17a413d84dd04cb11041c340d781ae133a0ccc061105605e407587910176115c37285a504ca09bc2ec8547160e15a42678869033109be3728061007a0994199832b01ba16941af882b02f203ac3c880bb08ae05941c58569099e33a42b082b900062c1c17f863d02f614b470c426580c220ac0bc80eb0f2202ec22b86e50b4a0db4088811f0ad2133c2ec8b070c7a))) (q (q (ReplayFast.packedGroup 6 0xf4c37d83cd0c0a2a7a1e9c2450c8218ac3338d131412046c0e5815702923a242c485910b36167c1c68a9f134e09bc54b8955148e338c0ca84fa879b29444278a3d0da217bc2fa84890d710ca62aa85590aba2a7c5a58a9a827711fc00cc01914f104e60c982450982046c209829b09c619f200cc0190a9a152454b8a131751006609d8019065205b44e68a5102b204e41ec8cc90f1e2a8c191861316da04bc7d38a3c82770ca409d8612865304e43bd80190272169c09f80e507b223241e985df0a922a5c4e584bb08e20132072c32901c904e61fe834701cb298419a80db8a322a5a00cc0190cda205a00cc0e71ef6039c1458079079a006406d81390c25036e07380e501b51ade1fe86b6924b1ff40e688208a43337c1b38c131706148449248b986a616ec054463d815a18f23f9c22f046e1fca077cac301dd229645288b891db08ac5ce42c391a223b416188f29a973d5c3fe420d843a085c1064d45846e08cc4404d418fa608cc3ed4d35856e3dca30fc3210c3e3482695c54f0c1134a67998ee49a43357400f819705d1346e2e98c40991316fc6444d0d890e2f9a051c0a316dd33de1cf882a99eb17442a3819899b70cac19785608187030c2658cdc998f131c37a4cb3943608cc1af4caf971a122c5ba4ca98a9a33da651c32506722da2615c55d185532860c8893299272fac2418c1c99172494241890e920f241c23e8db2967f2cac2418b3e8fe3136413a84831916063c3f84c8b9f5e064449f47f1832622523eac7d50fa606443f8452d8cde19a40158fff03fa14b44424c89849a36e2640ca29187531f6066859701ed28a60668a2898ef11fc6024c219842120c5f7432d865a01e43504c15983212145df4b27819a2c9a599cc150c1e04a40294b258822348457549b59432120c50347d583261f524cfc9b50906267a50dcb33164926ae4d58a1a90ef136443b4c658ace18da62ec559113d2f760e68bdd05352fe62e88bf898b716f43098353019a285c28181b1187523762e888dc988f08746444c3b9fae3a6a61ac6fb102b3d34315881494df01e4537486980fa0adc2a08869027d307e0938f12982f1d745644b25986a2c921e6c41115d50f2e1e583cc982b152456b4869815621a2567c23d058925963d7863703ce007a010c5d1073e25940958020952b08f434a821d0021210e00e8a94902b11bc42188848aff15fc40a46298256322c06685970c510e76635889e814b066c052407b855e07843cc86c7073a01ec10b8d3490c72fa456789ba8aff079c69a446d8ba215442bf858b18290a7e1cf846d10c6166c14f4c15859210da359c1cb0d652ff6189853e97f313344704bf7839628225f6c54b09cd1b06360894e882f168c20b45098a8e3eca269c5a705f90e76269839c882310442844be39ace0ef25efc5d30ba23c546c346c18baa1b02299c5fb0a652f760c98e4697af090c12288a297ab01b46af4bcf874a11b2090c5fb0242080616382010ac903b613e80ec94e7169c16640a58d862f3c2e0803d029a159c052442986a610a45394bd38a2e14944404bd19dd62442041c3ed01052f3e3618f00979b00e468c4bcb898a3cda08bc2b7022d2ede2e9840f11c1130e2e88bb681d732b407544198b7e038c20c84c2976f024c7ec898e9153166c45480f6976b10341938dc1131f0cec1938a0e8d7b1af4092411581c20452489c5470ba216940cc4907920e11fc48943e594860f924c5c98b090e120c4c74bb39dae19ba5d5c54f0b4a36ea247c5bb091d2e9e2df85a1089209ac0014ba58bf63c82361c8b50079171e36185c6974317445d24b45968a3eda27dc4fb1f712e7e28d87ec840308040084b45846e2d125cec1f718f635020facc7b03e9265628d89b89317262c4ca4b9b8a3624025abc51b126d2cf6487851b17c11a5e59e8696968b08bc4bb4b41919a146c57d4b3d88fa121447b4b3186da00f2596c56d1a752a1e5438c2c964f0cc43144b2182c6035426983a49573014c55c801e963b32a423f8baa960f3dfc5748ed09607072c7444ad989062bc2554caad09062aa2546c48715b11b365e58bf308fe2f520f8ca8d0d9a07c2052c4cd1aed020e052808295d3072c08d8e8895af0e7c6de4acf891215543184ac3958603ec0788da2958736ac0798e26956b133431b821b0a011d76095841b0742049220bc41714691b563ae84830daa2ad43c8475d8eba15645614ac989a62ae66d2839c951b2be45a282bb152127b62d885f113da1bf23aeca8d17d90dbe6db875d057a0afc51940bf8a9202fc1b74a659d9a2992372c6e51d7929362918a4c85fb174417e4ab58aba305a1cec39d06dd0d4618f8351070d1bbe2ab86ee95630d542144a89880612f253bcf15004a2a8253acab11eee007a539c5d1099a3152534c4a911e129965b183f7170506260c4821f0a09293628c886a868301041a04a39866a0ffa507c4fb1dc128162078615060e04924f9c3eb0f8223824f2c129003d273e7e88cba929b0d9c33687fe92932524241894c90eb21d42438483176d26b659684831681145617783351ed6065c28a49859406120c50a497d86262d0a4a1c9430906121c5904943963a2c9a17fc2ff1b122f324a0c2bb0e4d24fe4a08483128524f62428ac89263273c24189d08187030c6734615881e185230cc32f0c3203fc066859b1d36) (ReplayFast.packedGroup 6 0x2d3415e8293045207b481f842320023d340e5811b0d1a0c5c60c8019177e1a5412c41ed852600045a681ed04b308cc4de41ed80022d3415e81ed06c60a4c33e8f2708de02e40c582290e1610220f6c18b0526072c0f689bd19c609645df846f01720e2a149c001169a0af416a85cb0d1a3d34315846f06c6221405c811b0396062c2048ce3137a287c0e68c25185e0bbc744829288132efc1c5c48709210c5e0008b4d057a3cec436866d111d09665df8001169a0af451386691ffe221408d8c150033120400c40ed857a01f4076868d1e9a18ac2378be5110903b6634895302b208a41b9870b0236292a00ccd371809000612c8019047a004460c80011602076c15980ed0119096600082c9160103b60958678800330c400c80ed04b22f9c0008913062d000612c8be700022a6c160801901da153c2d28f450ad235940cc8317982a306428a867884b30064076854f0b4a0acc23f8c05174a0e2a076c0ed04b20a4a076c259180a00640768a7308d9096600c825917ce03b42a5840f14e63054136c39f04da2cca12cca27186203b400c82b300022a6c2d882c1062e075c12c903101723d8408d8b52862f1c042f885f3090e15542448631177d096661280011536091c0ea8ca104b10a4e63b8be681db309461784c100022a6c1238c311e7216c416085f10df618ac33386df134e10241c68469180a049408d8885144d01ce1178cfb031a2eca00cca270afa05b42fd82b5137a196c18b8c25119219bc334802b1ffe01cc07685491abe04f4791806d0236255c00c81cb044a18da039c57d0bf626f4617829300e62c02464c317184a00046368a9a8cb72efc686857d000201822becc15183211f42418c0517ce15f42f7c40f0a7a2cca2bec9bd00022a6c617802d160230c479c85b10bdd09be0c689b1045e14b2000c00104de30642be8c150cb6223e2418be68afb24cc2938b8e84df3ef4000c00117ce09bc1c5c483183109be1378e9d180909be44780018afa000446489bd18320e2c5808a2708de19a47ff8edd0cde073c618847d182a3014207853d166630bc79c81cd04de12242ff48c98002306423e8c15180a145446440018afa38fc2d38cf5144e30bc4b989bd0a9e00024b9c38b160211bc79980728003169c0cc85691e72000464c836b1aad19e623e8c048afb02e47b084918c262f9a1c5c56503b60e2a236c47d18310e2e3688c2f0aca072c4de8933144e08bc0c681f70cba196479381bd136215f46428c3086830af44764317944e17ec15a85a505fa30bc61b8b01048a01cc33e8f27136224ca039c245039a0a6c14a811b057201ca0a1c4d91c7d03b60b685fb056a17442a485431e46289c61280ed00fa11b477d8b01023624cc0c890010572339400840ed8bf605b433c82b50bf617442a18c25143e03b456484d317ce0bf45c78341062e066c67c40ed856a17ec2698be7031e31da00cca27002208a40b685fb056a050c2a0806d137a0e2c2e884d30a862f9c6128a1f03fa19747938c6b207e096c00c8b0101da3d821c5c9bd185e0a4c58081cd09220a6a149cc3703523092039c0110b0a05b415a813d06d602e409f806d007208a42fd838b137a01fc0398c2503262ecc12d4073986e150c580807304260a4c03a438b82da0ad409f85fb00fa38fc2d2838b022e0b34494c3a900052326612851b1265223e23f8be6896f12dc453447188e20e9243bc50710110d462d3825f0b6e10341a886130bae06045148c4a8ef700f479c46db8da200b235fc6bf1e0d1b460f285648d7f12d47828ccd128912d64968f05137111965588a748783063c0d4438384363a2a099c5d30706125c09983c1096909862d8826108ca3cf235cc243057e35aa358c22b031a326a33bc78f16d9185e0e686b108dd1846115804e8beb0644116452f845e013a1d9c573076614ba2f7c81b0582277a2c8c2371935013e0c68d3b009e306a2bbc2bf0d7e1be22afcd4511b208bc4b944ef89de1c9225dcb9716320af456243d3832e065400f43cd850a16e4147432996fa05745894033828604fc055803285b321dc44789dd031a25ca144c997191a280a09dc5a70a7a2fe206dc02d1981006606d8a950bf60ad42e98543152e006455140e594f2120c54740198032036e09d8a848033036c4aa81a9003228f206dc0e5031e0e7c2a485d101b629440cc8587017d03961448a8f0906039453c42898d4201e420a8b32845b08dc2e540e98afa2fdc33b40db85a224a45518a3d0ba62734074822d0912036c54785fd082a15dc00c895509060adc0488a78845b0ca44e682450abe17d40e586fb0e0218ac1018d1302363a2400c895500fa0adc34a813f04520b62074ca3d15460b4449482cf14da03a424b8485151d03a653680e9090e29e2074c9cd05a21f2c08d8d130cfa18ac793868d1a5a08b440b8cb5051230f4074422d82b231a20c7c39f0c22166c05f4019953e00645368591152e3aa40c786cb090208b425d8a848033006454783cd090629e21e6c36707a5006600c8291090e11fc5368a85139a125c06dc3cd01b629422c8c48714f236c41e9c3d314c116266df86da8a2b01f4785840f0a2a3dac7e0418f831e22da271c2cf000512ee18c864717fa29e21ecc5fb0a850f4e29388b6827711f409d8a8e81b7174c15a85fb0c2e0ff4530854301b50f3651e832905a2)) (q (ReplayFast.packedGroup 6 0x1d65198483146d006600c80e5120d006648380190a4a350a00cc01503d604440cd8b99056a367c24a8019005a036c0d78d6100be01d2088ca0b002a06345cc82b503d604446a18d9f092a00b40d78cef1b4a0874652411186de1b0c17f40e59732153404bc51b05fd00662fc82ec802b0dcc04b8d43002a077c094801904f1025e00a81df025200641b98097047a1a54177821b1c7e161c3544097812e00542e981df025201f42a882b51e42039413e859d0b1e311c088427d802a04a40ef831700320dcc11e869504361aa471f40e584fa0b9c1788d34812f077c0948551071603941cf80970b0e36f204bc39f06be01f4350803b0ba615446de859d0b1e135429c809719c50d7e1cf855103ba0352072c01503be04a400c837301ca1d0428b8c2081cb0dcc1af851701ca16c4649841702c20b04204811b2062075c212c7010919105e095840986e603940ef812900fa005415a8141017208f434a870b0396076c0c58161136a34a4786435f802a077c094801906e600f4605425995b22b6a094c37303be0d7c094802304b210244a485170c92267c01e8cc70aaa07fa204c373006e04a20bdcab902f636721b9c37303be00542fc85a3056a0d7c2e9806f0c92146c7d7437383be005468d801906e5077e00a898b1732174c15a81df0bf2198c1df868483bf160406ec52502f1005600a81df01b90f5e095842a86df147c48341df83be160400d8c0b03be0d6628d8c8a867b0aec0f641df83be250c00d85170d4d077e0ef8b99003609e628b82fe83bf00f401b81df0a8a09e434286c3084215840c583d518d6158c0bc82bb0cd206fc76a427983be147c0bc41df807a00dc00d851700421bdc3a0849d10c62bc437d862b160d04a64ce8483136503b637d81591029005600a80dd92da0e2c49f8faf1316008c12c80dd03161fc4324854d0e4a09e470d899e81bb262c0118259045a267a01dc129083a183a011c021005900561c580dd00fa23d400d89391086005400f80430d420c5c2a882b7007629bc203835902e200d407680230daa05cc14081de8047039c0ef82810045005606e801b11ea210c07685a3002a05fc68281df8dee146c45540ed81ba23d412e81df01da07c400d82b70316210c49c836f067a007c1bf803b0236056414b867d1e4e1bac35388d711f2276a19ec1df01da062c1b7801b02f61a5411483d7067a1a9a1ebc5630733226428d8a1486df24c45548af90b2223120efc01b056e04ac47a805510860dfc68c40ed890609741b780ed1356114c0f68ae281db120c07681df12622aa446081910b21077e24180ed03be0cf628d88d683bf120c076825d06de07b44fa40ed80360adc353874115b603b45014197948a120c52440eb94f6120c54840dd82f20efc342854f01d61a7c28880dc81d703ac2a283bf0d0a35742e98a0102f2077c19e8693032e0c2c20b41df940203ac2a2817903be0cf632084890731077e07583bf0d0a357434981df032f065c19e41df8b26167c2e985a3060e21444fc40eb877e1a142d185b903be0f541eb859d049a065c77685611aba007c50080eb060a122479b818b207e19a476e86e3144a03720cbc2b700ee065c69543d78b4616e46ae82b7081204a421283d709f510960ca819709f510262dc82b70b4610240ca837f1f72131c76f4409881235747da8aa688130adc1ebc0771a55077e15b812b0492108478988611dbe077c27d81970b2e373a1eac3d5151a2b321eac48312790efe28d8178873319c44a1438b86be2e6400d837385fe146c483431784320bbe10f869485d72b9422e4279935e120c4cc407980f20ce41eb425992ba120c4b041ff8b620b042f886fb0c563c345749030823f062c361410b8466326a081c54d0b72168c2e9869f098a328c6c640c193b2120c4ed40b186be0bfc50d8a0b0896327459d40ab96d209e200dc01b0a820adc1b980ab05d2006c2a082b706e602ac19083d28037006c00c81dd0165006e03e82b70a9e02c451d86f307aa0c9400d814111ea06541e98127023d006e00d80b10de60c940608d2081630c84690801b064201f415b854f0182050405881290c123e7c1958103003605ac03e82b70216050447a83d302520bac7cf40239b92008c6fa401b80fa0adc2a785a503fe0bbc00e801b002e0c9478588891b8e12cc18785d504b10bbe0ff807d056e153c2d282ef09663e8c65242ef80fa153c1ea81ff056e153c2d283991e4212c432083d30c11096634c8a6a83ff00640b8411f809a3c2c4f2401980fa153c3558321056e348400c854101560dca00cc019022308f434a40198032002c03e83211a42044412c85a5056e153c0e581ff043a086c10f8ca500de3104178842505de0eb428a86410912322408f8c0708b206b208fc3bf023e12fc01e893712761b2445b42ef80e2371c175c32b080d09662d2807d056e153c2e884c719ba3cdc00c8d5b05d6077434a401982d2187a000c0191602096400082ef0059000600082591832006458085d5062e120c5f385fd1e910c5e12c8c1485df096460c80191602305423e802118090a4e59281df03ce06a212cc01916020a4c5df82ef17ce11fc12c42ef99be0d9c3e6429380322c042408259909e301200cc019186107b60f680b908de19a47a68fff0d1a38141b141ed80fa0adc2a0814102b23e6200cca270002) (q (ReplayFast.packedGroup 6 0x270c15e8976835f16fc68541a183c612aa0cbc5a518ad02c63ea80b0830f1044769417b825615646c989a703960e346438f1282f30ce419282b1025634640b0cf17089905161d8803282530ab40ed82c90119040e2fd8e4481d7181400240e58456036e15f8a7081ab23a422888e4818319b400240b18ff220240c687e6815b029c71f814d09d200dc1438037007a066c11f85250a2e22c42af8e8d015a1f9c26e8429051102b628b8525007a115c0cd8e8d0cda0a2423f8487122a181447d40a7814e265444340a7847e2d140cd86bf1d1a0a3c14384e9015a24b45a48c2d045a19b457d80a7167902b65a2851b11be24ec2e588cd0cda2cf423f848712360f0448040a788fe03745ff4097961239ca044c5b7077a001203cc5b7077a01d621980048033097c2eb85df0bf20a8c21f830500ea01e4195832f012e0064044801f08320a1204bc5a309be18f2044c019116a354a03cc07504be17e415185e10bae177c2d1843f087211041bc837b1afa0c1477f8079018a3d6461d8351030a0a145b48aef04f6317c24c8bc3041a085c0e2808903de1f7c24287e48113220c283888080f301d412f85f90bae0a8c2d1843f08720de41bd8d7d060a0d0c317801f015a0a147928b33083101d621c815b000900662658164802b141c286886a801b05b403e855102de1adc4348b42800b00540f5800d005a01d4498801503d600340168075000a090c00c89b1035d00660028015003207ac006802d00ea2aa407286691dba1be471640758032003403c82f500ea077c46b407980ea0054006800504660aec74a8c49039a09f203ac0c1000a003400a82331c863a52023c18b116900360448549000a006400a81eb001a008c50d8b3b057e16c402382ff196601bc16a8a710d9a1a342aa84cd120e089c3598162808f0014044801503d600340118b3b0b62006450d82bf0a9216942638cb300de29c436685550d3e1ebc74581870672123a006c0890a92001400a81eb001a011c1cf803b00ea029c3a0807902f60ba203ac097008f00340028019002a286c59d82eb05fe0aec2d8890704563a544958a70801b0064002825d002a07ac26c807514362cec17582bb0b62091c06a8f0d1efe01a40a28a0b0162064c30582311b2e0a9c16d84a107da119c023800c81ab006450d8005002a18ac346863f120d029e1cf8549058207fc2aa863101aa12240e58f3d0cf63c3203ac075012f00140448019002a2aa40d78e2d0c7e1b644314075800a022400c801500ea114c11982bb1e822c1a03ac005011207fc2aa855d0c622d2c04b84890ce20682002c00501b60014044801503d6112c0118075014e22ac62482bd01d5029e0028019032d025e00c8b3e800b001459d8097006e350a04bc907014e040c1758097120e0054505818d01120ac400c8a1b045607ac2638f971c0e0a04190836d105622d431d80430746356c4b2857f02b2155415c83590c15040e00c8a1b002a0af46248a0a814f00540f5802d19da0bac0ef8a0a800b022400a81eb004600140d780a705da146c12c40a7802a02240f58023007a058428d8259020614440bc40058112005400c81291f02235c15e823305aa1a34348868b044e18ac333860d1dba180c0d085bd05ce09f40e685591a7a341c13f84930bfe15cc053800485cf0af455a84cd0aaa0f7c53881cb19ad04a618b82e706b60054115808903d633dc094851b0e82172c4c2435b802a1e4415e8c49113d0b9e00a822b011207ac0118015039a14ac1738559057a09fc1acc57914e10c5e00a831705ea14bc0604317802a006404481eb19ee146c35342f5803226b2173c019002a1e442298f811356184471642dd8d1a2d3a13cc18d1a39077e2978014826f10bc350806d026e2c0c4ab4179811200540f586cd0046077a060c0190181022600a8179011206342b040898ac2005400c894302f208ac5cc80890a8a03741ea85cb14010376158824902561d5c78982b9039623b2044c0150032250c0bc822b173233ec2b1835d0cde0f5415c802b056204ac044808c80df16cc15f855d14e1006600c80dd00dd04a600a81eb0fe209d42418288803301bc01b801904f204a42ef82dd073e0e4a16ec03d00dd04a6037851704f200642e982b50a861bdc3a082e70aaa2d2c2ac812884f309e416e806e85df073413f42e7803200540f5802304b20b04037834503fe1bec094862b103509e6292806f80de26d40378561056a00642e984950a9a01bc13c8483073109e64fa8a0281b7272424189c680df00642e982b5002a07ac06d85a504f20b9c2fc849500de151c01683d485cf00540f585810046058213cc01901b609e42c082e719260bb61cf850885cf005406d82790a5e322a13cc0190ba6169415a80150bf21254037854710ea14bc0bc40db81b609e4605427f8ab20a541f181d70aea109213cc6851b3e04a400c801503d6008c12c852f06b62422094c9ff1821036e15a80190ba6036c24a835881b70d641df8015032600640f580230a9209e4122827f039a036c15c836081b700540e6801903d6008c0c9812904520bd406d84310cde046c0e78653077109fe28d827d9246120c48642798a3606ba0efcadd09062bca0d7c8c509062302094c245002a064c6e98d3a822334ec32f865c81cb00540f5802d15be120c57a40db802a064c13f903f18da) (ReplayFast.packedGroup 6 0x9f429f40e58b620392153c18f007904561408114854b0ac431442838886210a138c4d11f890626268818884130cbc5da41398b4e2eda08cc56504260042077c2831c8103562ea84c50b4a153c6ae81ff08ca123a068c0ef11a2035406882b901e216dc2d188f3057a22f42ea82b10eae0924473808b05ea0d1c206815b019a0aac0c28aea81df03547a380f081ab229c06880d5096e234206ac0d1112203c42d185f9056a08244748005090a11f41a3840d11c6239c4fd8d9f19ce0354794827d117a23bc174813910f1035607885a31eea23cc16088bc81a3082406880c10fb9034610488e901e2224406880ef11ca10340ad8f47017223446b5815d048a22f44e782c281a3224407380d511e6034447280bb08fe239c27b84f105c222f2068c20911d22244453824301e216dc206844701a232d432a84f1023103be10482a481ab224445380d511ca02ec244889111e61ccc79e40d581aa2244453824301ce082447480f10b6e168c1a3840d02b6033406280b9015235ac182835711a2193c3e488bd04e2126206ac0e700c6035407380f10b6e1b94077828505e23d5206ac0e7041203c42db889108761104054815b11ca035470b4209886603c208cc48b11cd03c617588f101e2062c36184a881e322444788037114e31ac62c86691e9a19cc34688f1006e082446884b7062e22f447888a70b5a082414388d11ae60b5416b80d10452056407887dd02323de416282a6862f23c445385ad04120a1c46882bb095235cc16b84c70a8e03440ac80f103fe33643ee42eb807a23c2104c8f105d60ba401e820911c6244c24288e8841329a400d88f1007a05344138cf7084e082217ac47f11c90bb608f8c9a85d7136453442798fea208c13c87dc84bf0ac468f4179963208cc4c340c385d2229c17582f501860bb42fc83168187229c53182eb05ea29042a6801b128e06341168a2f0186131c262825f104d030e0618a55175a05e452b42f594a6121c3368a5485d7229c17582ed8a4a2982175c8a705d60bb417a83178a9a16943578a2f0036367c4a3852f14bd0bd645382eb05da298c52082850142297436e8c37119d0bb62fb8a590906337c52a42eb94a610cc75942e985d2296c1758b131e8e0bb2174c2eb162609742548b8b0bf20ba424482f5062e0bd4174848913d22e344a787cb157e046c160878f105d0c5e657844516f90bd600282eb162620fc174c4a917160bac58989e9171a0ad41748b7d02da0bd418b8abf058230d406543178de217e42d18dbb15a2054217ac2e916fa0bac589816d13d22e345b582f505822afc4758317130201cc23f806d16ea0c860958efa862f0bac58984a9171617e42d1816d1eea2a2217acb6b05d22df41758b1302da0ad44f48b8d1e7a1bec7a68815157e32dc36b8cbc85d309744f48b8d09360bd455f80cb0df63d341748c4e85ff184c00242f589360bac58984a9171617e42d189fb1c690bae47582ff16fa0bac52d82f5171a19c424484f7195d0bfe4f482eb09522e2c2fb85a3171a296c15f82f5048623ac11b845f02ce26045f68b8885eb2afc17a800505a22e3433689e9106a0ca433b42f588660532176c03717150bae175803708662e2a175c2d105d609245be800508fa12142d38b7516ba04ac207861b056227ec518853d07363c4c3268aea85d72df44f48b8d157e091415e800508fa12145ba8b5d081e07b429e898105de2e2401d8ac915dd0b9e295803c85c7155406d408f9132146c50a808f1432149c03c89e6811f023c28b8a14811f023c598414f85820bba047ccdb1a4900be0c984c1048a073481f84310dda19bc334802f0056073c7ff89571a7614c429a8363011e0edc1f3814f1fc50b8608d882e85b71fcc6a042a795562342144c8c501120b6c4628aad046e022451b828905c22bca0f8c8c5054e07c457842a785c60b9c03c8af683e3022428f8af7054e2b2c0f84089806e2bdc17182eb01122bc2175c51b11890ba63c7800485cf149446242e3918a149c55e42e180de2be216dcaf103e328dc55681f1192a2742144ca37155a131411b8af905122bd445a818b19362742144c6f90aee1bec4b08f4d05123cda153c50715e50a260c58c6b13a105a6144858505b605a415342db8b0a0ad417b85d70cda3f442d38499068e103430988b9164e3f4a153c5a709320d1c20686131172174c5938fd11fa50a262d38347081a184c336805111723c6402080c50f5227ca13ec40f024a0f14502427185c6169c2e9827105c20ae431080c50172103c78880ff08de19a44178fff02360d8c3e581251df6072c112830707920ad42d3827d09a6014c7d686a508e2034a13fcb61156e25e429789e284fb0acc46e4247865e2cc2118c9f91971083610f85c682e705cc118880e82e716dc106840d048e20245f187ff02e6143c40541738b4e05cc2628f551e3e175c2fc833b064e238414242318a2e2024118820d900608342438800841b08342d18803000a11fc2fb81331009097e2ea82b1180600b2106c3af041a203a123c4d9048e201c22d88771015091e123827d04be201a13ec485068e200419a894d0a32202212fc517101e17dc61f425981220012123c47d100908c62918db10ffd083640085230a1a145c3ff880b15fe20220ffccc502c907be0e6834083c716bc53841df9eca0bec48c41c592ce))))) (q (q (q (ReplayFast.packedGroup 6 0x29dc001857b17be34ca04ec66d00a210342d38cb50c2603340628135025e02742db83470892176c1828151003e06d42ef80aa813b184c09a80c5019a19b40bb8051081a169c0c081890b761f0402e809d18aa065c129817d030a23d4107854f1c660d1a0cbc0cd0b7619b419b8d1883130d1c0bb87cd0cda014465a81770b9e35741f241818cda0144145417f9f0621220a8c2b7012205dc331815081e738f46e280f31d7d05de028866d0cae02f4071c347065e38fa070c7fb0421025e1678096817b19b402880898d0e017e2db82850179016e00f8d19055101462068329036600640bb866d00be0d9c1a3831f0302174c1d5800300a2174c2df822100b6111c13b84491de21264378828e80b7010c02d40518086014402dc0e300b6038202fc08902fe017c0c0c5a70b7e05dc2068f09011232ac0cf405f82ee06040d9808900be00741cb861280bf103465585950b4e35b45d3805e830310341aa80ff081a05dc6558089067e329410b821d0d2905de33681770112006471f417782ee0d1c18f840d1452184c06281b3003e06c40c441778c2606040bb8551011210340d985d90b4e0fac7e54181811205fe00c87cc82ef05dc1a382b7036616fc2068449060a0d5c0bf8bdf0c5a32920bfca170d5905de04481b3065216fc20685a701c60d1c020805d01c20aac19f8e31003d03862e980e1060e0eb2070c09d201e000a055c185041d02260448db10b2a290c00d85d303660ca420680ff19d2000c02f826907ca07640ca8d1680bf017c04e401983660ca420685a7068e006419a8327065e02ac2eb85950ba605dc0d28ce906ae2e9a055c01901130d1c0d9840d032e082200cc1b30b7e10342d3801901c239dc14082770bae06047ca40198b7e00642eb8f54803316fc34082b70652169c055840d0b7e184c77f83471e2206cc155868715d606146718cb90d5a060c05c8c030416083c114836b080a05c409a83890342281400c817f011e02242378f4d0d1a2c7c5d8417f83821a5a055c1b30b7e169c1a382ab0d5a184c2068f11056e03140bb801f0bbe05fc0c28183101a02aa125c51d011d06ce1a38e0d0496093400f83050b7e10340d9844904ce0a8a0d9ce0d0496093400f8599131e0c7c18281b286b30fe460941b38f9a06cc4654351860a2da2194c40d0652092c12686131c1a0d44656801f061a3cbc34c435382ba182a1a8c3290b3a152c0ee815486870ba41a0c51b01a10ce61d281548653184c06285bf081a169c7878ba0864b293402741898b760d4c0c443178b760cda173cde905cd034e11280d2810f244c002406380c6021a17ac22505f1005600a88670a2e0002175c0d1045e33f20dbc2431b2e0afc37081b704c10b9e2bd8104858b2ef42408bfe855f17dc7aa83cd1df909e615b88dc82c7058c178881c82c703a4072852700f2013a072c8210a4a03a206acf27023e31aa027c0e9009e149441d404f809e17e40748511034a20da027c82302e60354121883d057e03a411b845f0fea013c41c854b057e16c403780db05aa20dc2aa868d099a3a1c0b1862b1216206206ac27901aa05cc07282b1103109e606a88110b7205cc0728819049203a428d82e9062e013c41c8547098e168c2e8872503fe20ac17d8c7f1062300c23e883281cb09e441e40d581d220f402788390a9605cc41180e505d217d406a82af1031039641e804f107203940c5822d08422062072c04f1072152c3928421106e386c40c40d5904605cc02788390ba217d440c8c031066121423e882d004220c2027c0e901aa1fd417582e71022013c41180e51079013e074851b05d20b9c40882eb01aa1fd411782c50b4617e40b9818d009e33ec40c866f0d5e00ac306854d0ae60eec41642e782e60b147a3882301d203543fa861110320b9c219883281ab0b1417a8f4701aa0bae2ac883c81ab0354192883c81ab0bac0b980e90df63d34288883701aa2f2c7ce8818864b204417a82eb0a9e0b141368ceb10310bae17580e885eb03a417a83178a2220da17ac0e905d6208c41e81731796062c07482370b96035440c42f18a3603a2175c51b05d10b9e29582db893600b2162c52b007a20ea161c12b058509b61608d68826f126c00240cf8c4214fc20786bd025e033c5f1840281d31fbc17380e9058a1f7a074c26d026e03a409987e714261464068426d81d204cc3f387e508fa1f8c1fd8e2e826f03a417381370bbe17dc3f2848508fa1f7c3f1813b881e09b209bc2e705d616d409b87df090a1ca43f2413785d604dc2e880e90a9204ec3f280e905ce168c0b981330fce3d240cc89cb01621f6c16d85cb0fb104ee2e882e708fa1f8c7a48d9f182e103c09d828485d704cc3f385070fd104de074817705cd03a609982e7000a17dc3f084870fbe168c23f87e30ba636bc05887d302e61f9c4e587d9048a09543378669038600ac76e8fff05d61fac2a48d9f026e1f6c18982bd01d2136a175c1730fc2121c3ef81330fce0b9c2d180050bee272c3ec824508fe1f8c2e98daf016209543348fff0fa62acc40d87db1e8e1f5a173c7ed1ed204ce170813305ce10cc3f642e79b62148c06841338fc204cc24387de82670bac3f5813305ce1fb2175c2e10fc2181423f87e282670b842fb87e10b4a121c23f87df02661f8a170c0050fca337c24287de858b121421987e48587) (ReplayFast.packedGroup 6 0x1d84818867b019504d605e801d091206b4003811503d206d208ac06700d2070439a4007835a007424480bd00ce013400387350e5e3d9c0be815901720762026c0bd0e6e1dcc03380690269001e0d6806700d2001c14486270c560b743904007835a001c00e87b300ce013434681e9046635c4383828104263962026c06500d2089c2494007817a062405e806700d2001c39b81350ee5001e00e87b300ce01a413e8007009a0b3c3af82bf1ca1013603380691c9e0a040b1815d02e23922003c48900ce01a45b882bd0b5e16c472882cf0442393c726826b000e388a00ec0bd04ce02f407a8069009a06cc00e80651bd604c473581150ee60574383824d059e1d7c15f8ea6849b0a0475141358e9a10c40c6871a822b01a40d9804d003a01946f581351c2204c412686130f0a0454167876105823a9a08ac1150e9a02ec384424d817a06cc00e806500d201346f58135026239ac0ec81e9857a09320ecc06700d21cf439b87350e8e05745b887050b62045439841b3817a019c03481b303b207a439e87370e6a122c313873b0cfe073c0358069090a172439c839f0e8507a605e81b303b201ac032806903d207c43b9848b0eee124c32c8edd037a341c242877d073e1dd20f4c0bd04ce02f40d981d900ce01a414c862b0d1a19fc0e781e8849b019c03482990cfe00ac032849283d3122c03580690942121416b87830f120e7c2e4879283b3019c03280690f2e1d1c3c081b1053106ce026801d035a17ac12980bd0bda07a40ec81b30e6e0af439a41e9857e0b043b941d98ec20af43af41b3817a099c12681b30e360af438c41b380ca01a40d9877302c605740b88dde8367019c0348a8b11761d320d6c0bd03131d1c3c0806700d203e63ad88bb0e5903d603280690f2e1d1c3c081b30eb5013600e80bd0b4640ec07a804d08e616dc73740f5803a02f410f85370a7603d40f48267031204c467280f91efa06b42568eca831302f410f80f503d201947008dfb0ade08fc6f840f5817a007407a87b90a76087c81d85a3080a1bd431a8a3481eb03d40c480bd047e02f4133821d00ca0764251856f1bdd07660328ded03b237e207ac1890a7614dc05e801d026a04c41e1826719ca03d413b84a30ada39b213bce7d0ade330a07ac5370a76339425284a701ea045466182cf18a23b0a07ac4a5094e330c4e9827701ea3dec6e642778e0a08cc3844189817a087c00e826704ee04c41e18189094e12947644277817a099c10f806503d237f42518dfe83d300742db853b043e10143dc86f51ee2111a0c4ce7f09463a0200ec277043e02f413b818903d20074325418984ee019c03285370a7606246ed8e670786398c672856f1cb9062613b818904260f0c03380651bba15b46eb418984ee14ec29b806703123994672856d1cb509f605e8266831309dc29d80bd04ce129c1fb827d03121e5c3c1848b0dea1e2213ec7390e8e1bd4245873a83130194034818884ef019c0348ef71cae0f0c72a80bd093e099e033806500d21e2c3df82890e7a06c43134253826a0bfa126c06500d20a046f342318ee625643a6420f890a1e0a05ec0bd0009082603b81270f32014c672402580d601942e984f50412009463842098ba601f4104821d1251082627a806b00d23e8469341d98bda1d1c119879683831cc42d88b70836b1dcc3af87810c461c620d9c959036319fc0cac02b092506262498c7b0f0d009601289b681f71a1c0ca80fb03121f3c53987ab090e2a543d141898eb2062415c806b00d206c43e283f10d9e075c4ac877f058e1f443b685b1149d06c60ca80fb0bf6045c00d87b109021e8a0cac745032a1f3c395875900ca01a40c681b10cb207ea0d8c06b00d206f40d0c5c90fa106560ca872a833f255c42f865c832b03ec489819e83131d6407d81890efe17540ca8d9b0e56067e28d87c4832f0b342c58436832b06243bf80fb002208a403280690e8a1cac0c68e250482084c7d8418992b219fc0e7806900ce03ec21887d100d61cac2e481910f9e244c3e2418592b21d620a8ccfb0e5503ee07d81510d0e060623e87b082fb18044ac41518d0e01ac03487d10eb205443e7817d0efe25641f4867e82fb05443e782b50f7a1f440168c670eda16c409587d100ce01ac03280690ab2121452787a3057201f4046821f1bb905463de8151031e04ba0a8c1510f8a1d6403280690efe256433f802b12ae02ac3a241518f7a054400d812e82a31d643a2872b00ce0194034818d00e61db463384310efd04be24287a281f71a1c3de40ab80060012054ced11c2a25040e9409d89b202b204bcb6309022de202bc5d509c500a62428848800710340ad8177017a053404e82b7081a31f407f8003018a014c1f281951169000e05482b702ee19b404e840d18fa017405e805100060a3401e82cf1612370c75e802906ee013a014c2cf16123af46e186e501f6015c04b4003881a03fc0bb80bd00060c9c0a6400380a202a404e840d01fe000c06280bd02ee169c01481b511ea08c45028d9b0d863352014c00302ee02ac6cd80291f9502ae20682b7013a31f4062801f01fe02ac30a827d00fa08f407040ab881a0adc04e8c7d018a007c07f8177075a101c0388d5d069d02a620680ff018a0adc04e8c7d0cda014415b805b060a2a842c98054800719b40bb8051081a174c2c685d10152)) (q (ReplayFast.packedGroup 6 0x31d43e34065800e007403b806b0a2e1a3411986d30f8e001c00e807700ca01a4249865d01f6035438a407781f61c5a033c00700ce01dc292871880ef01ac33a8007003a01a43b785ad1c2a3a540df872c80cf01dc0338069003a001c2d58a8b00d601ee3468f8e80ef01ac00e875f0df62fa4346856d0da501ae01280bd0316026c035879900f6086403b407b80f60092035c0bd031618ac00386c300d502f67a680c9017a0454001809a822b1d4463587628193026c01280c907ae047c31584870229047e04d801b023d032623f841f1e9a001c0648c6b006e1d9204dc135044e001c04d85170e7d04d6113801d000e019403486c30316124c7a680070e5e31ac01b8730825f031468c85cd003d047e012829f0c56001c035c51700d504563ba89590e9d026e312801c80ef00942a581e107ae2c82012c03d000d007600385170a4a1c8c00385250a46143418a8715007a0074033806900ee22d40c58431000e00f426681ff116a0344141871915fe0ce45e782fa803b001c05e801d0b5a16ac3b7401d800e007428b802500ce01a429285c50e461c5429186c30b4a01dc068818b048e10c438e8719089e0ab45d2872080ef001c2a3803c80d71d544ac8778804b007405e86e9013601ac00385170dce3b7431580250ed21f0c3e385ad022a1de40f0807705722b3c0cb807d0f6e12143ce40778be228fc03b411580ce01a414e40778aaa3d4418a402581361ba403586e71dba04542aa8025113e1d243ad826d08421d2a012c5a5000e145c04d81eb0dd201ac4a880250c56256400d8077033210843dd84850f41045609780070a2e026c0f586e900d625443158115023d04be00384c7007904560128d9b0229047e0338069113e1d243ad8fa5053a1d2a08ac6e90c56256408a8485004a006c03b84770f4104563dd8fa503e101ae15980070a2e199c03580690b921f1c08a85fb0f7e121400d87a4822b0094331409b8dd2026c333806900d617247a687470eb61cb467d876e8137001c28b86e9044e019403481150f86026c3a14115800e145c08a873f0e621b0c3748f4d031631ac3974115822a001c28b86e90c56089c032806912b207e40fd822f0316047c0978135054e1c6209ac22700d201940fd818b0c56256400385171e9a1b0c15a87690ef21e74798812b090a02e409e816d0f6d04be00386c30f59047e003847f090211f408f86c30f39047e08f87790f4e1edc15685fb09a5047e3618006822b1c5407dc525000d03263a8847f0ea502f601b8006804b174401240778b4a006c0cc8775090a07c200ec007006e1d343b0800700ca01a403b8737003a1e3406a865d0137047c0fd40778ec2001c01e80770f1a035433e8421046101de28b8006803b0194034819e800f001c00e87b109021e8c23f87ab19be0d9c3cd87c4803b026c01586910cb206f47ff80fb000e1e5403b8745003a019c03580690fa2189c3bf82330b921f3c0c787a3090e1eac63186c08137001c03b874501f618943ca4077800e019c0328069017a026c09583d70fa21f3c03b8dd5043e15646ee4077800e02f407d809b07ae1f3c06481cf0dfe1f4415b879500ee156c24489bb0eda076c255409b800e026a064c00700d601a40d0409b81361ec205ec00701f61e5403580650efe061433f81cf01361ec43e882bd017a1e8c03e801b0f8a0fc43e7839f06be08946fb40bd800e000c24387aa8137001c23f80030f55007600387bd0302001c04d874500d601a405e877f07ae1f3c3e8801d0d1a199c2e4401d800e00743b680bd0efe1d5c15c80fb0f2a1ef423c8f3b0e1e032400240bd81f6001c3ca875901361d143de806700d225640be84310c5602e40c5868d18f204ba04dc0070f7a0604003806700d21d6404d877f08620634395409b800e07ac3de8023025d00760038759000e1ef400e874501361dfc002848508fa1e8c3d8807d033a0e3c09580cd018a016a04dc00701f61e5419e812e803b001c07d879500ca01a40a881950cdd001e07d8433000e007405e809b0f7e1cf43b3808f057e090c22f8720813702f400e809b000e11f439d87650ea60454121845f0e3d04c6119806e822b1d9415f87b481f302ec35c4007800e3a3c00380f5856212aa04dc00713ee001c05e802d000a0136095875d0562103c1528c7d1f5100763c580bd000e00b400e847d0f1100763c5818f041d001e026801d000e02f40338069013603d414080f90c4e0af4315868d05aa31a408a822b0e7a057438241158e423cec38140f980ce01a407c874681eb01ac0348ea1043a3aec15e80f48137007400380bd00d6019403481f10e6a045404d81351be63a840988e7505a6084c755413580ca01a414081630e961c640ae822b031a07d44e0409b80ce01ac034809b1ca614a43a58719031a392a08ac06700d601a408a8e53043a397a08ac06b00d2045410b821d1d3208ac38c411580d601946fb8ebb02620a0473c815d02c5007600380bd00d601a4167801d022a1cd43c0875f057e3a9411982131d5d045605e8007003a019c0328069022a1d1c3b782bb03620a5a08ac0bd000e0074033806500d2189c33f802b026a124c08a41358912019c03486270cfe00ac312873d08fa0e4439d401d80ce1dcc3cb878b0ec20b0481881d70e0211f479e8d090f11001e033801d091206b400381350ee6) (q (ReplayFast.packedGroup 6 0x12605385e70bbe17641a082e90a8e198c024896b162e01a40648aa480d30d04174854d014e012458585470902121c58782c300e901262f380970bb20d04174854d0bbe198c2a38049090a121c034897f0c72033c4bd406981a2179c04b85d906820ba4024848500d215342ef86630a8e029c0c680f1021602d473b82ae809301a42f385df0bb20d041748663012e15342a38b6112f208cc0b380b501a209fc2888b5f00920282064c52f01a101a62f385d906820ba42ef8663131201a40c680d080d303242f385d906820ba42ef8663131208cc2a68b650a8e2e540888ac700d2120409580288193179c2ec834105d2177c33189890a9a2d942a380b501a2063406480dd090200a2033c2bd00ce180a078c97f17022c440f7802d1d6103265ca89f1158e14bc4c440a78d0e025a051c0030059025e078852513de029c04b80030145025e0538b63012e02e424080a30c422de204bc09702f2261c0538b631ac6096c240866f1e9a2de4015868d03ee032425d81cb0572310a053c115158a0ac404b8b19172e047c17480a7025204ac1eb819d1d722e4c05c815902f61b2c3678f2704063cc416b8fc314c104a60538b7908fe000c5b740a7823e025c053411f822a2b1404b8c370bfa213c5bc847f19be2dba08acb97012e2c6415e81ed023e261a04bc09702762b14094802d170611f408a8b788277025c5c189ef01a204ec0a6801b090a2d8a094c09702522e0a09dcb83130e14bc5c9812988fa12140028b790bde2d8a04bc0971226053204bc9ef02522b142fd8b930276261c0a681170036025a09dc52f01e104d62d882c1102a39ea094c2c9025203443368b6f002225d4530816d056a27bc09a823d130d04d6039806d08fe04fc0958b78825316144ba828a823f31240784115825604a2081c24f0b9903fe4b18233155d030e17d8338816b030c4e24049898a329c12485bd009214041128c391ea501262628ca7049217542d285bd04d2012433580b50bce13bc34f40f5856215fa03ac0f5161a01d42918b2e81f7167c02a40f7898a0e0c28040f581ee2cbc03c80f481ef149446940f5965203d428b8b2e81eb03d4595845b000903d62838b28800f02ec00340ed8b4e3c241a58f2d01ed001e003820481cb15c46a840c985aa2c6204dc19101a101a6121823306ba32fc03440919e9e000203bc96f1a922682035c4c706da0f6c19780fc80d3374c767406599222f1c4b7402980d230340328b7b005201e460040698a4a2472032c527123900be1588c028053146c48e4025861a0c4428240218a22246a00ec9050a362f2200ac5b1145500360068865005200545cf886a802b0244006886f02e6006c3fe802d00d50036048800d1092008441485fb002a007408b8025081e00bc50280fe805f05cc3fe809110de046c0958163124a0a6c33f802b193e1fb200ac015017221ac0108829001a2124048886f02e60074017811b0256058c5ee87fd047a3e1c008402f9a6e00760068a22802b003442480150006009200ac02110520ad40b6813d02360244437886b001a21240b987fd17ba039436b8a22801b001c0108829012221bc0b9870d001a1ff400a886b003a06a40174015804220a400a82b50bf616942a1854d1e42165442e860700d100760b980211052024400687fd10de21ac6a581a904b6058c492866f0cd209140158fff1a763c0c14a400d803600340a64015804220a406480150172007403e8d5e803b062c0b980ed0d8a075403b8849002a02e4010882902da1b5c0324015831605cc00a866101d9005600a80e50baa008441480c9056617ec0b6801c802b05cc0c5809110de026c4358ee50cde070c0768647062600541c0832481db026c435809110de062c323831310920c641a388528193026c0cd40bd965a185a017c02f02c5026e0c580211052026c05c80f50cde19a4793802b1ffe03b407280c90ffa2f5405e40ed8b4a008441485fb01f60acc00d854f01d903ee0b98245012221bc01088290ffa34ec7818ce081eb062c0b9807702e6062c010882918d625d440b409b831605cc55d80211052026c159854f0036169401088290bf603b67908a22819300845d58828813716940c5802110521ff404d80e50baa0ab40cc816d09c202f403683471ab502f601088290dfa1974048886f03f607f40e582290aca004440b88730572356204dc7fd0cba0244437818b1a7608bc3f6409181362e7c43585470121026e42485490ba20084414809b0b4e0664432847d0276217204dc02110521524429800508fe17ec42e8f2315ad02462e880211052121424388650206214a03bd03f02c501ae0b1852f0fd90196240885c80430084511806502c621cc0b982bd03da1ff462487ec80cb008442e806500d311fc429406580ca337c435406580061ff426c8d4b02e621cc0858817052603d2010c87300ca0394427806501ca0ac42e982d10bfa00840bf825900590086432806501ca0084014406580ca1fb2033c0ed08e9019615e8173048a117c3fe806503da2122032c173057a091422f87fd045a1b742fa818b000221ac24388ff10a60cbc293804e804b121c429401d812201f46ad4007800e00dc00e80fb0e59007600e807700d601a403280fb00ce1bec0128be90aaa3e94389406980ca001c00e807700d6143418a851700ce1bec012873f1d0e) (ReplayFast.packedGroup 6 0xc6c42540a1805e02543fb80590a26204a017c0950fee00bc02c885710261ac4099402f805e210400b80e9090a142c42a845b10b100be42d80950fee005c2a480a3005e0282051c0950fee0bc402c88571026090c15f845f05c102860b182bd189203a204ac1eb012a210400d82f110ad02563fb83af00062104243884a8123252c4c987f701f2268202cc02100b20244055809480f301e400c4095934212144c68cdf0009024602c80ab13450166010805901222fec28889148123008402c8233005207ac168823f122a066c0c68cf3045a2b9c124802d099a3154002405980b20064041c079002d0166293800519be1a5a010c4eb002f020c00b809100b2008445688d5112e035437e802905da15b45f44059802e145c02c409391ee121c4824091806e005a041c0170a2e016400b803d1226005c035c0810009016648a80218a4a005e010806b014e03f400b8bff0a0e000428c86570031008600580210baa029c07e8cd5002e01640cc86d10242154a02cc01700b202b2035c0a70cda03f2010c0a7004228445768245014e03f45d7848519aa005c5ff89a90326028c00c802904aa19a47a68edd0ce63ffc346806b150a246c2838b4f00022ce40d582cb02d101ae2d882c1019640c42f8808304c5005e00b8059814e008600180fc802f26a400b8aed012a029c5d7802107ea01ac00c4021935200844898b39046600a400b8aed014e162411985470ae60244106836c8043029c66a40179352029c014801718121564010805913362ce411981e30126000202cc0210052005c6048a850b62123437d8f4d014226a2010c017005a029c15c8021016a03f402c8584816b046401640218572029c66980fd05620924045821b004216f45ec8272802f005c00c800f014e024e18e80fc802f151c053801700421a7c392833305f500860108000802f131c2a3836506720c1c00b81df0125029e6658bff016a0cac05340b5801602d46048ccb17fe358400d89a90a9a033c2ca859d0992132c26288a91a1e097c000806d15da34bc0e686cf03a2001424981991671033e6658bad17fd02566048095142102d66658bff098e0f6c053c0190147149c48d40a19afe2842048c5550aba024204dc2bf0cd23d3476e868d0c6626ea04bc00b1ee90256297891a8103148c123801880d30644216404f84121b1a025c257008719a47a68edd0d1a3e342f840358a4a143401a81d31aaa27b411a856d1e9500d61b18e9503ae15b43808344806722a426484cb0676097a013c21b1e9d003e28785230001002e2d285a31c7e002c6d3804e8017003c01385e30bca00cc2d2819b006a0e54005810d0102038480281b90096160c2c5822504f601a2019c033010216942f285a30bc6010c76c8d01012a1afc10d820a80873d7402140959a2a161c2c185a31af2140c0504043801e3de400780270086043404a80d88087010c04ac0271ba2003a019c027001e00cc08785a3013501a60078027020e02042f285dd0b460bd432840458a460062021c00f0bca169c0a24033804e003c04085830b1617942ee85a3044a0be40198107021a1944111827a8067003c2f285a70065009e0408d3101ca003c2d285870b06168c027837d0446025a007cf5b00d216942d18e3f0102009c62280a31a7e0dd400c84ed0ad6351c27e8d39070a0dd4040804319e201141ee800e804f13b405180a70ada15c46c784fd1aea0da400c8385004e010e02183e0804f072404080950b4a17942d185e319fe009c1818d81078e31cc10881f317a61afa053c0a30ae2314a051c04f01463d741c340a3809e0de405185870b06088c27f8f5a814716942c385830b46025a050c4f3000100ce7bd8032813700dc14540978a0638fa040cf5b042a01a62d285870b461a0c0a6404f8b4616940a6404d8aae30aa024c6ef184500660348019009a001405089eb012e168c024840d038e2c947144049809a029c00280970bae39dc02882eb047e0b9c0404019809a028404b801900923d1c58a4049812e1a1c02485d30032033c04d4049814e025c2d1804d0092071c0028019013612145928b0a809310340024019809a028402780491582026c0028097090a2d7c70e80190045012604d8005009a01241a18725098a1a7c02184271b1604e42428b58809f0344027818b000a01340508049012e06440c682e90e4a00644c1404f81a240fc7a6868d0136001411b822d1ae2013c696847d0051026e02680a116fe0014024834105d21a7c262833506760c9c5ad813916e50136053809b162202d403a804d05d2337c2428b0a809b026c05a807513ae29045888b1b009a2a940678eb50cd231b4001896a809b026c05a80750146026c05a807516220134067c47d161d02d6704809b816a27c45318b8501ba026c6358f4d000a11f43468029081e12bc0278f3b057221ec6e5409b816a27c4067809b05d1037605a8b85090a2d92067c0b5170a033c2628005090a33745b240b5816a033c06885b1057e025c2da8049046e1c9c0b380db0d1a15547a6851b05d21c940c580f7073902d61a080b4819f02845c88a5d16fe033c17480a7162a001400182bf0142260c23e8b77081e27ac257824303260d4c02740cf8142001466f811c805f175401740678aba16bc03340c984663792050c51101a101261a180490a9a38a4034c433012d)))) (q (q (ReplayFast.packedGroup 6 0x1c28b8027004100560038517005e009c00a891e805f001c28b801d004301ac48f401d814a244c01e4015884200f2003c02f003a001c01e802f00361084361818b002a02cc45281cb17a20084445842311450086286852b006a2234010807104d900d62d5804318d500862aa807b00ad001e0178007003b011401e802105e5001e017803d000e1434459801d01be011200ac04506ce00fa003c0070102005444a40078102001c00a8910800f035437e868f0486020415f82ed13762fa40258d0305ae08e442383ed02961c44003402f807a145c2e0889b116202b4121851711b216b429581eb056e24bc15f8f01008600d42668255118e062c0f080a6802b005401740a78a96339410540a1804e001204ac845002d024e15a80948077048c00b4015800a024c01d8f6d002901ee2b68e9480e316b437d86fd0e0218ac11a82031a0602a201dc03d000a024c05085ad014e036c28b82370a46006445f803b073e0cb41fe83d100a601c403d40a78aaa15b437084890c62149445f407b8d6a03fc17186f4802b0054818862b00f50286158812b0eba02842448689191e05645e640a183ca256a049c005109e00f4075803d014200140498f6d1efd024e315868d01250286571848715aa145c1cf850915f9024e04984871206250456a409392222504571404b8b56012a013c23d0d0e009c008884d05960a2a042c47f1679009e042802701de0532042c02702da366c00d84031de9009e2fd80ef004e00f4049854f1b36045c5c380850ed63ce2049c0ef02de19b4013803d167a020c2438b9a8107020c00b80931692333c2fd816d08fe2f841a384bd0142030a049c083002e029c16880ac810703445108083169230b405e8afb150e07b404940bd909e033a049c9b901062d2451082bd048a117c4964083810602f40704083817a26e415a82d1010617ec0b68c2d152e288406c8243012630a40a78afb02563bec496806d00e503661ac82d1017a036406e40bd817a02aa070c2b518262f6c20780e115f6008c095802d18fa35bc3ae812e81c3304c5ed89b914420fe42f780e1185103765a482b5144226e404185fb02da2a5c49684b5051633ec42682f70cde08a415c802b03ee14b40e58afb092e256a06ccbbd0cda121c5f040bd81ba0b2406c40839692020c5a485fb056a039463380bd012630a457d89b9125a14bc51040bd977a126c24380bc81cb2d244dc85fb056a288416280951852266c57d80e18a5e24b2041c08301bb2bec06e8c2c810717ec100808281bb009c61482b502da288409a8a970596036611e801081a30fe45de8481090e005c05ec0bd17c1033e0558c13005a0fe40c78cce814f000c05340cb8902005a061c481177902f66098c2d081e188429f8f110172288405e866908de2bec158812b0c363134183824f02c102f65108fff109e34dc24b8afb023606ac6898b48816b156416a8a710d1a1a442ba86670c1a0eca053c47f17c100fe30c832f0d86151c263853f1eca00fc061400b801609e2051c00b1951028600583ca8137002c5fc409980162e9204ac00b05f9024e005842e8123002c0e340838016139a03cc00b096501de00585e880d3002c2d04065898211bc337802b032602f2031c00b0b7e303c2d040598016066202bcfa5111900be23f8016804f002c166400f801e0062010c0df003b151c1118026802f005c343801d0042006429388d48053146400c4021802e1a1c00e8083166a146c46a401d803a0084506801700f2007429388968043007428d8896803b016400b8021005200bc00e80630a0e015a031c0c10039016600b801d0bee030202bc2bf0486039c24d861d0136122463588f90d121b8432a82610132051c7c98174805f005c00e8f430042146c4564021803a19b4010802900ae001400b825d003a0b4430e802f091201943704057800a0084014801d002e187424481b71229008602c8020805f002c00d85f704f21a741d480568043005c00285f7034a22b42888a80803b008424d8005003a00bc01080950051007600e805900c600840488427090a299a00ec02f0042057400e8029032601dc09b809300d21e1c28c868d00323d3412d846b1a21024e0c989c10b861a3a034c01d03d6008424d8063005e00a40ae81931b2204dc4618e370059018e031851b0a0e245a031c02f0042126c0148063012a0012031c0590042126c00b8091150200145f180478a1e0062010c017004201640348047012229f45f185f700320694049404780d200740148017008e018c2fb809b1db5018e0988bf2808f00a400e802100c62fc411981670216011c5fa4069800a008403440938a1e2a02034c0170bee0164168864280432eec00e819309b207ac16880210336019411f82851d19007600e80ab00d1024602c8a7e80ef090c15f860a80d3002c00b85b7003a0b4403b89a1005200bc24189930c2610341a380b90082031435c8b6d1296257c016824917410076048801d1346018c28389a480c7116c00b401d812200bc05080590146002c00c80170bee000c00e845500c636bc03480928147028402c801708b6028c00185071639028e00585f704f201f42a883fd0691028600b82d10c8902461688017055e00bc26c8059005202ac4a589a1012202563c786b8805f00a404a87f7005e14ac05081931566058c0d48841090e) (ReplayFast.packedGroup 6 0xc41508249048204ac0418f27009e004426082550902062c67180bd047603fa027cf27019609040188c610a96013a018c00300620094042403d890201e2018c2b1007a00c407d8124807b0ac46414031804a00c404182b108560e9c1128c5f0622015411085930a0a050a018c03101550096012801b090211fc0018106804b025c210801105621754095803d0cc612242fe84b10072076c255806b1e26023402d859f0b26089410b8221024a0e3401280010ef60a1c64b81111d59025e00180a0811303c411b807280f311fc083403d82560ac403c803d002e166c187854f00b60f4c2cb810880f304ac09b4031812e175403e82b70aa204ac0a08eb902d612c403c8017015e1bca009c1ab017200260b682b5027a357c2fd80e10de2022417c8cd100b2081c1e780311512002413281128013357c378816d056a04f46688059040e004c72086871df20022044cd5f0de205b415a813d004e0b2c164808907fa01fc00980088113357c378816d1c821a1c15a813d1ef20a2c2018113079e068c02c40618ab202f2021c08900a2010c0a4840d011201842da87290296026c54c8b691e8e3d8c11f89711fa201a2044c061081a12bc044414b863e0c8c1ff41498082184a030c06106620cec0a6406180c20cbc19a840280c3020c0a4804300520c7c1bc8061010605dc014406195d609c403080ac829305240a680cf008505261978a38808f0d9c47e84851241010e0218047028a0ffc19a8870808f010c1b384048087011c19781490086052c50e85111135052e28d85071139010e71f87290b52010c41280b90d0e17dc0a5814f0cd23cc20a7c5110d0e3b74497877111b1052e5a384b9184d010e41280b90d0e146c28380428293011c1978e3f0e5216e40a488b30a362a4a0a4c5110a0e22c2023c00f0d0e1ca441285a90b7202e40a48047028a22ca0a4c047028a010e44e88db126a3cc415f804281df11f424080ee80af01c42ea85d1007f00fc02b401986e200620a3c3770031051629380188277118424c413988c20eaa096c4610259005e0ab8016826f052400b4125824a005a09ac39f002d04ce1d0801682630e6c00b412f892e005a095c12b002d03de20d801681d7107400b40e9882a005a072c5d3002d0186343806081c3009c2994099883e026206fc5bb1b4101ae158806a819f316c33240cb89d2006c07c80030147121c073408f811e001423e85ef002d015e06580a3002203a407380c901d6015c28d8487010603e42a68099800a11fc15a80988197004407480a3019203ac06785fb187e005c24080ca8193032415e857905dd033e04784850197032c07c40998132005a065c3670032337c40f40a992c60634463406b84a2307a025c0bd090e02ca008c0e10006004400c85270095004600880831b620382008c06b0152004407280cf04660b543458edd147e00043468f4d025e03dc0708481002e174c2078519003232040ad809101723bbc06f40a9825e03dc00880e500d60ae415e82bf0152037c1248e61019504be070836719be054a070c12f0022039407080cf0266037c09880a9000a04d4115804a826b01ac00880e5057e005c16a8e130d1904ce07080cf025e005c00880e500d627dc05482bd0022039444f8c49009503860708131113e01ac00880e501520af40f6848701ed04c60978017109e0012097c47f01c1001e00382e4810b001c0424083800e020a006c007001904a6003824a8247001c0e24001800e0002090c0070d7d047e0038520823b001c59e4119800e2d0208bc00714c904560038b448223001c5aa410f800e2c22086c00716cd041e0038ba281ff001c53640fd800e264207cc00713f903de0038bc081e3001c59140ef800e2ee2075c00713c103a600389d481cf001c50340e5800e2d42070c00717d5037e0038a9e81bb001c53c40db800e24ea06cc0071339035600389b281a3001c4bb40cf800e26fa061c007138502f60038bc48167001c5f740a9800e2c12053c00715a502960038ae08147001c5164081800e255203dc007119901ce003890080e3001c4a2406d800e221a035c0071865015e00388a0809b001c46f402b800e243a008c02b01420042015c0030023001c0088b5701050046003805702da0134582889f048a26fc00882b904de24da008c00700ae05b42fd82b5009a2c1444f8245137e00441148937031a26c4337802b03fa01b477d80a31782121c2938beb0032104c23d4057800e3074002848519be2f02026c00705b6307415685d5137e227c025804d07b22f04267899b153e01cc240806d0642005a026c00705b630742fd85d500b201242a9404b800e24da024c007035230dc0414045800e2a0c4df403f800e3174516403d8c82005a01bc04d009100d62078016805f13340f28c64800f14940034023899a07746324021909e005a00ec0510159001e003801d02ee0112003c02f000e126c01080350046005a017c02f0d860084003849b0d2e04ac00a403588fa001a017c0070a2e3eea010c007093600140178517125e008428b802f118e00d43748f4d1e6900d600385171d0619b43f3402f800e126c0354021803a139466f8893000d007609b8007806e001a00ac2b106fe0d32003c517000e0054010801d011e247c43f88af03e2249c5eb82c101aa19f437e8ce11e1a0d1449589228043)) (q (ReplayFast.packedGroup 6 0x20c24380990a9a001a006c001014a007404c854d0231002e00080130009000e00080030042024a001c001010e020c28d80328003000c025801b001600d400d80150006007400b801101960adc0058019090e019c00082bd0196007c346800c803f18ac1b181cb0ace3d42006c2bd0e4e00aa005c0170022006400d80150006041c07c80a701fa0af415b800b0bfa00340ac88150d1a1c9c039400d857a003200bc0190036005400180170106007c01180f9014e03f423f82bd056e0014012800d90fa2db408d80b9017636a40064025857a056440a86fb0c06000404a80288047121c00fc0170106000c0838481000a00a404a8142802f006400d80150006005c083810d016a08dc01940178a56006400d80150006121c07c80a701fa00bc23f8d130236153c0138017166e049200dc01b003301d40018018803707ac001801b0012007415e8c49006500760528487014d006e00e8003804a000c00d802301ce007c0188082804700b40018025006e40fc7a6868d004600c623f8030806f000c01684c70a92062c0b2402d803602b2011c01b004a02cc03a84f901b1006e001801b0106141c011800080070094008800301960adc2a8801b00fa09140418005005a062c304402d8dda25f40144003802200940018115005a00dc06c80c301a2048c02281e3000a11fc0a28095000100de008852f007d00b602680db00da156406440258006009401b8001000600b201bc07b007202b2012c01b0106000c28d807a8007009400140338056121c0394031898e04d405f402f81e218ac346808912a500b6288807a804f153c2cd80eb087a0c22010c5fb0009005e1d38124801300240018017005a003c010854d0079007605180f88033121c078400f804e003c017814c801f184c66f8347004e19b4007802f003a13840018019008615ec1458dc5028e3afa00cc027005e00741f781170de20a34167810f00323af2007c027005e003c00e8f9b022e0ffc3368031001a0b9c14580f2801f19b4013801d1d8a009c01780310cda003c006801d059e0a34087857b0dc9003e013802f063a003a018c01d0cda0fca017c01d0cca038c013c66d0d0e017c00ec027019a0074013833b0209009e30980c5003a337c00e8051004e130c7b28aee804f0074013866d068e0c9c50780e500ba04e406b40279b6200760138613003a0d1c7a180c500821a1c05c8051081a00c42198a171de60c2c02984d7005e08fc2af8569006e060c7488e97006606ec44d40338abe0b6413a80b102ba2a7405440318b7e0a8c7aa85d700d20d44031402f994e014c0164027804e146c0148507019e011a013c4eb003b00741a380090c26031401380cd081a00bc34d830515de00c462f80ef007500c630980c500120334206802f0d360c14575802706ce047c23e80e50076024421a402f8c260314041840d005e039401881870122050a018c613018a03340288009005e16fc20680e501da009c05c8031063e3adc200811702423a4a018c31300a22bbc008808302520484658402f8012184c062813b004f0ad40288347035605b4378812f05be04b409f401f813a01c4148803f0a92015c02c808e802f00242a38002800f03f403980f90a5e029a001c003000e11fc00b40038012000c0c581650b3a00ca001c00919be002400185d5004e016402780170baa016401684c7024e103435d8301003d009e0048017002a009c24080f101f202f408580ff049200cc65d402799be00260138009018238fc0048003006200bc01640319c7e000c00486db062e00c432b8fca80630014004c0030092009401880270da238fc76284cd02da0ac46378e410012031c080807f01be04fc05b847101ea079c06940498baa0164013401f803e079c3cf81548063000c0188553002d00c624080f9002a020c2408011032611fc18d8106804b177c001854900910056001801501fa01b401280ad006200e657f81448063000c15880250186034408a806d00021b7403782b90072020200ac00300da009411f8055050e00c415880151d0a086c110808c80ab0924001802501a201b411b80ad0186015400885470902005a02ac2b1016a0ae4240812b02bd00d624380d8804b009401a89130106000c28d806c806b000c01285fb009203f42ea805902da1a94018c481025500960028003005a009400b83b500610096001802480630ac4095803518fa0ac409580310206312c6b74007805602cc00180d9056217541178007000216bc2ae800500b201d4538806f0572037401cc2490116086c0d740078056051400b800715fe047200bc12b0baa0ac403b804f007203ec1588003002e049425881350d4500e601c80e9024900e602785d5056201dc0018055002e12c409f803900b63c4c68c813100fd016e1588969026208746914055856203ea027c003005a0ac47478f13011a16747af403181ee04cc0924027800602b2012c47d01a9000e0188003043a04ac0128083042e1a54240851b00e5000e001802703b6027a013c031025602ac01382490542013c20580b300ea03742408463020e380c370404f81560094065803105420924120812b004e020c02786fd00aa0044707855508fe02cc03a8be901b9015637e80270982120402a8ce303160954334847f034e02cc2d880dc80ab02f403080f117d203fa027c0250196) (q (ReplayFast.packedGroup 1 0x121c2a480f88013001c00440038006001e050800080070024001800b0022001c000802b00da01ec019809900ca1534041400780020034297851b01b2) (ReplayFast.packedGroup 0 0x3c0028433001e001c001800100e2039c004803f0132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33596 : (runProg 6 (evenMask 217) (s33596,get4 s33596 0) p33596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h78 h84 h87 h90 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s33596 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4788 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1106,(R Z5375 u90 90),Z1106,Z1106⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5827 u127 127),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3318,Z7035,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z304 7),(R Z5067 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1430,Z5483,Z1430,Z1430⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6112,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3596,(R Z7485 u108 108),Z3596,Z3596⟩⟩,⟨⟨Z575,(R Z5146 u84 84),Z575,Z575⟩,⟨(R u1 Z1666 1),Z5579,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2661 u116 116),(R Z6386 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3886⟩,⟨⟨(R u65 Z851 65),Z5252,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5689,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6654,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4419 u127 127)⟩⟩,⟨⟨⟨Z35,Z4824,Z35,Z35⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5406 u90 90),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u46 Z2137 46),(R Z5852 u127 127),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z3382,(R Z7169 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5086 u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1490,(R Z5505 u127 127),Z1490,Z1490⟩,⟨(R u46 Z2458 46),Z6184,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3647,(R Z7646 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R Z621 u14 14),(R Z5173 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1741,Z5601,Z1741,Z1741⟩,⟨(R u52 Z2682 52),Z6460,(R u52 Z2682 52),(R u52 Z2682 52)⟩,(R Z4163 u84 84)⟩,⟨⟨(R Z915 u90 90),Z5285,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1914,Z5713,Z1914,Z1914⟩,⟨(R u121 Z2964 121),(R Z6754 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4539⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4851,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,Z5431,Z1235,Z1235⟩,⟨(R u107 Z2233 107),Z5980,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3469,(R Z7261 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z467 78),(R Z5105 u84 84),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1566,Z5527,Z1566,Z1566⟩,⟨(R u57 Z2512 57),Z6252,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3778,(R (R Z7765 u28 28) u108 108),Z3778,Z3778⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5198 u90 90),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1762,Z5634,Z1762,Z1762⟩,⟨Z2769,Z6516,Z2769,Z2769⟩,Z4235⟩,⟨⟨(R u52 Z980 52),(R Z5309 u127 127),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1953,Z5748,Z1953,Z1953⟩,⟨Z3071,(R Z6829 u28 28),Z3071,Z3071⟩,Z4675⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4883,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R Z1363 u28 28),Z5452,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z6040,Z2295,Z2295⟩,⟨Z3534,Z7387,Z3534,Z3534⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z5126 u84 84) u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1638,Z5549,Z1638,Z1638⟩,⟨Z2605,Z6324,Z2605,Z2605⟩,Z3837⟩,⟨⟨(R Z780 u14 14),Z5228,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1822,Z5659,Z1822,Z1822⟩,⟨Z2837,(R Z6588 u108 108),Z2837,Z2837⟩,Z4319⟩,⟨⟨Z1058,(R Z5350 u90 90),Z1058,Z1058⟩,⟨(R u7 Z1987 7),Z5777,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3203 126),(R Z6942 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4758 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4793 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1121,(R (R Z5381 u90 90) u127 127),Z1121,Z1121⟩,⟨Z2083,Z5833,Z2083,Z2083⟩,⟨Z3331,Z7044,Z3331,Z3331⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5072 u84 84) u127 127),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R Z1443 u90 90),Z5488,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2401,Z6128,Z2401,Z2401⟩,⟨Z3613,Z7498,Z3613,Z3613⟩⟩,⟨⟨Z583,(R Z5151 u84 84),Z583,Z583⟩,⟨(R u65 Z1694 65),(R Z5586 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2668 52),(R Z6412 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3999⟩,⟨⟨Z859,(R Z5257 u127 127),Z859,Z859⟩,⟨(R (R Z1869 u108 108) u116 116),Z5694,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2952 121),Z6672,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4439⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4836,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1182,(R Z5413 u90 90),Z1182,Z1182⟩,⟨Z2151,Z5858,Z2151,Z2151⟩,⟨Z3388,Z7201,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z415 65),(R Z5091 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1498,Z5511,Z1498,Z1498⟩,⟨(R u46 Z2465 46),Z6200,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3670,(R Z7674 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R u78 Z632 78),(R Z5178 u84 84),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1749,Z5611,Z1749,Z1749⟩,⟨(R u52 Z2686 52),Z6476,(R u52 Z2686 52),(R u52 Z2686 52)⟩,(R Z4175 u84 84)⟩,⟨⟨(R Z938 u23 23),Z5290,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R (R Z1921 u69 69) u103 103),Z5726,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z3018,(R Z6783 u28 28),Z3018,Z3018⟩,Z4571⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4857,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1274 121),Z5436,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z5992 u28 28),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3500,Z7295,Z3500,Z3500⟩⟩,⟨⟨(R u78 Z479 78),(R Z5110 u84 84),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u87 Z1581 87),Z5532,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u121 Z2541 121),Z6268,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3803,(R Z7845 u108 108),Z3803,Z3803⟩⟩,⟨⟨(R u7 Z713 7),Z5212,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1787 u43 43),Z5641,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u126 Z2806 126),Z6532,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4255 u90 90)⟩,⟨⟨(R u52 Z989 52),(R Z5320 u90 90),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1960,Z5762,Z1960,Z1960⟩,⟨(R Z3119 u116 116),(R Z6847 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4695⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4890,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1372,Z5457,Z1372,Z1372⟩,⟨(R u46 Z2300 46),Z6056,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3563,Z7398,Z3563,Z3563⟩⟩,⟨⟨Z547,(R Z5131 u84 84),Z547,Z547⟩,⟨Z1644,Z5561,Z1644,Z1644⟩,⟨Z2611,Z6340,Z2611,Z2611⟩,Z3859⟩,⟨⟨(R u78 Z796 78),(R Z5234 u127 127),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u52 Z1828 52),Z5665,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),Z6608,(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩,Z4347⟩,⟨⟨(R Z1074 u69 69),(R Z5357 u90 90),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1995 7),(R Z5782 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6978 u108 108),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,(R Z4763 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4801,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,(R Z5395 u90 90),Z1128,Z1128⟩,⟨(R u121 Z2117 121),Z5839,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3351,Z7115,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5076 u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1447,(R Z5493 u127 127),Z1447,Z1447⟩,⟨Z2425,Z6148,Z2425,Z2425⟩,⟨Z3617,Z7521,Z3617,Z3617⟩⟩,⟨⟨Z593,(R (R Z5156 u84 84) u127 127),Z593,Z593⟩,⟨(R u65 Z1704 65),Z5591,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 (R u52 Z2673 52) 56),Z6428,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,(R Z4121 u84 84)⟩,⟨⟨Z879,Z5266,Z879,Z879⟩,⟨Z1879,(R Z5701 u127 127),Z1879,Z1879⟩,⟨(R u121 Z2956 121),Z6688,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4453⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4841,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1196,Z5420,Z1196,Z1196⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z5868 u127 127),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3424,Z7240,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z424 65),(R Z5096 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5517,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2490,Z6216,Z2490,Z2490⟩,⟨Z3715,Z7704,Z3715,Z3715⟩⟩,⟨⟨(R u78 Z680 78),(R Z5183 u84 84),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1753,(R Z5616 u127 127),Z1753,Z1753⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6494 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4195⟩,⟨⟨Z958,Z5294,Z958,Z958⟩,⟨Z1925,(R Z5731 u127 127),Z1925,Z1925⟩,⟨(R u57 Z3031 57),Z6795,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4643⟩⟩,⟨⟨⟨Z162,Z4864,Z162,Z162⟩,⟨(R u121 Z1280 121),Z5441,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2255,Z6008,Z2255,Z2255⟩,⟨Z3519,Z7334,Z3519,Z3519⟩⟩,⟨⟨Z493,(R Z5115 u84 84),Z493,Z493⟩,⟨Z1606,Z5538,Z1606,Z1606⟩,⟨(R u121 Z2548 121),Z6284,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3823⟩,⟨⟨(R u7 Z720 7),Z5217,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1793 107),Z5648,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u126 Z2818 126),(R Z6550 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4275 u90 90)⟩,⟨⟨(R Z1044 u23 23),(R Z5333 u90 90),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z1971 u110 110),(R Z5767 u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6905,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4900 u127 127),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1388,Z5465,Z1388,Z1388⟩,⟨Z2336,Z6080,Z2336,Z2336⟩,⟨Z3570,Z7443,Z3570,Z3570⟩⟩,⟨⟨Z553,(R Z5136 u84 84),Z553,Z553⟩,⟨Z1651,Z5566,Z1651,Z1651⟩,⟨(R u52 Z2620 52),Z6358,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3866⟩,⟨⟨(R (R Z809 u72 72) u79 79),Z5240,(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨(R u52 Z1835 52),(R Z5671 u127 127),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u56 (R u52 Z2897 52) 56),Z6628,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩,Z4369⟩,⟨⟨Z1082,(R (R Z5362 u90 90) u127 127),Z1082,Z1082⟩,⟨Z2031,Z5817,Z2031,Z2031⟩,⟨(R (R Z3233 u61 61) u64 64),Z6989,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4768 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4814,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5401 u90 90),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5845,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3372,(R Z7159 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5081 u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5498 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6168,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3635,Z7637,Z3635,Z3635⟩⟩,⟨⟨(R Z597 u108 108),(R Z5168 u84 84),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1729,Z5596,Z1729,Z1729⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6440,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,(R Z4135 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5272,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1897,Z5709,Z1897,Z1897⟩,⟨(R u121 Z2960 121),Z6717,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4845,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u56 Z1202 56),Z5425,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u107 Z2226 107),Z5964,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3443,Z7247,Z3443,Z3443⟩⟩,⟨⟨Z440,(R (R Z5101 u84 84) u127 127),Z440,Z440⟩,⟨Z1553,Z5522,Z1553,Z1553⟩,⟨(R (R Z2503 u108 108) u110 110),Z6236,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3755,(R Z7729 u108 108),Z3755,Z3755⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5189 u84 84) u127 127),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1757,Z5630,Z1757,Z1757⟩,⟨Z2758,Z6506,Z2758,Z2758⟩,Z4211⟩,⟨⟨Z973,Z5301,Z973,Z973⟩,⟨Z1937,Z5736,Z1937,Z1937⟩,⟨(R u121 Z3048 121),(R Z6808 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4655⟩⟩,⟨⟨⟨Z182,Z4878,Z182,Z182⟩,⟨(R (R Z1312 u28 28) u58 58),Z5447,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2259,Z6020,Z2259,Z2259⟩,⟨Z3527,(R Z7343 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R Z518 u43 43),(R Z5121 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5544,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2560,Z6308,Z2560,Z2560⟩,Z3830⟩,⟨⟨Z758,Z5223,Z758,Z758⟩,⟨Z1818,Z5655,Z1818,Z1818⟩,⟨(R u56 Z2827 56),Z6572,(R u56 Z2827 56),(R u56 Z2827 56)⟩,(R Z4307 u90 90)⟩,⟨⟨(R u87 Z1050 87),(R Z5342 u90 90),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨(R Z1976 u110 110),Z5772,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z3197 126),Z6926,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4754 u84 84)⟩⟩,⟨⟨⟨(R u78 Z291 78),(R Z5061 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1392,Z5471,Z1392,Z1392⟩,⟨(R Z2345 u110 110),Z6092,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3589,Z7455,Z3589,Z3589⟩⟩,⟨⟨Z561,(R Z5141 u84 84),Z561,Z561⟩,⟨Z1656,(R Z5571 u127 127),Z1656,Z1656⟩,⟨Z2652,Z6370,Z2652,Z2652⟩,Z3881⟩,⟨⟨(R u65 Z840 65),Z5247,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1845,Z5685,Z1845,Z1845⟩,⟨(R u57 Z2941 57),(R Z6638 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4399⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5367 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u56 Z2047 56),(R Z5822 u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3303 126),Z7004,(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4789 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1108,(R Z5376 u90 90),Z1108,Z1108⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5828,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3322,Z7038,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z308 7),(R Z5068 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1439,Z5484,Z1439,Z1439⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6116,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3608,Z7490,Z3608,Z3608⟩⟩,⟨⟨Z577,(R (R Z5147 u84 84) u127 127),Z577,Z577⟩,⟨(R u1 Z1672 1),(R Z5580 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2663 u116 116),Z6400,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z3979 u84 84)⟩,⟨⟨(R u65 Z853 65),Z5253,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1866 u108 108),Z5691,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2949 121),Z6656,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4427⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4826,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5407 u90 90) u127 127),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u46 Z2141 46),Z5853,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3384,Z7176,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z392 1),(R Z5088 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1495,(R Z5508 u127 127),Z1495,Z1495⟩,⟨Z2459,Z6188,Z2459,Z2459⟩,⟨Z3649,(R Z7649 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R Z623 u14 14),(R Z5174 u84 84),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1743,Z5606,Z1743,Z1743⟩,⟨(R u56 (R u52 Z2683 52) 56),Z6464,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,(R Z4167 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5286,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1918 u103 103),Z5715,(R Z1918 u103 103),(R Z1918 u103 103)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6755,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4547⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4852,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1239 57),Z5432,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u107 Z2236 107) u108 108),Z5984,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3471,Z7264,Z3471,Z3471⟩⟩,⟨⟨Z470,(R Z5107 u84 84),Z470,Z470⟩,⟨(R Z1574 u23 23),Z5528,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u57 Z2518 57),(R Z6256 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3780,(R Z7787 u108 108),Z3780,Z3780⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5201 u90 90),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1763,Z5636,Z1763,Z1763⟩,⟨Z2770,(R Z6520 u108 108),Z2770,Z2770⟩,Z4239⟩,⟨⟨Z982,(R Z5312 u127 127),Z982,Z982⟩,⟨Z1954,(R Z5749 u127 127),Z1954,Z1954⟩,⟨(R u52 Z3079 52),(R Z6839 u28 28),(R u52 Z3079 52),(R u52 Z3079 52)⟩,Z4679⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),Z4885,(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,⟨(R Z1364 u28 28),(R Z5453 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2296 46),Z6044,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3545,Z7389,Z3545,Z3545⟩⟩,⟨⟨(R u107 Z535 107),(R Z5127 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1639,(R Z5550 u127 127),Z1639,Z1639⟩,⟨(R Z2607 u116 116),Z6328,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3841⟩,⟨⟨(R Z781 u14 14),Z5229,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1823,Z5661,Z1823,Z1823⟩,⟨Z2839,Z6592,Z2839,Z2839⟩,Z4331⟩,⟨⟨(R u87 Z1060 87),(R Z5352 u90 90),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R u7 Z1990 7),(R Z5778 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3204 126),Z6953,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4760 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4794 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1124,(R Z5390 u90 90),Z1124,Z1124⟩,⟨(R u57 Z2089 57),(R Z5834 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3333,Z7052,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5073 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5489,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2404,(R Z6132 u28 28),Z2404,Z2404⟩,⟨Z3614,(R Z7508 u108 108),Z3614,Z3614⟩⟩,⟨⟨Z584,(R Z5152 u84 84),Z584,Z584⟩,⟨(R u65 Z1695 65),Z5587,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2670 52),Z6416,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z4031⟩,⟨⟨Z864,Z5258,Z864,Z864⟩,⟨(R (R Z1870 u108 108) u116 116),Z5696,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z2953 121),(R Z6676 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4443⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4837 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1193,(R (R Z5414 u90 90) u127 127),Z1193,Z1193⟩,⟨(R u46 Z2154 46),(R Z5859 u127 127),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3412,Z7203,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z418 65),(R Z5092 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1499,Z5513,Z1499,Z1499⟩,⟨(R u46 Z2467 46),Z6204,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3671,(R Z7691 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u78 Z635 78),(R Z5179 u84 84),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1750,Z5612,Z1750,Z1750⟩,⟨Z2719,(R Z6480 u108 108),Z2719,Z2719⟩,(R Z4183 u84 84)⟩,⟨⟨(R Z940 u23 23),(R Z5291 u127 127),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1922 u69 69),Z5727,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z3019 57),Z6784,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4583⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4860,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1276 121),Z5437,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2241 107),Z5996,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3501,Z7314,Z3501,Z3501⟩⟩,⟨⟨Z481,(R Z5111 u84 84),Z481,Z481⟩,⟨(R u87 Z1584 87),Z5534,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u121 Z2542 121),Z6272,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3805,Z7847,Z3805,Z3805⟩⟩,⟨⟨(R u7 Z714 7),Z5214,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R Z5642 u127 127),Z1788,Z1788⟩,⟨(R u126 Z2807 126),(R Z6536 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4259 u90 90)⟩,⟨⟨Z1023,(R Z5323 u90 90),Z1023,Z1023⟩,⟨Z1962,Z5763,Z1962,Z1962⟩,⟨(R Z3120 u108 108),(R Z6852 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4703⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4892,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1373,Z5459,Z1373,Z1373⟩,⟨(R u46 Z2304 46),Z6060,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3564,Z7431,Z3564,Z3564⟩⟩,⟨⟨Z548,(R Z5132 u84 84),Z548,Z548⟩,⟨Z1646,Z5562,Z1646,Z1646⟩,⟨(R Z2612 u116 116),Z6348,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3860⟩,⟨⟨(R u78 Z797 78),Z5235,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1831,Z5666,Z1831,Z1831⟩,⟨(R u56 (R u52 Z2884 52) 56),Z6612,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩,Z4353⟩,⟨⟨Z1076,(R Z5358 u90 90),Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z5784,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3230,Z6979,Z3230,Z3230⟩,(R Z4764 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4805,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5396 u90 90) u127 127),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u121 Z2119 121),Z5841,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3352,(R Z7128 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5077 u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1461,Z5494,Z1461,Z1461⟩,⟨(R Z2426 u43 43),Z6152,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3619,(R Z7526 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z594 u108 108),(R Z5165 u84 84),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1712,Z5592,Z1712,Z1712⟩,⟨(R u52 Z2674 52),Z6432,(R u52 Z2674 52),(R u52 Z2674 52)⟩,(R Z4123 u84 84)⟩,⟨⟨Z882,Z5269,Z882,Z882⟩,⟨Z1885,Z5703,Z1885,Z1885⟩,⟨(R u121 Z2957 121),(R Z6692 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4455⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4842,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u56 Z1197 56),Z5421,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z5871 u127 127),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3425,Z7241,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z430 65),(R Z5097 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1541 126),Z5519,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2500,(R Z6220 u108 108),Z2500,Z2500⟩,⟨Z3741,Z7722,Z3741,Z3741⟩⟩,⟨⟨(R u78 Z681 78),(R Z5185 u84 84),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1754,Z5625,Z1754,Z1754⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6496 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4197⟩,⟨⟨(R u87 Z961 87),Z5296,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u46 Z1926 46),Z5732,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z3033 57),Z6801,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4645 u127 127)⟩⟩,⟨⟨⟨Z163,Z4866,Z163,Z163⟩,⟨(R Z1282 u90 90),Z5443,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2256,Z6010,Z2256,Z2256⟩,⟨Z3521,Z7337,Z3521,Z3521⟩⟩,⟨⟨Z514,(R Z5117 u84 84),Z514,Z514⟩,⟨Z1614,Z5540,Z1614,Z1614⟩,⟨(R u121 Z2550 121),Z6292,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3826⟩,⟨⟨(R u7 Z722 7),Z5218,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1799 107),(R Z5649 u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2821 u120 120),(R Z6552 u28 28),(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R Z4283 u90 90)⟩,⟨⟨(R Z1046 u23 23),(R Z5336 u90 90),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z1972 u110 110),Z5768,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6906,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4751 u84 84)⟩⟩,⟨⟨⟨Z270,(R Z4903 u127 127),Z270,Z270⟩,⟨Z1389,Z5466,Z1389,Z1389⟩,⟨Z2339,Z6082,Z2339,Z2339⟩,⟨Z3572,(R Z7444 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z555,(R (R Z5137 u84 84) u127 127),Z555,Z555⟩,⟨Z1652,Z5567,Z1652,Z1652⟩,⟨(R u52 Z2623 52),Z6360,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3868⟩,⟨⟨Z811,Z5241,Z811,Z811⟩,⟨Z1836,Z5680,Z1836,Z1836⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6632,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,Z4371⟩,⟨⟨Z1088,(R Z5363 u90 90),Z1088,Z1088⟩,⟨(R u56 Z2036 56),Z5818,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6995 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4818,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5402 u90 90) u127 127),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u121 Z2126 121),(R Z5846 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,(R Z7163 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5082 u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5501,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2454,Z6172,Z2454,Z2454⟩,⟨Z3642,(R Z7639 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z599,(R Z5170 u84 84),Z599,Z599⟩,⟨Z1734,(R Z5597 u127 127),Z1734,Z1734⟩,⟨(R u56 (R u52 Z2679 52) 56),Z6448,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,(R Z4139 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5273,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1902,Z5710,Z1902,Z1902⟩,⟨(R u121 Z2961 121),Z6719,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4507⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4847,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1203 u23 23),Z5427,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u107 Z2228 107),Z5968,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3445,(R Z7248 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z456,(R Z5102 u84 84),Z456,Z456⟩,⟨Z1554,Z5524,Z1554,Z1554⟩,⟨(R Z2504 u110 110),Z6240,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3756,(R Z7735 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z5192 u84 84) u127 127),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1758,(R Z5631 u127 127),Z1758,Z1758⟩,⟨Z2764,Z6508,Z2764,Z2764⟩,Z4223⟩,⟨⟨(R u52 Z974 52),(R Z5302 u127 127),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u46 Z1939 46),(R Z5737 u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6813,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4659⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),Z4879,(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5448,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2260,Z6028,Z2260,Z2260⟩,⟨Z3528,Z7348,Z3528,Z3528⟩⟩,⟨⟨(R Z519 u43 43),(R Z5122 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5545,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6312 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3832⟩,⟨⟨Z775,Z5224,Z775,Z775⟩,⟨Z1819,Z5656,Z1819,Z1819⟩,⟨(R u56 Z2828 56),Z6576,(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R (R Z4311 u90 90) u127 127)⟩,⟨⟨(R u87 Z1051 87),(R Z5345 u90 90),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u7 Z1981 7),(R Z5773 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3199 126),Z6929,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4755 u84 84)⟩⟩,⟨⟨⟨Z292,(R Z5063 u84 84),Z292,Z292⟩,⟨Z1393,(R Z5472 u127 127),Z1393,Z1393⟩,⟨(R Z2346 u110 110),Z6100,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3591,(R Z7457 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z564,(R Z5142 u84 84),Z564,Z564⟩,⟨Z1658,Z5575,Z1658,Z1658⟩,⟨Z2656,Z6376,Z2656,Z2656⟩,Z3882⟩,⟨⟨(R u65 Z843 65),Z5248,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1848,(R Z5686 u127 127),Z1848,Z1848⟩,⟨(R u57 Z2945 57),(R Z6640 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4403⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5369 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2052,Z5823,Z2052,Z2052⟩,⟨(R u126 Z3306 126),Z7028,(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4791 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1114,(R Z5378 u90 90),Z1114,Z1114⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5830,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z3324,Z7042,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z311 7),(R Z5069 u84 84),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5486,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6120,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3609,(R Z7491 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z578,(R Z5149 u84 84),Z578,Z578⟩,⟨(R u65 Z1689 65),Z5582,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z6404,Z2665,Z2665⟩,Z3983⟩,⟨⟨(R u65 Z854 65),Z5254,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1867 u116 116),(R Z5692 u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2950 121),(R Z6660 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4431⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5408 u90 90),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u46 Z2147 46),Z5855,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3385,(R Z7192 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z398 1),(R Z5089 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1496,Z5509,Z1496,Z1496⟩,⟨Z2461,Z6192,Z2461,Z2461⟩,⟨Z3663,Z7654,Z3663,Z3663⟩⟩,⟨⟨Z625,(R Z5176 u84 84),Z625,Z625⟩,⟨Z1744,Z5609,Z1744,Z1744⟩,⟨(R u56 (R u52 Z2684 52) 56),Z6468,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,(R Z4171 u84 84)⟩,⟨⟨Z917,Z5287,Z917,Z917⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5716 u127 127),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6779,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4551 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4853,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1242 57),Z5433,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u107 Z2237 107) u108 108),Z5986,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3472,Z7271,Z3472,Z3472⟩⟩,⟨⟨(R u78 Z473 78),(R Z5108 u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1577 u23 23),Z5530,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u121 Z2535 121),Z6260,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3783,Z7811,Z3783,Z3783⟩⟩,⟨⟨(R u7 Z707 7),(R Z5206 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,(R Z5637 u127 127),Z1765,Z1765⟩,⟨Z2771,Z6524,Z2771,Z2771⟩,Z4247⟩,⟨⟨(R u52 Z983 52),(R Z5315 u90 90),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1956,(R Z5752 u127 127),Z1956,Z1956⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6843 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4687⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4887,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1369,Z5454,Z1369,Z1369⟩,⟨(R u46 Z2297 46),Z6048,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3546,Z7391,Z3546,Z3546⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5128 u84 84),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1642,Z5559,Z1642,Z1642⟩,⟨(R Z2608 u116 116),Z6332,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3854⟩,⟨⟨(R Z782 u14 14),Z5231,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1825,(R Z5662 u127 127),Z1825,Z1825⟩,⟨Z2842,Z6600,Z2842,Z2842⟩,Z4339⟩,⟨⟨(R u87 Z1064 87),(R Z5355 u90 90),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u7 Z1992 7),Z5779,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3206 126),(R Z6955 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4761 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4795 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1126,(R Z5391 u90 90),Z1126,Z1126⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5837 u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3335,(R Z7078 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5074 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1445 u84 84),Z5490,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2415,Z6136,Z2415,Z2415⟩,⟨Z3615,(R Z7512 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z586,(R Z5153 u84 84),Z586,Z586⟩,⟨(R u65 Z1698 65),Z5588,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6420,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,Z4041⟩,⟨⟨Z875,Z5260,Z875,Z875⟩,⟨Z1871,(R Z5697 u127 127),Z1871,Z1871⟩,⟨(R u121 Z2954 121),Z6680,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4447⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4838,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1194,(R (R Z5417 u90 90) u127 127),Z1194,Z1194⟩,⟨(R Z2160 u58 58),(R Z5862 u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3415,Z7204,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z421 65),(R Z5094 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1530 126),Z5514,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2472,Z6208,Z2472,Z2472⟩,⟨Z3689,(R Z7696 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5181 u84 84),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1751,Z5613,Z1751,Z1751⟩,⟨Z2735,Z6484,Z2735,Z2735⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨(R Z942 u23 23),Z5292,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5728,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u57 Z3022 57),Z6793,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4627⟩⟩,⟨⟨⟨Z141,Z4861,Z141,Z141⟩,⟨(R u121 Z1277 121),Z5438,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2253,Z6000,Z2253,Z2253⟩,⟨Z3503,Z7320,Z3503,Z3503⟩⟩,⟨⟨(R u78 Z484 78),(R Z5113 u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u87 Z1590 87),Z5535,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u121 Z2544 121),Z6276,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3806⟩,⟨⟨(R u7 Z716 7),Z5215,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1790 u43 43),Z5645,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 Z2815 126),(R Z6544 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4263 u90 90)⟩,⟨⟨Z1032,(R Z5325 u90 90),Z1032,Z1032⟩,⟨Z1963,Z5764,Z1963,Z1963⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6874 u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨Z247,Z4896,Z247,Z247⟩,⟨Z1375,Z5462,Z1375,Z1375⟩,⟨Z2310,Z6068,Z2310,Z2310⟩,⟨Z3566,Z7439,Z3566,Z3566⟩⟩,⟨⟨Z550,(R Z5133 u84 84),Z550,Z550⟩,⟨Z1649,Z5564,Z1649,Z1649⟩,⟨Z2613,Z6352,Z2613,Z2613⟩,Z3861⟩,⟨⟨(R u78 Z800 78),Z5237,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u52 Z1832 52),Z5668,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u56 (R u52 Z2885 52) 56),(R Z6616 u108 108),(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩,Z4363⟩,⟨⟨Z1077,(R Z5359 u90 90),Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R Z5785 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3231,Z6987,Z3231,Z3231⟩,(R Z4766 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4809,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5397 u90 90),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5842 u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3353,(R (R Z7133 u28 28) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5078 u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5495,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2427 u43 43),(R Z6156 u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3620,(R Z7578 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R Z595 u108 108),(R Z5166 u84 84),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1724,Z5593,Z1724,Z1724⟩,⟨(R u52 Z2675 52),(R Z6434 u108 108),(R u52 Z2675 52),(R u52 Z2675 52)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z897,Z5270,Z897,Z897⟩,⟨Z1888,(R Z5704 u127 127),Z1888,Z1888⟩,⟨(R u121 Z2958 121),(R Z6700 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4843,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1199,Z5423,Z1199,Z1199⟩,⟨(R Z2187 u110 110),Z5956,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3427,Z7243,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z431 65),(R Z5098 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5520 u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6224,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3752,(R Z7723 u108 108),Z3752,Z3752⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5186 u84 84) u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1755,Z5626,Z1755,Z1755⟩,⟨(R (R Z2744 u54 54) u61 61),Z6500,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4199⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5297 u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1928,Z5733,Z1928,Z1928⟩,⟨(R u121 Z3046 121),Z6803,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4647 u127 127)⟩⟩,⟨⟨⟨Z164,Z4876,Z164,Z164⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5444,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2257,Z6012,Z2257,Z2257⟩,⟨Z3522,Z7338,Z3522,Z3522⟩⟩,⟨⟨(R Z515 u43 43),(R Z5119 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5541 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),Z6300,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3827⟩,⟨⟨(R u7 Z723 7),Z5220,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1805 107),(R Z5652 u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2825,(R Z6560 u28 28),Z2825,Z2825⟩,(R Z4291 u90 90)⟩,⟨⟨(R Z1047 u23 23),(R Z5338 u90 90),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R Z1974 u110 110),Z5769,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6920,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4752 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z271 u14 14),(R Z5059 u84 84),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1390,Z5467,Z1390,Z1390⟩,⟨(R Z2342 u110 110),Z6084,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3574,(R Z7447 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z557,(R Z5138 u84 84),Z557,Z557⟩,⟨Z1654,Z5568,Z1654,Z1654⟩,⟨Z2632,(R Z6364 u28 28),Z2632,Z2632⟩,Z3875⟩,⟨⟨(R u1 Z814 1),Z5243,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1837 52),Z5681,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u57 Z2939 57),Z6634,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4379⟩,⟨⟨(R Z1097 u30 30),(R Z5365 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u56 Z2042 56),Z5819,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7000 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4820,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5403 u90 90),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u121 Z2128 121),Z5848,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,Z7166,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5083 u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1473 u61 61),(R Z5502 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u46 Z2455 46),Z6176,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3644,Z7642,Z3644,Z3644⟩⟩,⟨⟨Z615,(R (R Z5171 u84 84) u127 127),Z615,Z615⟩,⟨Z1736,Z5598,Z1736,Z1736⟩,⟨(R u52 Z2680 52),Z6452,(R u52 Z2680 52),(R u52 Z2680 52)⟩,(R Z4151 u84 84)⟩,⟨⟨(R Z913 u84 84),Z5275,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1903,Z5711,Z1903,Z1903⟩,⟨(R u121 Z2962 121),Z6720,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4531⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4848 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1210 87),Z5429,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u107 Z2230 107),Z5972,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3446,(R Z7252 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z461 u14 14),(R Z5103 u84 84),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1557,Z5525,Z1557,Z1557⟩,⟨(R (R Z2506 u108 108) u110 110),Z6244,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3757,(R (R Z7737 u28 28) u108 108),Z3757,Z3757⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5195 u90 90),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1760,Z5632,Z1760,Z1760⟩,⟨Z2766,Z6512,Z2766,Z2766⟩,Z4227⟩,⟨⟨Z976,Z5305,Z976,Z976⟩,⟨(R Z1947 u54 54),Z5741,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z3059 121),Z6815,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4667⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4881,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1341,Z5449,Z1341,Z1341⟩,⟨Z2261,Z6032,Z2261,Z2261⟩,⟨Z3530,Z7350,Z3530,Z3530⟩⟩,⟨⟨Z522,(R Z5123 u84 84),Z522,Z522⟩,⟨Z1633,Z5546,Z1633,Z1633⟩,⟨Z2592,Z6316,Z2592,Z2592⟩,Z3833⟩,⟨⟨Z777,Z5225,Z777,Z777⟩,⟨Z1820,Z5657,Z1820,Z1820⟩,⟨(R u56 Z2830 56),Z6580,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z4313⟩,⟨⟨(R u87 Z1053 87),(R Z5346 u90 90),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u7 Z1984 7),Z5774,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3200 126),Z6931,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4756 u84 84)⟩⟩,⟨⟨⟨(R u78 Z293 78),(R Z5065 u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1426,Z5481,Z1426,Z1426⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6104,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3593,(R Z7479 u108 108),Z3593,Z3593⟩⟩,⟨⟨Z573,(R Z5143 u84 84),Z573,Z573⟩,⟨Z1659,(R Z5576 u127 127),Z1659,Z1659⟩,⟨Z2658,Z6380,Z2658,Z2658⟩,Z3883⟩,⟨⟨(R u65 Z845 65),Z5250,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1851,Z5687,Z1851,Z1851⟩,⟨(R u57 Z2946 57),Z6644,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4407⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5371 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2067,Z5824,Z2067,Z2067⟩,⟨(R (R Z3315 u120 120) u127 127),Z7030,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,Z4782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4792 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1118,(R Z5380 u90 90),Z1118,Z1118⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5831 u127 127),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3326,(R Z7043 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z315 7),(R Z5071 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5487 u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6124,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3610,Z7496,Z3610,Z3610⟩⟩,⟨⟨Z580,(R Z5150 u84 84),Z580,Z580⟩,⟨(R u65 Z1692 65),(R Z5583 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6408,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,Z3995⟩,⟨⟨(R u65 Z856 65),Z5256,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5693,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2951 121),Z6664,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4437⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4834,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1177 87),(R Z5410 u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u46 Z2149 46),(R Z5856 u127 127),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3386,Z7193,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z404 1),(R Z5090 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1497,Z5510,Z1497,Z1497⟩,⟨Z2463,(R Z6196 u28 28),Z2463,Z2463⟩,⟨Z3665,Z7657,Z3665,Z3665⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z5177 u84 84) u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1746,Z5610,Z1746,Z1746⟩,⟨(R u56 (R u52 Z2685 52) 56),Z6472,(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩,(R Z4173 u84 84)⟩,⟨⟨Z926,Z5288,Z926,Z926⟩,⟨(R (R Z1920 u69 69) u103 103),Z5725,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6780,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4567⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1248 57),Z5435,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u107 Z2238 107) u108 108),Z5988,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3498,(R Z7289 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u78 Z477 78),(R Z5109 u84 84),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1580,(R Z5531 u127 127),Z1580,Z1580⟩,⟨(R u121 Z2538 121),Z6264,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3801,Z7836,Z3801,Z3801⟩⟩,⟨⟨(R u7 Z710 7),Z5210,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1771,Z5638,Z1771,Z1771⟩,⟨(R u126 Z2803 126),Z6530,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4251 u127 127)⟩,⟨⟨(R u52 Z986 52),(R Z5317 u90 90),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1957,Z5761,Z1957,Z1957⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z6844 u28 28) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4889,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1370,Z5456,Z1370,Z1370⟩,⟨(R u46 Z2299 46),Z6052,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3548,Z7396,Z3548,Z3548⟩⟩,⟨⟨Z546,(R Z5130 u84 84),Z546,Z546⟩,⟨Z1643,Z5560,Z1643,Z1643⟩,⟨(R Z2610 u116 116),(R Z6336 u108 108),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3858⟩,⟨⟨Z783,Z5233,Z783,Z783⟩,⟨Z1827,Z5664,Z1827,Z1827⟩,⟨(R u87 Z2864 87),Z6604,(R u87 Z2864 87),(R u87 Z2864 87)⟩,Z4343⟩,⟨⟨Z1067,(R Z5356 u90 90),Z1067,Z1067⟩,⟨(R u7 Z1993 7),Z5781,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3208 126),(R Z6972 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4762 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4797 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1127,(R Z5393 u90 90),Z1127,Z1127⟩,⟨(R u121 Z2115 121),Z5838,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3341,(R Z7114 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5075 u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5492,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2423 u43 43),Z6144,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3616,(R Z7518 u108 108),Z3616,Z3616⟩⟩,⟨⟨Z589,(R Z5155 u84 84),Z589,Z589⟩,⟨(R u65 Z1703 65),Z5590,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6424,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,Z4043⟩,⟨⟨Z877,Z5261,Z877,Z877⟩,⟨Z1873,Z5700,Z1873,Z1873⟩,⟨(R u121 Z2955 121),Z6686,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4451⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4839,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u56 Z1195 56),Z5419,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2171,Z5864,Z2171,Z2171⟩,⟨Z3422,Z7227,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z422 65),(R Z5095 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1535 126),Z5515,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2489,Z6212,Z2489,Z2489⟩,⟨Z3712,Z7699,Z3712,Z3712⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z5182 u84 84) u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1752,Z5615,Z1752,Z1752⟩,⟨(R (R Z2740 u54 54) u61 61),Z6492,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4191 u90 90)⟩,⟨⟨(R Z943 u23 23),Z5293,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1924,Z5730,Z1924,Z1924⟩,⟨(R u57 Z3029 57),Z6794,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4631⟩⟩,⟨⟨⟨Z158,Z4862,Z158,Z158⟩,⟨(R u121 Z1279 121),Z5439,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,Z6004,Z2254,Z2254⟩,⟨Z3505,(R Z7333 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z5114 u84 84) u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5536,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u121 Z2547 121),(R Z6280 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3809⟩,⟨⟨(R u7 Z719 7),Z5216,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1791 u43 43),(R Z5646 u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z2816 126),(R Z6548 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4271 u90 90)⟩,⟨⟨Z1041,(R Z5330 u90 90),Z1041,Z1041⟩,⟨Z1966,Z5766,Z1966,Z1966⟩,⟨(R (R Z3123 u108 108) u116 116),Z6903,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,Z4715⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4899,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1381,(R Z5463 u127 127),Z1381,Z1381⟩,⟨(R Z2321 u61 61),Z6076,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3568,(R Z7440 u108 108),Z3568,Z3568⟩⟩,⟨⟨Z551,(R Z5134 u84 84),Z551,Z551⟩,⟨Z1650,(R Z5565 u127 127),Z1650,Z1650⟩,⟨(R u52 Z2619 52),Z6356,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3864⟩,⟨⟨Z803,Z5239,Z803,Z803⟩,⟨Z1833,Z5670,Z1833,Z1833⟩,⟨(R u56 Z2888 56),Z6620,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4367 u127 127)⟩,⟨⟨Z1079,(R Z5361 u90 90),Z1079,Z1079⟩,⟨Z2030,(R Z5788 u127 127),Z2030,Z2030⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6988 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R Z4767 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4811,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5399 u90 90),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5843,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3357,(R Z7141 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5080 u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5497,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2428 107),Z6160,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3633,Z7587,Z3633,Z3633⟩⟩,⟨⟨(R Z596 u108 108),(R Z5167 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1726,Z5594,Z1726,Z1726⟩,⟨(R u56 (R u52 Z2677 52) 56),(R Z6436 u108 108),(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,(R Z4131 u84 84)⟩,⟨⟨Z909,Z5271,Z909,Z909⟩,⟨Z1893,(R Z5707 u127 127),Z1893,Z1893⟩,⟨(R u121 Z2959 121),Z6708,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4844,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u56 Z1200 56),Z5424,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2188 u108 108) u110 110),Z5960,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3428,(R Z7244 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z436,(R Z5100 u84 84),Z436,Z436⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5521,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6232,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3754,Z7724,Z3754,Z3754⟩⟩,⟨⟨(R u78 Z686 78),(R Z5188 u84 84),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1756,Z5628,Z1756,Z1756⟩,⟨Z2755,Z6504,Z2755,Z2755⟩,Z4203⟩,⟨⟨Z971,Z5298,Z971,Z971⟩,⟨Z1931,Z5734,Z1931,Z1931⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6807,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4651⟩⟩,⟨⟨⟨Z166,Z4877,Z166,Z166⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5446,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2258,(R Z6016 u108 108),Z2258,Z2258⟩,⟨Z3524,Z7340,Z3524,Z3524⟩⟩,⟨⟨(R Z517 u43 43),(R Z5120 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5543,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2556,Z6304,Z2556,Z2556⟩,Z3829⟩,⟨⟨(R u7 Z725 7),Z5222,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5653,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u56 Z2826 56),(R Z6568 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4295 u90 90)⟩,⟨⟨(R Z1049 u23 23),(R Z5340 u90 90),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R Z1975 u110 110),Z5770,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3195 126),Z6921,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4753 u84 84)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z5060 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1391,Z5469,Z1391,Z1391⟩,⟨(R Z2344 u110 110),(R Z6088 u108 108),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3575,(R (R Z7449 u28 28) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z559,(R Z5140 u84 84),Z559,Z559⟩,⟨Z1655,Z5570,Z1655,Z1655⟩,⟨Z2651,Z6368,Z2651,Z2651⟩,Z3880⟩,⟨⟨(R u1 Z823 1),Z5245,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1838 52),Z5682,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u57 Z2940 57),Z6636,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4391⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5366 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u56 Z2044 56),Z5821,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3302 126),Z7003,(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4776⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4822,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5404 u90 90),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2136,(R Z5849 u127 127),Z2136,Z2136⟩,⟨Z3376,(R Z7167 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z387,(R (R Z5084 u84 84) u90 90),Z387,Z387⟩,⟨Z1487,Z5504,Z1487,Z1487⟩,⟨(R u46 Z2456 46),Z6180,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3645,(R Z7643 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z620 u14 14),(R Z5172 u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1740,Z5600,Z1740,Z1740⟩,⟨(R u52 Z2681 52),(R Z6456 u28 28),(R u52 Z2681 52),(R u52 Z2681 52)⟩,(R Z4159 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5276 u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1905,Z5712,Z1905,Z1905⟩,⟨(R u121 Z2963 121),(R Z6738 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4535⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4849,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5430 u127 127),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u107 Z2232 107),Z5976,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3449,(R (R Z7253 u28 28) u108 108),Z3449,Z3449⟩⟩,⟨⟨(R Z462 u14 14),(R Z5104 u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1560,Z5526,Z1560,Z1560⟩,⟨Z2507,Z6248,Z2507,Z2507⟩,⟨Z3776,(R (R Z7759 u28 28) u108 108),Z3776,Z3776⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5196 u90 90),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1761,Z5633,Z1761,Z1761⟩,⟨Z2767,Z6514,Z2767,Z2767⟩,Z4231⟩,⟨⟨(R u52 Z977 52),Z5308,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1951,Z5745,Z1951,Z1951⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6818,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4882 u127 127),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1358,Z5450,Z1358,Z1358⟩,⟨Z2262,Z6036,Z2262,Z2262⟩,⟨Z3531,Z7364,Z3531,Z3531⟩⟩,⟨⟨(R u107 Z523 107),(R Z5125 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1637,Z5547,Z1637,Z1637⟩,⟨Z2596,Z6320,Z2596,Z2596⟩,Z3835⟩,⟨⟨(R Z779 u14 14),Z5227,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u52 Z1821 52),Z5658,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2836,Z6584,Z2836,Z2836⟩,Z4315⟩,⟨⟨Z1054,(R Z5348 u90 90),Z1054,Z1054⟩,⟨(R u7 Z1986 7),Z5775,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3201 126),Z6934,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4757 u84 84)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5066 u84 84),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1427,Z5482,Z1427,Z1427⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6108,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3594,Z7482,Z3594,Z3594⟩⟩,⟨⟨Z574,(R Z5144 u84 84),Z574,Z574⟩,⟨(R u1 Z1663 1),Z5577,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u116 116),Z6382,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3884⟩,⟨⟨(R u65 Z847 65),Z5251,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1857,Z5688,Z1857,Z1857⟩,⟨(R u57 Z2947 57),Z6652,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4415⟩,⟨⟨Z1103,(R Z5374 u90 90),Z1103,Z1103⟩,⟨(R (R Z2077 u103 103) u120 120),Z5826,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3317,(R Z7033 u108 108),Z3317,Z3317⟩,(R Z4787 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33596 ok33596)
