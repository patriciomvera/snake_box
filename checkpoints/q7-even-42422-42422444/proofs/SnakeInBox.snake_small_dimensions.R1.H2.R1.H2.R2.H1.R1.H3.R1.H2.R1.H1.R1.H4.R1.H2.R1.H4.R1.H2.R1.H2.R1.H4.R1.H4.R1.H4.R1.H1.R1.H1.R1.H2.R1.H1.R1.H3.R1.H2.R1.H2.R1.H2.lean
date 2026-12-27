import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s26018 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035940073541779532) (lf 90117) (lf 90117)) (node (lf 1941681) (lf 8855392024062220468288) (lf 1941681) (lf 1941681)) (node (lf 14430134467) (lf 7010456384819777716246) (lf 14430134467) (lf 14430134467)) (lf 9445818464107210014896)) (node (node (lf 1187857) (lf 7896125283639350624284) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 117661435084876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885013) (lf 999900283084193824) (lf 16711885013) (lf 16711885013)) (lf 1941725)) (node (node (lf 12416458901) (lf 1035944469373550632) (lf 12416458901) (lf 12416458901)) (node (lf 1153027620231119008) (lf 9150666047623862812768) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181492323) (lf 972881985465417790) (lf 7181492323) (lf 7181492323)) (lf 3211559)) (node (node (lf 12819112095) (lf 123157516910646) (lf 12819112095) (lf 12819112095)) (node (lf 57730333745161) (lf 7969660049559096819724) (lf 57730333745161) (lf 57730333745161)) (lf 136905372803303) (lf 3244399))) (node (node (node (lf 4630585349) (lf 14362001419) (lf 4630585349) (lf 4630585349)) (node (lf 16040468655) (lf 126456722931776) (lf 16040468655) (lf 16040468655)) (node (lf 990910679573217476) (lf 7969786155846221561878) (lf 990910679573217476) (lf 990910679573217476)) (lf 2023635)) (node (node (lf 1812111379) (lf 117658213859356) (lf 1812111379) (lf 1812111379)) (node (lf 94905178115550791936065562) (lf 9150666036628746534988) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 120960373571738) (lf 909828290939273254) (lf 120960373571738) (lf 120960373571738)) (lf 3350935)) (node (node (lf 32437539397651) (lf 15435874344) (lf 32437539397651) (lf 32437539397651)) (node (lf 15235375299) (lf 136354877866086) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 15973417070) (lf 61029942616103) (lf 61029942616103)) (lf 3522871)) (node (node (lf 123705863954589) (lf 900822186766958650) (lf 123705863954589) (lf 123705863954589)) (node (lf 12175202411205714526218) (lf 7453232280287582666764) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 131407411765419) (lf 3506553))) (node (node (node (lf 9740205138888510980100) (lf 16107044875) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953460881) (lf 8265105225299742343240) (lf 12953460881) (lf 12953460881)) (node (lf 119311441649815) (lf 122055857782806) (lf 119311441649815) (lf 119311441649815)) (lf 16712130791)) (node (node (lf 10537312403) (lf 1035927976698888232) (lf 10537312403) (lf 10537312403)) (node (lf 96111964126363120197550110) (lf 1080980466318475348) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832804045) (lf 7305703380186586021930) (lf 14832804045) (lf 14832804045)) (lf 3293453)) (node (node (lf 51129505521691) (lf 864791190724673590) (lf 51129505521691) (lf 51129505521691)) (node (lf 116561924391109) (lf 82472499068936) (lf 116561924391109) (lf 116561924391109)) (node (lf 127008828350631) (lf 118760409858116) (lf 127008828350631) (lf 127008828350631)) (lf 3162439)) (node (node (lf 30239724216359) (lf 963872581550260282) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249124504285601103884) (lf 108861046964236) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 1941739) (lf 954848891969896476))) (node (node (node (lf 139275) (lf 100066027552796) (lf 139275) (lf 139275)) (node (lf 1499191) (lf 8855491107652069310536) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 8560145018799807512602) (lf 66526426865737) (lf 66526426865737)) (lf 1153058410315186392)) (node (node (lf 12282224791) (lf 109957874253864) (lf 12282224791) (lf 12282224791)) (node (lf 1441187619047702576) (lf 1080981565830103126) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348640) (lf 7305766433879904206896) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3293463)) (node (node (lf 990879889489084556) (lf 8265096208204882935862) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127008023109831) (lf 1044936277747367944) (lf 127008023109831) (lf 127008023109831)) (lf 66528037642343) (lf 3318163)) (node (node (lf 1333122667527872550) (lf 8486403099391829803072) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 7449731143) (lf 93468420816916) (lf 7449731143) (lf 7449731143)) (lf 1080995317913796782) (lf 954863185621057590)))) (node (node (node (node (lf 155659) (lf 13691314252) (lf 155659) (lf 155659)) (node (lf 3288719403) (lf 8634040102376557953088) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 828750302432985110) (lf 1744981) (lf 1744981)) (lf 1153054011597586608)) (node (node (lf 2214731785) (lf 8633995046589074866204) (lf 2214731785) (lf 2214731785)) (node (lf 16711622839) (lf 8855446073854818779212) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 107762877497376) (lf 16711885001) (lf 16711885001)) (lf 17249018049)) (node (node (lf 14564139157) (lf 1080981565829988392) (lf 14564139157) (lf 14564139157)) (node (lf 4765294659) (lf 1080990361923141732) (lf 4765294659) (lf 4765294659)) (node (lf 128658297348290) (lf 13154844740) (lf 128658297348290) (lf 128658297348290)) (lf 3457321)) (node (node (lf 14966579355) (lf 12214632502) (lf 14966579355) (lf 14966579355)) (node (lf 128107668906183) (lf 6272586616372495335436) (lf 128107668906183) (lf 128107668906183)) (lf 136355549880550) (lf 3441009))) (node (node (node (lf 1105927) (lf 126452897726564) (lf 1105927) (lf 1105927)) (node (lf 12819226791) (lf 136352327729216) (lf 12819226791) (lf 12819226791)) (node (lf 990910679573102740) (lf 12349259798) (lf 990910679573102740) (lf 990910679573102740)) (lf 1728691)) (node (node (lf 12013707411) (lf 9150593952646429409308) (lf 12013707411) (lf 12013707411)) (node (lf 105015911211163) (lf 963886875201421396) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 1044936279760633894) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 102815008792731) (lf 16643981352) (lf 102815008792731) (lf 102815008792731)) (node (lf 55530505183301) (lf 136355548954736) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 1071978769453793374) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3506491)) (node (node (lf 12953329821) (lf 7896125300132025040954) (lf 12953329821) (lf 12953329821)) (node (lf 129206375243971) (lf 96766418878476) (lf 129206375243971) (lf 129206375243971)) (lf 1071986469458493610) (lf 3375485))) (node (node (node (lf 106507) (lf 918820090991149084) (lf 106507) (lf 106507)) (node (lf 1080969475564880016) (lf 117661166649416) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9076798002144061571222) (lf 6125039693076896153626) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577781943)) (node (node (lf 117108525670547) (lf 954865381221548072) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691372719) (lf 126458065109076) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690001999) (lf 1071957877793341482) (lf 53332690001999) (lf 53332690001999)) (lf 3260687)) (node (node (lf 33537319477261) (lf 7896107283534492270646) (lf 33537319477261) (lf 33537319477261)) (node (lf 56630687899719) (lf 828753600028393480) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 122059079008326) (lf 135805189808295) (lf 135805189808295)) (lf 3162443)) (node (node (lf 56628540203047) (lf 123157785346106) (lf 56628540203047) (lf 56628540203047)) (node (lf 130305886822541) (lf 6493929535256949604372) (lf 130305886822541) (lf 130305886822541)) (lf 1957999) (lf 1116978478555529244))) (node (node (node (lf 81605370723245044590002182) (lf 8633913981795782049820) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578662) (lf 131954818023496) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441764553) (lf 118757591285786) (lf 119311441764553) (lf 119311441764553)) (lf 1153058409375531192)) (node (node (lf 7896026205551422750854) (lf 13422362664) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115691389105) (lf 128657222615126) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345490649) (lf 8560172052492199690288) (lf 141302345490649) (lf 141302345490649)) (lf 3244315)) (node (node (lf 2214846491) (lf 8855392018564662329398) (lf 2214846491) (lf 2214846491)) (node (lf 8486466157489772093574) (lf 107761266884616) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 66527500754985) (lf 3514795)) (node (node (lf 10994736874783047434250) (lf 7822338327135587500096) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040714443) (lf 12349243412) (lf 16040714443) (lf 16040714443)) (lf 1974385) (lf 12214255627)))) (node (node (node (node (lf 548883) (lf 1117009264881107028) (lf 548883) (lf 548883)) (node (lf 3154468903) (lf 8634085138372831739968) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632900) (lf 828753600967917590) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 974931)) (node (node (lf 10805715085) (lf 954848889621086236) (lf 10805715085) (lf 10805715085)) (node (lf 1581241) (lf 1053954470105088076) (lf 1581241) (lf 1581241)) (node (lf 14832722075) (lf 118757993938976) (lf 14832722075) (lf 14832722075)) (lf 1157561459784024256)) (node (node (lf 14564139145) (lf 1117015860944044072) (lf 14564139145) (lf 14564139145)) (node (lf 13356277955) (lf 1117021358502264932) (lf 13356277955) (lf 13356277955)) (node (lf 59930430971973) (lf 999907981276201030) (lf 59930430971973) (lf 59930430971973)) (lf 3260715)) (node (node (lf 1318945) (lf 131953610063926) (lf 1318945) (lf 1318945)) (node (lf 128106595131529) (lf 84671790792716) (lf 128106595131529) (lf 128106595131529)) (lf 136355549880520) (lf 3391859))) (node (node (node (lf 581639) (lf 819211) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 112163608428616) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1071957876451164182) (lf 48934106488855) (lf 48934106488855)) (lf 958549)) (node (node (lf 12013756563) (lf 126454307012636) (lf 12013756563) (lf 12013756563)) (node (lf 102816283967642) (lf 117661971955796) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241755165) (lf 8560172046994641551398) (lf 6241755165) (lf 6241755165)) (lf 3227913)) (node (node (lf 12550643867) (lf 8264979114614571089974) (lf 12550643867) (lf 12550643867)) (node (lf 112713432342723) (lf 1507451) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108608643239) (lf 108864402407486) (lf 128108608643239) (lf 128108608643239)) (lf 3375425)) (node (node (lf 123708011454621) (lf 8633995063081749282874) (lf 123708011454621) (lf 123708011454621)) (node (lf 15772246211) (lf 972878683977744396) (lf 15772246211) (lf 15772246211)) (lf 7584194667) (lf 3473789))) (node (node (node (lf 1155085) (lf 6863008536317934354460) (lf 1155085) (lf 1155085)) (node (lf 1466515) (lf 9150593976835685220424) (lf 1466515) (lf 1466515)) (node (lf 53332287348821) (lf 7969714100451206758426) (lf 53332287348821) (lf 53332287348821)) (lf 1693419988264583272)) (node (node (lf 14295474325) (lf 12482723880) (lf 14295474325) (lf 14295474325)) (node (lf 864796144299327662) (lf 136353669906516) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123710025162959) (lf 127554758180906) (lf 123710025162959) (lf 123710025162959)) (lf 3195157)) (node (node (lf 88521223397517) (lf 109963377180726) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821735768159698950) (lf 93467615510536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076843046387410583718) (lf 130855440597066) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457357)) (node (node (lf 100067236438150) (lf 126456320278586) (lf 100067236438150) (lf 100067236438150)) (node (lf 1062970472097464460) (lf 7969687075554907602964) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 132507192090855) (lf 116557292929064))) (node (node (node (lf 1695889) (lf 9150449837458353291292) (lf 1695889) (lf 1695889)) (node (lf 105015642841255) (lf 954875277900152908) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272279) (lf 7305658338692754096160) (lf 15101272279) (lf 15101272279)) (lf 1007709)) (node (node (lf 14563860629) (lf 112156897542184) (lf 14563860629) (lf 14563860629)) (node (lf 141300197744817) (lf 1035951066443448416) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564942040) (lf 122057602613296) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3440925)) (node (node (lf 2080595991) (lf 963870382527004726) (lf 2080595991) (lf 2080595991)) (node (lf 57729259987013) (lf 118756383326216) (lf 57729259987013) (lf 57729259987013)) (lf 62129454227497) (lf 3457381)) (node (node (lf 129205167055019) (lf 8855355995265201438784) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998051014) (lf 108861583835156) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1657386792527921200) (lf 12482723851)))) (node (node (node (node (lf 1597587) (lf 1035945571099918422) (lf 1597587) (lf 1597587)) (node (lf 7449600047) (lf 1053947873035321408) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530437) (lf 8560054944608236683286) (lf 119311307530437) (lf 119311307530437)) (lf 811059)) (node (node (lf 11879587985) (lf 116558702215196) (lf 11879587985) (lf 11879587985)) (node (lf 1531963) (lf 126457528238156) (lf 1531963) (lf 1531963)) (node (lf 14161633435) (lf 828759099599880230) (lf 14161633435) (lf 14161633435)) (lf 3227907)) (node (node (lf 972878684649324680) (lf 136347495727144) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 13624729795) (lf 16643981412) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382426180) (lf 1044946176573243466) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3260721)) (node (node (lf 10625756950164884652048) (lf 8265006138411358617658) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1044945627757707400) (lf 7010483400919983849484) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 109412288176133265261609034) (lf 3408249))) (node (node (node (lf 1630343) (lf 15435874315) (lf 1630343) (lf 1630343)) (node (lf 11216124835161333678096) (lf 8486457146985404858440) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311441748119) (lf 107762206408726) (lf 119311441748119) (lf 119311441748119)) (lf 8121147447)) (node (node (lf 1243008891726479364) (lf 918834384642424872) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1564735) (lf 9150593983432754987092) (lf 1564735) (lf 1564735)) (node (lf 1810589) (lf 122056931524646) (lf 1810589) (lf 1810589)) (lf 3178765)) (node (node (lf 837756402579759250) (lf 7527136373262611120182) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 954875284611965122) (lf 15570264168) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 135805324288167) (lf 122058542137406) (lf 135805324288167) (lf 135805324288167)) (lf 3506497)) (node (node (lf 8265006124671624773776) (lf 8486457139288823463994) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 59928551710733) (lf 7453340366678639755276) (lf 59928551710733) (lf 59928551710733)) (lf 7584194637) (lf 9060024331))) (node (node (node (lf 10537279629) (lf 7896026204447548293148) (lf 10537279629) (lf 10537279629)) (node (lf 1515699) (lf 1117002666804543560) (lf 1515699) (lf 1515699)) (node (lf 66526963769431) (lf 882806692369694746) (lf 66526963769431) (lf 66526963769431)) (lf 136905775456473)) (node (node (lf 10256777044239291965446) (lf 1116998268757737512) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 860289795624386718) (lf 8855446079352376918102) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1843297) (lf 12349472816) (lf 1843297) (lf 1843297)) (lf 3162391)) (node (node (lf 121506840682637) (lf 918834386253217846) (lf 121506840682637) (lf 121506840682637)) (node (lf 127007486189767) (lf 891813890416492552) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243941) (lf 127558247841886) (lf 62129454243941) (lf 62129454243941)) (lf 3473749)) (node (node (lf 26940786663433) (lf 7822320312737077985344) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 87970862596116) (lf 5302214727) (lf 5302214727)) (lf 132507192058031) (lf 131950455947304))) (node (node (node (lf 1433759) (lf 900805694092541980) (lf 1433759) (lf 1433759)) (node (lf 7010591510958326464662) (lf 9150539935839179931724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493385) (lf 96767761055776) (lf 123709622493385) (lf 123709622493385)) (lf 761917)) (node (node (lf 12416376969) (lf 13690830888) (lf 12416376969) (lf 12416376969)) (node (lf 141300197695649) (lf 8634112177562782056544) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214430691488) (lf 882809992917844030) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3211553)) (node (node (lf 6375596055) (lf 8486511180285328752694) (lf 6375596055) (lf 6375596055)) (node (lf 57729259986953) (lf 8191327221019652587528) (lf 57729259986953) (lf 57729259986953)) (lf 66528037642313) (lf 3391851)) (node (node (lf 1400973) (lf 8265096213702441074752) (lf 1400973) (lf 1400973)) (node (lf 1745107) (lf 130851816718356) (lf 1745107) (lf 1745107)) (lf 141303419363505) (lf 1116998269764829248))))) (node (node (node (node (node (lf 155653) (lf 1053954470104891403) (lf 155653) (lf 155653)) (node (lf 1941645) (lf 9150539929242110165056) (lf 1941645) (lf 1941645)) (node (lf 14430134419) (lf 84672461881366) (lf 14430134419) (lf 14430134419)) (lf 1085498367919587504)) (node (node (lf 1140957193) (lf 8265060165114212745244) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 1008918473428697164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930377) (lf 1044936279357980704) (lf 136904298930377) (lf 136904298930377)) (lf 17181802716)) (node (node (lf 14563942549) (lf 1117009263874179112) (lf 14563942549) (lf 14563942549)) (node (lf 1153027620231053472) (lf 131956428636256) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15772475619) (lf 999903583229689918) (lf 15772475619) (lf 15772475619)) (lf 3260711)) (node (node (lf 14966595743) (lf 1035927976699265078) (lf 14966595743) (lf 14966595743)) (node (lf 119310502125765) (lf 6493929530858903093260) (lf 119310502125765) (lf 119310502125765)) (lf 132506789404873) (lf 3285391))) (node (node (node (lf 1409392645) (lf 1117015861950873696) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 128655746220096) (lf 11745452199) (lf 11745452199)) (node (lf 990910679573217428) (lf 8560081966206000955414) (lf 990910679573217428) (lf 990910679573217428)) (lf 2023603)) (node (node (lf 1812127763) (lf 1008892085149630492) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124557991190806554) (lf 131955086458956) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122059885199514) (lf 12349390886) (lf 122059885199514) (lf 122059885199514)) (lf 3449251)) (node (node (lf 85231410240267290920763402) (lf 15704342568) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8338874188302428700867) (lf 9150666053121420951658) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 999917876880851032) (lf 57731273252903) (lf 57731273252903)) (lf 3359035)) (node (node (lf 12953329823) (lf 9150485882748046737466) (lf 12953329823) (lf 12953329823)) (node (lf 13893214411) (lf 91268860657676) (lf 13893214411) (lf 13893214411)) (lf 129207851638955) (lf 3539321))) (node (node (node (lf 9740205152082650513412) (lf 16643981319) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16174817457) (lf 963880278131654728) (lf 16174817457) (lf 16174817457)) (node (lf 135804116066455) (lf 127553416003606) (lf 135804116066455) (lf 135804116066455)) (lf 16712130775)) (node (node (lf 1220755) (lf 1053942375476805672) (lf 1220755) (lf 1220755)) (node (lf 106115691405495) (lf 1117009263874310228) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832803997) (lf 855785095679164458) (lf 14832803997) (lf 14832803997)) (lf 3162383)) (node (node (lf 15944730714125) (lf 8486367065097252634678) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 84671522357256) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 127556503011396) (lf 135805726941383) (lf 135805726941383)) (lf 3227975)) (node (node (lf 56628540153895) (lf 117660227125306) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713566560397) (lf 7969903243938975268876) (lf 112713566560397) (lf 112713566560397)) (lf 16175177933) (lf 963856091224653852))) (node (node (node (lf 253969) (lf 7084387479601361141788) (lf 253969) (lf 253969)) (node (lf 30239992635415) (lf 9150639012831959007304) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 107762474844186) (lf 66526963769417) (lf 66526963769417)) (lf 1153058410315186360)) (node (node (lf 14429708439) (lf 1035937872303685672) (lf 14429708439) (lf 14429708439)) (node (lf 1441187619047702560) (lf 1117010363385938006) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1585320401323098144) (lf 104465416306736) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3326231)) (node (node (lf 990878240020267148) (lf 954863183272247350) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7896134315035445444742) (lf 1071957875511640072) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 62129454243913) (lf 3408225)) (node (node (lf 1333122667058085896) (lf 8633977051981774651456) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 7449862223) (lf 828759098391920660) (lf 7449862223) (lf 7449862223)) (lf 1080995317913600174) (lf 963870384875814966)))) (node (node (node (node (lf 286731) (lf 13690830859) (lf 286731) (lf 286731)) (node (lf 3288719399) (lf 8855401031261475225664) (lf 3288719399) (lf 3288719399)) (node (lf 51132995625029) (lf 7010483406417541988374) (lf 51132995625029) (lf 51132995625029)) (lf 958515)) (node (node (lf 3288473609) (lf 112160655638556) (lf 3288473609) (lf 3288473609)) (node (lf 12953526455) (lf 9150593979034708475980) (lf 12953526455) (lf 12953526455)) (node (lf 9150593986187843240136) (lf 8560172043696106668064) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 17248952545)) (node (node (lf 12416458889) (lf 14362001448) (lf 12416458889) (lf 12416458889)) (node (lf 5033746499) (lf 1117019159478976612) (lf 5033746499) (lf 5033746499)) (node (lf 59930430972003) (lf 1044942878038360132) (lf 59930430972003) (lf 59930430972003)) (lf 3162411)) (node (node (lf 12819095703) (lf 8855473083357955145782) (lf 12819095703) (lf 12819095703)) (node (lf 119310502125705) (lf 828747003226963980) (lf 119310502125705) (lf 119310502125705)) (lf 131957033582792) (lf 3457393))) (node (node (node (lf 73735) (lf 131950455947364) (lf 73735) (lf 73735)) (node (lf 16040452263) (lf 7822338331533634011208) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 972878684648833046) (lf 1761367) (lf 1761367)) (lf 135255098540210)) (node (node (lf 14161191059) (lf 123155772080156) (lf 14161191059) (lf 14161191059)) (node (lf 104466155454634) (lf 8634040113371674230868) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510321693) (lf 1071957877524906022) (lf 6510321693) (lf 6510321693)) (lf 3383707)) (node (node (lf 10671595675) (lf 7084387493895012302902) (lf 10671595675) (lf 10671595675)) (node (lf 55531042054213) (lf 747685507328426016) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214755541699262988326) (lf 1071984267011932264) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3522875)) (node (node (lf 15100813469) (lf 8265060181606887161914) (lf 15100813469) (lf 15100813469)) (node (lf 15772262603) (lf 855785093665898508) (lf 15772262603) (lf 15772262603)) (lf 1062978719843958954) (lf 3391869))) (node (node (node (lf 221195) (lf 1008892084880736284) (lf 221195) (lf 221195)) (node (lf 3959873587) (lf 1008916274405441608) (lf 3959873587) (lf 3959873587)) (node (lf 9076770979996205891734) (lf 828750302701420570) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16577650871)) (node (node (lf 1286293) (lf 963872580610506792) (lf 1286293) (lf 1286293)) (node (lf 105015911309487) (lf 128657088397396) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321431) (lf 104465013653546) (lf 15101321431) (lf 15101321431)) (lf 3293455)) (node (node (lf 85837127663781805736280084) (lf 8265042165009354391606) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98530627489893313900199942) (lf 7305658325498614562824) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 127556637229126) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260747)) (node (node (lf 88858040197222780681601030) (lf 1053944574500438074) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062970472097464516) (lf 82473304375316) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 62129856929895) (lf 10470088732))) (node (node (node (lf 1187975) (lf 9150422815860589019164) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578646) (lf 136352864600136) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564384981) (lf 127553684439066) (lf 14564384981) (lf 14564384981)) (lf 1007723)) (node (node (lf 10805764245) (lf 954875276826345512) (lf 10805764245) (lf 10805764245)) (node (lf 106115691389089) (lf 9150666042126304673878) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025179297) (lf 108863462883376) (lf 123710025179297) (lf 123710025179297)) (lf 3277083)) (node (node (lf 2214846487) (lf 9150539923744552026166) (lf 2214846487) (lf 2214846487)) (node (lf 8486466157489704943750) (lf 108860778528776) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 57731273269289) (lf 3375461)) (node (node (lf 12550791339) (lf 7896125303430559924288) (lf 12550791339) (lf 12550791339)) (node (lf 14966972615) (lf 104463537258516) (lf 14966972615) (lf 14966972615)) (lf 62129856913457) (lf 954865384644313146)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14228185172) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243499) (lf 9150593972437638709312) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632852) (lf 91269531746326) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1007715)) (node (node (lf 11879456909) (lf 8486457122796149047324) (lf 11879456909) (lf 11879456909)) (node (lf 16711688377) (lf 1080976068271964236) (lf 16711688377) (lf 16711688377)) (node (lf 14967005387) (lf 127554087092256) (lf 14967005387) (lf 14967005387)) (lf 3162371)) (node (node (lf 828750302433935496) (lf 15033172008) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 13624713411) (lf 15704342628) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 1044943977549987910) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309867)) (node (node (lf 53330676293661) (lf 136351656640566) (lf 53330676293661) (lf 53330676293661)) (node (lf 128107668906121) (lf 7969687071156861091852) (lf 128107668906121) (lf 128107668906121)) (lf 1925227) (lf 3506547))) (node (node (node (lf 1122439) (lf 1053968765702455398) (lf 1122439) (lf 1122439)) (node (lf 62126769446953) (lf 7896161336625625464904) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232641372183) (lf 7305766419586253045782) (lf 52232641372183) (lf 52232641372183)) (lf 2023543)) (node (node (lf 14161240211) (lf 128653330300956) (lf 14161240211) (lf 14161240211)) (node (lf 4362575931) (lf 1008922871475208276) (lf 4362575931) (lf 4362575931)) (node (lf 1843421) (lf 108862791794726) (lf 1843421) (lf 1843421)) (lf 3260681)) (node (node (lf 10671579283) (lf 837769592960401462) (lf 10671579283) (lf 10671579283)) (node (lf 117111478853827) (lf 127555697811560) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805726957799) (lf 8560181067388035842110) (lf 135805726957799) (lf 135805726957799)) (lf 3408193)) (node (node (lf 12953329809) (lf 112162668904506) (lf 12953329809) (lf 12953329809)) (node (lf 1053955576194228418) (lf 999900281742016524) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 7315742821) (lf 3506557))) (node (node (node (lf 9887580933094851559428) (lf 7084369465202851627036) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550856883) (lf 123158724870216) (lf 12550856883) (lf 12550856883)) (node (lf 48934106603593) (lf 93468823470106) (lf 48934106603593) (lf 48934106603593)) (lf 1693419988264583256)) (node (node (lf 1237015) (lf 954868679756480552) (lf 1237015) (lf 1237015)) (node (lf 864796144299327646) (lf 1008923970986836054) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14967038159) (lf 130853293113386) (lf 14967038159) (lf 14967038159)) (lf 3227925)) (node (node (lf 121506840682651) (lf 7822338321638029361206) (lf 121506840682651) (lf 121506840682651)) (node (lf 113812943986883) (lf 828759097586614280) (lf 113812943986883) (lf 113812943986883)) (node (lf 9076870068535266164902) (lf 122060286967896) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490125)) (node (node (lf 126455515504774) (lf 128655343566906) (lf 126455515504774) (lf 126455515504774)) (node (lf 8707854107422429315212) (lf 6125039689778361270292) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192090831) (lf 117656804573224))) (node (node (node (lf 1302663) (lf 105563585773596) (lf 1302663) (lf 1302663)) (node (lf 105015642841239) (lf 8486457149184428113996) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762043081) (lf 7453232291282698944544) (lf 136903762043081) (lf 136903762043081)) (lf 1007677)) (node (node (lf 10805764233) (lf 1035940071326973992) (lf 10805764233) (lf 10805764233)) (node (lf 141300197744801) (lf 1053965465221365856) (lf 141300197744801) (lf 141300197744801)) (node (lf 1013431976714764448) (lf 127555160834096) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490077)) (node (node (lf 4228112411) (lf 8855401025763917086774) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 122054918258696) (lf 40136939708425) (lf 40136939708425)) (lf 66527500738633) (lf 3506533)) (node (node (lf 128655344124075) (lf 9150503900445091135552) (lf 128655344124075) (lf 128655344124075)) (node (lf 1728595) (lf 111060607123476) (lf 1728595) (lf 1728595)) (lf 132507192107241) (lf 963875882433953856)))) (node (node (node (node (lf 13020315782) (lf 1080981567373705302) (lf 13020315782) (lf 13020315782)) (node (lf 11879702699) (lf 1080969471202197568) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237829) (lf 828759098526138390) (lf 121510599237829) (lf 121510599237829)) (lf 679987)) (node (node (lf 792721505079361672) (lf 8265105201110486532124) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 34638576050203) (lf 8855491109851092566092) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060556353738) (lf 96768163708966) (lf 122060556353738) (lf 122060556353738)) (lf 3252619)) (node (node (lf 972878685320429704) (lf 819240) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 14161600707) (lf 128658296356966) (lf 14161600707) (lf 14161600707)) (node (lf 13134604257418583777348) (lf 14497022040) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3309873)) (node (node (lf 10625756967207516225552) (lf 864793389747929146) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1044953874296258696) (lf 7453205258689818394636) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 109412288176133265261609002) (lf 3424633))) (node (node (node (lf 1122313) (lf 15704580202) (lf 1122313) (lf 1122313)) (node (lf 12953460911) (lf 8634031099575349706824) (lf 12953460911) (lf 12953460911)) (node (lf 122610110881991) (lf 108861718052886) (lf 122610110881991) (lf 122610110881991)) (lf 7986798679)) (node (node (lf 10182981046450943836164) (lf 954863182198259752) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738356244535) (lf 123159530176596) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 127554489745446) (lf 15101305045) (lf 15101305045)) (lf 3195149)) (node (node (lf 1286173) (lf 7822284278442500816950) (lf 1286173) (lf 1286173)) (node (lf 112163609419970) (lf 7453115184498247565320) (lf 112163609419970) (lf 112163609419970)) (node (lf 128108608413863) (lf 127556100358206) (lf 128108608413863) (lf 128108608413863)) (lf 3522881)) (node (node (lf 2886000675) (lf 8634031091878768312378) (lf 2886000675) (lf 2886000675)) (node (lf 12249124504285601153092) (lf 8560145011103226118156) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 7315693645) (lf 105562176487435))) (node (node (node (lf 13758505101) (lf 8264961085922410414108) (lf 13758505101) (lf 13758505101)) (node (lf 1466517) (lf 13422592072) (lf 1466517) (lf 1466517)) (node (lf 66526426882121) (lf 12349292570) (lf 66526426882121) (lf 66526426882121)) (lf 141303956185305)) (node (node (lf 84023517546408279781031942) (lf 12885426216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581121) (lf 9150593984532266614870) (lf 1581121) (lf 1581121)) (node (lf 53332690018337) (lf 972878686393663536) (lf 53332690018337) (lf 53332690018337)) (lf 3211543)) (node (node (lf 121506572181645) (lf 8486421108292781178934) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023060679) (lf 909828288926007304) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755045) (lf 130856782774366) (lf 66527500755045) (lf 66527500755045)) (lf 3490133)) (node (node (lf 57727649128487) (lf 7896107289032050409536) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989323) (lf 7969714097152671875092) (lf 6375989323) (lf 6375989323)) (lf 131407411994831) (lf 136348502523944))) (node (node (node (lf 1695903) (lf 8633977032190565351452) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925158) (lf 116561923440716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930389) (lf 855785095008075808) (lf 136904298930389) (lf 136904298930389)) (lf 14020074998952721350716)) (node (node (lf 14563860617) (lf 963886874261880872) (lf 14563860617) (lf 14563860617)) (node (lf 141300197630113) (lf 126458870415456) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859683) (lf 891817192172601406) (lf 1859683) (lf 1859683)) (lf 3244321)) (node (node (lf 6375858207) (lf 8634085132875273601078) (lf 6375858207) (lf 6375858207)) (node (lf 57730333745221) (lf 828743704692031500) (lf 57730333745221) (lf 57730333745221)) (lf 66528037642281) (lf 3441003)) (node (node (lf 1941675) (lf 954868680830386240) (lf 1941675) (lf 1941675)) (node (lf 14295916739) (lf 8560262109091584475156) (lf 14295916739) (lf 14295916739)) (lf 132507057856689) (lf 12886007872))))) (node (node (node (node (node (lf 286725) (lf 1080976069815566412) (lf 286725) (lf 286725)) (node (lf 129754184630412) (lf 116561118134336) (lf 129754184630412) (lf 129754184630412)) (node (lf 1728707) (lf 8559982887014198624278) (lf 1728707) (lf 1728707)) (lf 1153054011731837104)) (node (node (lf 2214731789) (lf 918820092602056732) (lf 2214731789) (lf 2214731789)) (node (lf 12953526455) (lf 8486511192379956658252) (lf 12953526455) (lf 12953526455)) (node (lf 15101272265) (lf 1071957877122252832) (lf 15101272265) (lf 15101272265)) (lf 17249018097)) (node (node (lf 12416360585) (lf 14227767336) (lf 12416360585) (lf 12416360585)) (node (lf 1153027619828400288) (lf 136354475212896) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504007363) (lf 1044939579503476798) (lf 15504007363) (lf 15504007363)) (lf 3309863)) (node (node (lf 10671579287) (lf 1053942375477182518) (lf 10671579287) (lf 10671579287)) (node (lf 128106595147973) (lf 7453160222693544607756) (lf 128106595147973) (lf 128106595147973)) (lf 136904835915977) (lf 3309935))) (node (node (node (lf 4630618117) (lf 15033491552) (lf 4630618117) (lf 4630618117)) (node (lf 12819226795) (lf 9150666030031676768320) (lf 12819226795) (lf 12819226795)) (node (lf 972894631594852500) (lf 855785094336987158) (lf 972894631594852500) (lf 972894631594852500)) (lf 1859795)) (node (node (lf 10134659219) (lf 8486511165991677591580) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276715) (lf 136353133035596) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810525) (lf 972878685722574886) (lf 1810525) (lf 1810525)) (lf 3482023)) (node (node (lf 10404098780955983101962) (lf 1117024657037197352) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1613893) (lf 131957099724906) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 1044953873154637912) (lf 61029808136231) (lf 61029808136231)) (lf 3391803)) (node (node (lf 15100813471) (lf 109963645616186) (lf 15100813471) (lf 15100813471)) (node (lf 129206509478091) (lf 7453250294686092181516) (lf 129206509478091) (lf 129206509478091)) (lf 1071986469458690250) (lf 3187075))) (node (node (node (lf 13490069641) (lf 16644104312) (lf 13490069641) (lf 13490069641)) (node (lf 16174686353) (lf 8634040106774604464200) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061571270) (lf 130851950936086) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16712130743)) (node (node (lf 14295408787) (lf 12214255656) (lf 14295408787) (lf 14295408787)) (node (lf 106115691405487) (lf 14227898452) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832738461) (lf 12349423658) (lf 14832738461) (lf 14832738461)) (lf 3211535)) (node (node (lf 51129237069845) (lf 105565330604086) (lf 51129237069845) (lf 51129237069845)) (node (lf 47833655337027) (lf 828750301493461000) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805726941351) (lf 130855037943876) (lf 135805726941351) (lf 135805726941351)) (lf 3260743)) (node (node (lf 30239724199971) (lf 1008908577824047162) (lf 30239724199971) (lf 30239724199971)) (node (lf 121509793849485) (lf 8781559983183671934988) (lf 121509793849485) (lf 121509793849485)) (lf 1974509) (lf 1008892087498440732))) (node (node (node (lf 647179) (lf 7379535384781250838556) (lf 647179) (lf 647179)) (node (lf 34638307581975) (lf 128656283091016) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900407449987498056) (lf 108861986488346) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 1153058410315055288)) (node (node (lf 14429905047) (lf 1080973869248479272) (lf 14429905047) (lf 14429905047)) (node (lf 11806208975238779502624) (lf 14362116182) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 123710025212121) (lf 7969849220534656024624) (lf 123710025212121) (lf 123710025212121)) (lf 3162395)) (node (node (lf 990879889489035404) (lf 8486457137089800208438) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8486430125394151096454) (lf 104462731952136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129454243881) (lf 3440993)) (node (node (lf 1400875) (lf 9150485886046581620800) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 96766955749396) (lf 13893198023) (lf 13893198023)) (lf 1080995317645164718) (lf 1116992772206690358)))) (node (node (node (node (lf 548875) (lf 963886877550231636) (lf 548875) (lf 548875)) (node (lf 4228259887) (lf 117660629778496) (lf 4228259887) (lf 4228259887)) (node (lf 51133264076869) (lf 87970996813846) (lf 51133264076869) (lf 51133264076869)) (lf 1007735)) (node (node (lf 3288604689) (lf 7896161312436369653788) (lf 3288604689) (lf 3288604689)) (node (lf 136902151184567) (lf 123158993305676) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967087307) (lf 108862389141536) (lf 14967087307) (lf 14967087307)) (lf 17248952513)) (node (node (lf 14563942537) (lf 123152013983784) (lf 14563942537) (lf 14563942537)) (node (lf 5570617411) (lf 15435874404) (lf 5570617411) (lf 5570617411)) (node (lf 57731139264581) (lf 13289062470) (lf 57731139264581) (lf 57731139264581)) (lf 3195179)) (node (node (lf 14966579351) (lf 126456051843126) (lf 14966579351) (lf 14966579351)) (node (lf 128106595147913) (lf 7010456379322219577356) (lf 128106595147913) (lf 128106595147913)) (lf 136355080093896) (lf 3482023))) (node (node (node (lf 188423) (lf 819207) (lf 188423) (lf 188423)) (node (lf 16040583343) (lf 8265060189303468556360) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 999900282413105174) (lf 52232775721031) (lf 52232775721031)) (lf 991349)) (node (node (lf 10403111059) (lf 1053928081826021404) (lf 10403111059) (lf 10403111059)) (node (lf 104466155454618) (lf 8855401042256591503444) (lf 104466155454618) (lf 104466155454618)) (node (lf 6241820749) (lf 7969849215037097885734) (lf 6241820749) (lf 6241820749)) (lf 3178761)) (node (node (lf 102814874558611) (lf 7527109351664846848054) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042086981) (lf 107764488560708) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777123) (lf 107764890763326) (lf 131407277777123) (lf 131407277777123)) (lf 3309887)) (node (node (lf 106113677893777) (lf 918836585276473402) (lf 106113677893777) (lf 106113677893777)) (node (lf 13893198019) (lf 909828289194442764) (lf 13893198019) (lf 13893198019)) (lf 1071985919098699946) (lf 3416479))) (node (node (node (lf 352267) (lf 1116978477548240924) (lf 352267) (lf 352267)) (node (lf 1499315) (lf 8486511190180933402696) (lf 1499315) (lf 1499315)) (node (lf 9076798002144061472918) (lf 7010483408616565243930) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2039929)) (node (node (lf 14295474325) (lf 102261292744744) (lf 14295474325) (lf 14295474325)) (node (lf 105015911309471) (lf 9150666041026793046100) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321423) (lf 108863060230186) (lf 15101321423) (lf 15101321423)) (lf 3326223)) (node (node (lf 85837127663781805736280076) (lf 900819987743703094) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217785703672605851654) (lf 91268592222216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 130855172161606) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375437)) (node (node (lf 88859811084653856798556166) (lf 1080966172667314234) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 990904631520952460) (lf 828747003763834900) (lf 990904631520952460) (lf 990904631520952460)) (lf 13503521126143666798638) (lf 10469212171))) (node (node (node (lf 1302673) (lf 102265050841116) (lf 1302673) (lf 1302673)) (node (lf 105015777091763) (lf 7896161338824648720460) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709622509769) (lf 130852219371546) (lf 123709622509769) (lf 123709622509769)) (lf 1007675)) (node (node (lf 10134659209) (lf 963882476215304232) (lf 10134659209) (lf 10134659209)) (node (lf 141300197744825) (lf 131955757547606) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490593) (lf 111062486171696) (lf 141302345490593) (lf 141302345490593)) (lf 3375389)) (node (node (lf 4228128799) (lf 116560447045686) (lf 4228128799) (lf 4228128799)) (node (lf 1646665) (lf 7969885227341442498568) (lf 1646665) (lf 1646665)) (lf 66528037642341) (lf 3391845)) (node (node (lf 15772016811) (lf 8265060184905422045248) (lf 15772016811) (lf 15772016811)) (node (lf 16040714439) (lf 8560145015501272629268) (lf 16040714439) (lf 16040714439)) (lf 1657386792662171752) (lf 963872583899070522)))) (node (node (node (node (lf 1204359) (lf 14227767307) (lf 1204359) (lf 1204359)) (node (lf 4228243495) (lf 123158187999296) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726246480931749908) (lf 8560036930209727168534) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1007699)) (node (node (lf 10805715081) (lf 8634031075386093895708) (lf 10805715081) (lf 10805715081)) (node (lf 2039993) (lf 1117004865827799116) (lf 2039993) (lf 2039993)) (node (lf 14967005339) (lf 130852622024736) (lf 14967005339) (lf 14967005339)) (lf 3195139)) (node (node (lf 972865490509791368) (lf 126450683117608) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 14161584323) (lf 1117024657037197412) (lf 14161584323) (lf 14161584323)) (node (lf 13134604257418583777378) (lf 1071965575314260038) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3178801)) (node (node (lf 53330676293649) (lf 7379562422871689527354) (lf 53330676293649) (lf 53330676293649)) (node (lf 1044953874296258756) (lf 6125039685380314759180) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 59930565173291) (lf 3252619))) (node (node (node (lf 1237127) (lf 1117019160485757030) (lf 1237127) (lf 1237127)) (node (lf 11215908654132681310224) (lf 8265096218100487585864) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 103367511405016791359471638) (lf 104463671476246) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8121147495)) (node (node (lf 7748434236364146507923) (lf 131951865233436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124061) (lf 8634085149367948017748) (lf 4094124061) (lf 4094124061)) (node (lf 1810645) (lf 111061815083046) (lf 1810645) (lf 1810645)) (lf 3293449)) (node (node (lf 12550660251) (lf 102266795671606) (lf 12550660251) (lf 12550660251)) (node (lf 117111747289283) (lf 13154295876) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777063) (lf 111063425695806) (lf 131407277777063) (lf 131407277777063)) (lf 3440961)) (node (node (lf 15100813457) (lf 8265096210403906191418) (lf 15100813457) (lf 15100813457)) (node (lf 1679437) (lf 1044936278015803404) (lf 1679437) (lf 1679437)) (lf 7315742797) (lf 3539325))) (node (node (node (lf 81000833945388945089052676) (lf 7527091322972686172188) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 1053952271081832520) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 96767358402586) (lf 66526426882133) (lf 66526426882133)) (lf 1693419988130267224)) (node (node (lf 10256632915856606773254) (lf 963875879145439272) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864796144299262110) (lf 8486511197877514797142) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14967038111) (lf 855785096081817648) (lf 14967038111) (lf 14967038111)) (lf 3277077)) (node (node (lf 121506572230797) (lf 7896125297933001785398) (lf 121506572230797) (lf 121506572230797)) (node (lf 118210990497987) (lf 96766150443016) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870067985174806694) (lf 127557845188696) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391829)) (node (node (lf 126456052375686) (lf 131953878499386) (lf 126456052375686) (lf 126456052375686)) (node (lf 1062970472097415308) (lf 828750302298767380) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 132507192090799) (lf 123154362794024))) (node (node (node (lf 1433735) (lf 7527172387765978988572) (lf 1433735) (lf 1433735)) (node (lf 105015642742935) (lf 8634031101774372962380) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384969) (lf 91270202834976) (lf 14564384969) (lf 14564384969)) (lf 893021)) (node (node (lf 12416458903) (lf 1080976068271767592) (lf 12416458903) (lf 12416458903)) (node (lf 106115288670369) (lf 1117015860944076896) (lf 106115288670369) (lf 106115288670369)) (node (lf 9445746397716005191840) (lf 130853695766576) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3522845)) (node (node (lf 6375596059) (lf 117659958689846) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745223) (lf 127552476479496) (lf 57730333745223) (lf 57730333745223)) (lf 66527500738601) (lf 3457383)) (node (node (lf 1450155) (lf 112163071557696) (lf 1450155) (lf 1450155)) (node (lf 5839167571) (lf 118757188632596) (lf 5839167571) (lf 5839167571)) (lf 141303419363561) (lf 1080969471201902599)))) (node (node (node (node (lf 872488965) (lf 1117010364392734806) (lf 872488965) (lf 872488965)) (node (lf 11879702695) (lf 12885721152) (lf 11879702695) (lf 11879702695)) (node (lf 119311307415701) (lf 7010555464011580047382) (lf 119311307415701) (lf 119311307415701)) (lf 111830139851395718072385586)) (node (node (lf 1204243) (lf 963856088875843612) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665770) (lf 9150639015030982262860) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122060556353690) (lf 7969786164642314584102) (lf 122060556353690) (lf 122060556353690)) (lf 3260675)) (node (node (lf 972878685320413320) (lf 1080990361923141672) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 15235342531) (lf 9150666050922397696102) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 14899675230) (lf 1892455) (lf 1892455)) (lf 3359031)) (node (node (lf 10805829789) (lf 9150449853951027707962) (lf 10805829789) (lf 10805829789)) (node (lf 1044953874296242312) (lf 87970325725196) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 109412288167125515646877738) (lf 3449251))) (node (node (node (lf 40134925950981) (lf 15704342539) (lf 40134925950981) (lf 40134925950981)) (node (lf 16174686383) (lf 9150539933640156676168) (lf 16174686383) (lf 16174686383)) (node (lf 122610110881943) (lf 111060741341206) (lf 122610110881943) (lf 122610110881943)) (lf 7986798647)) (node (node (lf 1243039678052057092) (lf 1008906378532012072) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738356211759) (lf 1035944469373681748) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305037) (lf 8191327237512327004198) (lf 15101305037) (lf 15101305037)) (lf 3244301)) (node (node (lf 18143888236565) (lf 7896071254737473241142) (lf 18143888236565) (lf 18143888236565)) (node (lf 116561655931074) (lf 76974940848136) (lf 116561655931074) (lf 116561655931074)) (node (lf 131407143526599) (lf 130854635290686) (lf 131407143526599) (lf 131407143526599)) (lf 3547567)) (node (node (lf 1368103) (lf 8855392020763685584954) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153036) (lf 107761535320076) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16175177963) (lf 131950455947275))) (node (node (node (lf 13758603405) (lf 819740900799725596) (lf 13758603405) (lf 13758603405)) (node (lf 1515669) (lf 9150620998433449492552) (lf 1515669) (lf 1515669)) (node (lf 53332287332425) (lf 999900282681540634) (lf 53332287332425) (lf 53332287332425)) (lf 141303956185273)) (node (node (lf 12282159251) (lf 918844280247222312) (lf 12282159251) (lf 12282159251)) (node (lf 35738356162593) (lf 123159664394326) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457348696) (lf 1044936280431722544) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227927)) (node (node (lf 720662262378037388) (lf 112162400469046) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 118211393151171) (lf 12349145096) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273498697) (lf 130857453863016) (lf 57731273498697) (lf 57731273498697)) (lf 3359063)) (node (node (lf 57727112241161) (lf 8265042170506912530496) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731147) (lf 828753600833699860) (lf 7449731147) (lf 7449731147)) (lf 131407411994799) (lf 1105960))) (node (node (node (lf 1695919) (lf 109961632350236) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925142) (lf 8265105227498765598796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272277) (lf 891813892027105312) (lf 15101272277) (lf 15101272277)) (lf 2105581)) (node (node (lf 14564139159) (lf 1008922871206674472) (lf 14564139159) (lf 14564139159)) (node (lf 869299194036617376) (lf 8855491120846208843872) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6913040483) (lf 909831590682116158) (lf 6913040483) (lf 6913040483)) (lf 3277089)) (node (node (lf 10805829787) (lf 8855446061760190873654) (lf 10805829787) (lf 10805829787)) (node (lf 48933166948361) (lf 7010429357724455305228) (lf 48933166948361) (lf 48933166948361)) (lf 62129453998121) (lf 3457387)) (node (node (lf 15906201741) (lf 8486457142587358347328) (lf 15906201741) (lf 15906201741)) (node (lf 14295916691) (lf 5903651740395191353366) (lf 14295916691) (lf 14295916691)) (lf 141303419314353) (lf 12885426187))))) (node (node (node (node (node (lf 548869) (lf 1117004866834595916) (lf 548869) (lf 548869)) (node (lf 1433647) (lf 8265105220901695832128) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 6125039690877872898070) (lf 1728659) (lf 1728659)) (lf 1153054011731804336)) (node (node (lf 3288473613) (lf 8486421093999130017820) (lf 3288473613) (lf 3288473613)) (node (lf 1515703) (lf 8634085144969901506636) (lf 1515703) (lf 1515703)) (node (lf 16711950553) (lf 104464342564896) (lf 16711950553) (lf 16711950553)) (lf 17249018081)) (node (node (lf 14563844233) (lf 1008923970718318632) (lf 14563844233) (lf 14563844233)) (node (lf 1597507) (lf 1053968763756265572) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 1071961177267748926) (lf 15772442819) (lf 15772442819)) (lf 3408169)) (node (node (lf 12819095707) (lf 1080963973644058678) (lf 12819095707) (lf 12819095707)) (node (lf 110514274869385) (lf 82472767504396) (lf 110514274869385) (lf 110514274869385)) (lf 136905372803273) (lf 3408241))) (node (node (node (lf 4630683653) (lf 15033171979) (lf 4630683653) (lf 4630683653)) (node (lf 16040452267) (lf 131954281152576) (lf 16040452267) (lf 16040452267)) (node (lf 990909030104334484) (lf 891813891356016662) (lf 990909030104334484) (lf 990909030104334484)) (lf 1859763)) (node (node (lf 10403094675) (lf 8634085118581622439964) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276699) (lf 8265105231896812109908) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321749) (lf 999900283486847014) (lf 6510321749) (lf 6510321749)) (lf 3514795)) (node (node (lf 10404224882845061103626) (lf 16107044904) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 46734412161093) (lf 136355146301546) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798918) (lf 1071975470918910040) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440955)) (node (node (lf 10805813393) (lf 7822338323837052616762) (lf 10805813393) (lf 10805813393)) (node (lf 13758980291) (lf 7453277316283856453644) (lf 13758980291) (lf 13758980291)) (lf 1071986469458690218) (lf 3219847))) (node (node (node (lf 109960827576454) (lf 16643981323) (lf 109960827576454) (lf 109960827576454)) (node (lf 132504104607889) (lf 9150548940839411433544) (lf 132504104607889) (lf 132504104607889)) (node (lf 8191327264458147414166) (lf 8560262110191096102934) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16577781975)) (node (node (lf 10537312403) (lf 918836583665713192) (lf 10537312403) (lf 10537312403)) (node (lf 106115691405471) (lf 8634112170965712289876) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826911) (lf 1044936280029069354) (lf 1826911) (lf 1826911)) (lf 3244303)) (node (node (lf 18143888187405) (lf 7822320307239519846454) (lf 18143888187405) (lf 18143888187405)) (node (lf 47834058006599) (lf 87970057289736) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143297191) (lf 118760544075846) (lf 131407143297191) (lf 131407143297191)) (lf 3342663)) (node (node (lf 56628540137507) (lf 8634085135074296856634) (lf 56628540137507) (lf 56628540137507)) (node (lf 121509793800333) (lf 127552744914956) (lf 121509793800333) (lf 121509793800333)) (lf 1941709) (lf 85770967482396))) (node (node (node (lf 647215) (lf 837755299309240348) (lf 647215) (lf 647215)) (node (lf 65424633159703) (lf 9150666034429723279432) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509781) (lf 111061009776666) (lf 123709622509781) (lf 123709622509781)) (lf 1121531562716496056)) (node (node (lf 118209782145171) (lf 1117002666804314152) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187618913386528) (lf 126458199326806) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123710025212065) (lf 107763951239216) (lf 123710025212065) (lf 123710025212065)) (lf 3195163)) (node (node (lf 1302559) (lf 8634031089679745056822) (lf 1302559) (lf 1302559)) (node (lf 8486466154191170060422) (lf 7969849198544423469064) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 66527500755017) (lf 3490145)) (node (node (lf 10994520702000933650442) (lf 109964048269376) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966972619) (lf 855785094202769428) (lf 14966972619) (lf 14966972619)) (lf 1076488969238724782) (lf 12214919222)))) (node (node (node (node (lf 286739) (lf 1008922873824018516) (lf 286739) (lf 286739)) (node (lf 7449485359) (lf 1008911876358930496) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 8560009908611962896406) (lf 48933972254741) (lf 48933972254741)) (lf 974947)) (node (node (lf 9731940489) (lf 8265096193911231774748) (lf 9731940489) (lf 9731940489)) (node (lf 16711622839) (lf 1035940071327170636) (lf 16711622839) (lf 16711622839)) (node (lf 14967087259) (lf 8560181050895361425440) (lf 14967087259) (lf 14967087259)) (lf 17248821441)) (node (node (lf 14564139169) (lf 1035951066443415592) (lf 14564139169) (lf 14564139169)) (node (lf 6644359235) (lf 1080992560946430052) (lf 6644359235) (lf 6644359235)) (node (lf 59930162520133) (lf 972886383511928902) (lf 59930162520133) (lf 59930162520133)) (lf 3244331)) (node (node (lf 14966841503) (lf 128655075131446) (lf 14966841503) (lf 14966841503)) (node (lf 119310502109321) (lf 7453178237092054122508) (lf 119310502109321) (lf 119310502109321)) (lf 1117024664621465800) (lf 3359091))) (node (node (node (lf 319495) (lf 1106020) (lf 319495) (lf 319495)) (node (lf 8781505959783715651750) (lf 9150503904843137646664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775720983) (lf 1044936278686892054) (lf 52232775720983) (lf 52232775720983)) (lf 958565)) (node (node (lf 12013723795) (lf 10469802012) (lf 12013723795) (lf 12013723795)) (node (lf 104466155389082) (lf 9150548947436481200212) (lf 104466155389082) (lf 104466155389082)) (node (lf 6241820701) (lf 107763280150566) (lf 6241820701) (lf 6241820701)) (lf 3211529)) (node (node (lf 10537361555) (lf 7822257256844736544822) (lf 10537361555) (lf 10537361555)) (node (lf 97926090784102505085681668) (lf 1507445) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643271) (lf 8560172060188781084734) (lf 128108608643271) (lf 128108608643271)) (lf 3350935)) (node (node (lf 123705863938193) (lf 8486421110491804434490) (lf 123705863938193) (lf 123705863938193)) (node (lf 15772278987) (lf 12349177868) (lf 15772278987) (lf 15772278987)) (lf 1941613) (lf 3441021))) (node (node (node (lf 614411) (lf 10469310492) (lf 614411) (lf 614411)) (node (lf 1532083) (lf 8634085142770878251080) (lf 1532083) (lf 1532083)) (node (lf 1777753) (lf 87971265249306) (lf 1777753) (lf 1777753)) (lf 13872496543863466164312)) (node (node (lf 1745045) (lf 1080966172666970152) (lf 1745045) (lf 1745045)) (node (lf 7084410014100092207262) (lf 131955623329876) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321375) (lf 111062083518506) (lf 15101321375) (lf 15101321375)) (lf 3178773)) (node (node (lf 88521223397525) (lf 9150485880549023481910) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217821735768226848774) (lf 828755799051681800) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8781695141208057757862) (lf 122059347443786) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391821)) (node (node (lf 127005875364007) (lf 12483067962) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062962225558880396) (lf 7010456383720266088468) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 13503521126143398363182) (lf 112159246352424))) (node (node (node (lf 1433745) (lf 864776897073512476) (lf 1433745) (lf 1433745)) (node (lf 135802505339063) (lf 8265096220299510841420) (lf 135802505339063) (lf 135802505339063)) (node (lf 136904298930391) (lf 828753601639006240) (lf 136904298930391) (lf 136904298930391)) (lf 1007725)) (node (node (lf 12416376981) (lf 1008918473160097832) (lf 12416376981) (lf 12416376981)) (node (lf 106115691323553) (lf 136353804124246) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709890961569) (lf 118759067680816) (lf 123709890961569) (lf 123709890961569)) (lf 3391773)) (node (node (lf 6375612447) (lf 8265105215404137693238) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964805) (lf 111059801817096) (lf 48933166964805) (lf 48933166964805)) (lf 62129454227529) (lf 3424613)) (node (node (lf 15772115115) (lf 8633995066380284166208) (lf 15772115115) (lf 15772115115)) (node (lf 16040845519) (lf 107762072190996) (lf 16040845519) (lf 16040845519)) (lf 13577312605488510992432) (lf 1080966172666970123)))) (node (node (node (node (lf 1597575) (lf 1008923973335646294) (lf 1597575) (lf 1597575)) (node (lf 7449468967) (lf 1035933474257403968) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400518164) (lf 93468555034646) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 811091)) (node (node (lf 11879456905) (lf 9150539909450900865052) (lf 11879456905) (lf 11879456905)) (node (lf 16711688377) (lf 13691027532) (lf 16711688377) (lf 16711688377)) (node (lf 14966939803) (lf 828755801064947750) (lf 14966939803) (lf 14966939803)) (lf 3219847)) (node (node (lf 972878685320429716) (lf 131948912345128) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 15235326147) (lf 16107044964) (lf 15235326147) (lf 15235326147)) (node (lf 13134604255219359170628) (lf 13557497930) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3211569)) (node (node (lf 10625612834976808796176) (lf 7822284280641524072506) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 972888033719779464) (lf 828750301761896460) (lf 972888033719779464) (lf 972888033719779464)) (lf 61030076604459) (lf 3375481))) (node (node (node (lf 1368199) (lf 15436144742) (lf 1368199) (lf 1368199)) (node (lf 11216124826914795094032) (lf 954873078876897352) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110882003) (lf 8560145016600784257046) (lf 122610110882003) (lf 122610110882003)) (lf 8121147479)) (node (node (lf 1220629) (lf 136349911810076) (lf 1220629) (lf 1220629)) (node (lf 4362575901) (lf 8855446078252865290324) (lf 4362575901) (lf 4362575901)) (node (lf 1810637) (lf 118758396592166) (lf 1810637) (lf 1810637)) (lf 3326217)) (node (node (lf 12550627475) (lf 7379562420672666271798) (lf 12550627475) (lf 12550627475)) (node (lf 117111747322053) (lf 13154345028) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805324288199) (lf 118760007204926) (lf 135805324288199) (lf 135805324288199)) (lf 3473729)) (node (node (lf 15101075617) (lf 954865382295502906) (lf 15101075617) (lf 15101075617)) (node (lf 42336231399437) (lf 1071957875780075532) (lf 42336231399437) (lf 42336231399437)) (lf 7584194661) (lf 3383707))) (node (node (node (lf 9887797105876965343236) (lf 7822239228152575868956) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550824083) (lf 1080973869248708680) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348809) (lf 855785094605422618) (lf 53332287348809) (lf 53332287348809)) (lf 141303956300009)) (node (node (lf 10256777031044682629126) (lf 1080969471201902632) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 864796144030826654) (lf 8634085150467459645526) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926440472734) (lf 909828291610361904) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3326229)) (node (node (lf 121506840682645) (lf 8265060179407863906358) (lf 121506840682645) (lf 121506840682645)) (node (lf 127007083520195) (lf 855785093397463048) (lf 127007083520195) (lf 127007083520195)) (node (lf 1908841) (lf 130856380121176) (lf 1908841) (lf 1908841)) (lf 3424597)) (node (node (lf 1035927981531652230) (lf 136351925076026) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695823) (lf 7010483405318030360596) (lf 1695823) (lf 1695823)) (lf 132507192058063) (lf 9060515880))) (node (node (node (lf 1695879) (lf 8265042150715703230492) (lf 1695879) (lf 1695879)) (node (lf 135802505322663) (lf 8855392030659290234956) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885015) (lf 8191102054232423186464) (lf 16711885015) (lf 16711885015)) (lf 892989)) (node (node (lf 14563942551) (lf 1117004865827602472) (lf 14563942551) (lf 14563942551)) (node (lf 141300197695665) (lf 15033204832) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564909216) (lf 8191327243009885143088) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3178785)) (node (node (lf 4228112407) (lf 1008906378800791606) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964745) (lf 130851011411976) (lf 48933166964745) (lf 48933166964745)) (lf 57731139051561) (lf 3359083)) (node (node (lf 11879669901) (lf 7896161332227578953792) (lf 11879669901) (lf 11879669901)) (node (lf 14430150867) (lf 127553281785876) (lf 14430150867) (lf 14430150867)) (lf 132507192074417) (lf 1080969471201902603)))) (node (node (node (node (lf 1409359877) (lf 14362402902) (lf 1409359877) (lf 1409359877)) (node (lf 12819243183) (lf 8855473088855513284672) (lf 12819243183) (lf 12819243183)) (node (lf 121510330671253) (lf 96767089967126) (lf 121510330671253) (lf 121510330671253)) (lf 2023651)) (node (node (lf 1543675923) (lf 9150548916650155622428) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665754) (lf 128656551526476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122060556288154) (lf 891813892429758502) (lf 122060556288154) (lf 122060556288154)) (lf 3318163)) (node (node (lf 1269787) (lf 1117019159478976552) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 131956831289446) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 15570763880) (lf 61029942616135) (lf 61029942616135)) (lf 3424567)) (node (node (lf 106113677910173) (lf 105565599039546) (lf 106113677910173) (lf 106113677910173)) (node (lf 1663051) (lf 7969714092754625363980) (lf 1663051) (lf 1663051)) (lf 131407546245323) (lf 3473785))) (node (node (node (lf 9740061023700435124228) (lf 16107233392) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 132504104607919) (lf 116561655005256) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804250415303) (lf 118757322850326) (lf 135804250415303) (lf 135804250415303)) (lf 7986667575)) (node (node (lf 1243039678521843716) (lf 100062269456424) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 35738356211743) (lf 1053958868151599188) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101304989) (lf 828759099868315690) (lf 15101304989) (lf 15101304989)) (lf 3260685)) (node (node (lf 18143888236557) (lf 8265006136212335362102) (lf 18143888236557) (lf 18143888236557)) (node (lf 116561924366530) (lf 81372987424776) (lf 116561924366530) (lf 116561924366530)) (node (lf 131407143526567) (lf 108864805060676) (lf 131407143526567) (lf 131407143526567)) (lf 3342661)) (node (node (lf 30239321546787) (lf 116560715481146) (lf 30239321546787) (lf 30239321546787)) (node (lf 100344827939107644646129676) (lf 7453376395475658784780) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15906726093) (lf 819740903148535836))) (node (node (node (lf 112160656195725) (lf 8486322014807327686684) (lf 112160656195725) (lf 112160656195725)) (node (lf 12349489300) (lf 126457259802696) (lf 12349489300) (lf 12349489300)) (node (lf 66526963769429) (lf 1044936278955327514) (lf 66526963769429) (lf 66526963769429)) (lf 136904835801273)) (node (node (lf 14429642899) (lf 954873077803057192) (lf 14429642899) (lf 14429642899)) (node (lf 35738221944865) (lf 1053959967663226966) (lf 35738221944865) (lf 35738221944865)) (node (lf 12986944728738600517664) (lf 1071957878195994672) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3277079)) (node (node (lf 990879889489084564) (lf 7896161326730020814902) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127008023044291) (lf 972878683709308936) (lf 127008023044291) (lf 127008023044291)) (lf 57731273498665) (lf 3277145)) (node (node (lf 57727649128457) (lf 900825485301841984) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989319) (lf 91269397528596) (lf 6375989319) (lf 6375989319)) (lf 1080995317913796814) (lf 327691))) (node (node (node (lf 927837191354318982) (lf 7822338307344378200092) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 9076626847213796245654) (lf 963882477154910284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368585) (lf 12349341728) (lf 14564368585) (lf 14564368585)) (lf 2105565)) (node (node (lf 10805747849) (lf 116554944118824) (lf 10805747849) (lf 10805747849)) (node (lf 1153027620231119024) (lf 128657893703776) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7181475939) (lf 12752191550) (lf 7181475939) (lf 7181475939)) (lf 3162407)) (node (node (lf 10805829783) (lf 9150593966940080570422) (lf 10805829783) (lf 10805829783)) (node (lf 57729259970569) (lf 81373255860236) (lf 57729259970569) (lf 57729259970569)) (lf 66527500509225) (lf 3162479)) (node (node (lf 1450125) (lf 8634031095177303195712) (lf 1450125) (lf 1450125)) (node (lf 1761491) (lf 6493947550754970746902) (lf 1761491) (lf 1761491)) (lf 1153054011731837160) (lf 13422878792))))))
set_option maxRecDepth 524288 in
private def p26018 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e9434947498f4a1dfa39ec7a50e911cee39e873a8e571cf439546f58e7a1bd23b3c7690ecd1d6e3b4875a8ea71da43a946f38ed21bca3bbc78d0ef91dd63c687748ea31e343a847718f1a1dc234ec7b70d391cfe3db87768e5f1cbc39f47618ec21e123afc7830ebd1bf63c186fc8d2b1e9c34a467b8f6a19ea3d7c7b30cf51eae3d5867a8f531ea433d47938f6219ea3c7c7af0cf518763c9861c8d3b1e3c30e40138d3a004a34cc69900251a5634a80128d271a4c0094e45811200ac7224e01814600b470041d1806e07420eac03703a9074e01b81d283af00dc0eb436580720d92074c03501d10d9e01c836686d300e41b4436380720d8a6c8c3191b213916722803e9ce3141c00d4e0b8116382a737c68f1ad51b7638787950dba3902736c5c7079539060b9802f04ca39021b5c03906d539ae26b8e6987fe1282388c5c104091bae38886ea8e5b1d843964e678cfe0bfa372c7a50dc9399604f80d49cc705fc03f4e6181ba02d2071c0e30895397e1ad844a8d93089c2f340478066011a034c6c900d1393e0178e4e8d9b121427c40578d9a015a36ac7830da9397616e81968e87172c493471b8e821ab2363c24500fd1b0e034871b01ad001e03486c30d8e1e943ca86ad0e860104003834a800b09940024e5b80e2092272cc01d00ad395e2e588b09cab089c0f94e538056035a728c29b133d381e36180689bef034421347918f5a1e4430e470581120764105800483970a1c13e40058056381c3b087050396003c0028df69c0f00ac35a86e11c0d1c0e03487030335393e0518171009a0a6c13281231c821ba670186e89bf7004c0348dfb0d29393611085e68e8f1cbc3a346cd8d9a01a2362c6c500d1392e00f802b011204f40208e498da202e2723ce3105cd391670d81969c871ac435e4e41814603520f3c29b03cd389e01b8e269c7f087c16a4e3d809a079a71dc1e11c731c243cf47258f5a1c9271bc02b011205ac0cb80d51c061bea388c7830e2138d611482d48e270a1413e46c18e261d843604e33836e13e2718c79b0e6938be11181f29c5b1944715c67b0f321eb43d547098f1a1c22714c0eb06011a9e353875a9c4f08740e84da99b52137a712c23305c11cc6701870e8e471c8c3db87308f371e743cd46cb8d9601a2711c0b704bd1d563d687549c43032c12f46ab85c21aac3914e1f830e0b6270ec55b1add1b4636887a70d5d1c360f480691bf61c32385c7a50e15386e37d86b18f2a1ac2705c02f03b2382a70cc02d00d21c6c06d4e178f6e1c8a70ac07b05b11c5e3868717046d382e00f803e8d771e9c35d4d718c3a19ec6b8878e8e03013401781bb1c1607a438087a70e19384e0d883049c2300bc70546cd8d861e9435c46a18e8e01a435086cc9c1f1b1c0344e0d8f2a1d0a705c1bb0399382611281f29c0f00fc00180d48e2f1e9c38b4e058e3601a2701c7950db91c6e36e87950d8d1a7e34f871a8db31e9436c4697805a1a5a6fac03f1bdb01a46f686ac8dff37d437f4e0182e203526ffc0ff04bd37f63d286fe8dcf1e9c37347418f4a1d026fdc7a70d890bbe17782d49bf302340cb80690e0737b437b4697814601a436286970dce049236fc6df0f061c0a6fbc0d5007e1b646fac7a50d5937ce0cb80b90df237c63d386d08ef31eb43bc469b8d7a1a6c36980b89bdf01a438a8ded8f4a1b0a6f5c037045207423c5c2890cc51a9601b822903a50b4e352878a85a30b4c03c82d08e430cdc26084208d531aa439046618b0a1982353c6a70f411cc639882e29bd3039413f4de7819604526f2c1a702c91d763ae87228d471e6c351873505c1378e126825e9bc3063c6e882d49b9319ec2708dc90f55377e32282890cc937763228689051a19926edc67905c53766072844a8d571aac3984dd7819637326eac2e304d6374e398871d8f6e1c726e8c07d09ad373e0c782d69b9b093c6e5c29504bd37263d687629b8f064c1714dc5819a057a6e1c3f708d6370626180cd084536fe1ff846b096a033c2114dbd849e033c12f46538c5a194a6ddc4b70d0536e632184771b6f1a246dac2930cc91d5e3ce87568ebb1edc3cb42478f6e1d7211fc247047e01fa2f9c5f30d0536ce00c85089b6319ec3d786a30ede14526d7c5bf1b5b12dc1d583ca9b5713746d4c79b0f3a1d926d3c63108a60fd42084da599220dd46464da19b422dc26d1c6870cd136865ba837516d5367e11b86ff0f4a1c526cec7451b371e0c36f4d9980720f941b285378a5e14dc3154d9780ee006a6cac62f0a36364e33d876f0f3a1eba223c647088e00e41f283649b2300e41f283629b1f0fbc03f4d8d897a0f426c5c61f0c4a11226c4c6890cd1361e32086669b0b01ac03981b89b07120c3344d818b8e1a0a6bfc079037135f62c8858b0c8218aa04bc033012e011a6bdc09905ea09226bcc0c3003535de11085e4889b113431084469aeb19ec17087ab0f5a1cca6b9c4c50d0535c63db87a89adf18b432885151adb1e643b6c7ad0ed935ae2e38d69897a1a0a6b3c6290c4206140c3827c9acb1a1c1478ad9890e199255bc6250c4215442a5822b03a12ab65568ab708aa2b62556c45908be2ab26b1c62d0c72194a6b0c3fb07fa006a6afc66d04960aec159829c93b7276c22c845b13b9276e4ed8463140d25266af894908c625ba6afc45908b6252a327c62d0c9d) (q (ReplayFast.packedGroup 6 0x16dc253845d0ade0cac7764f878ea61dca7c2c5cb0a0216627c1c5c700ba08127c0c47d1de13286244858a992f325c650859719551e263b787889eff19047bec6890cc53dee60d8c9904ca33523d6c4bd0d1e1eb27bcc6410cc53cb679684de88df11bc7a94f77836e045a7bac1b706093dce0db83008c3b18747b8c75b08213dbe3ad861c979b13141e84b7b97aa2f3409f8b7a8ecb1d9426f4f6d88f210827b5c6391add3da634082049ecf191c72f44678976119c76d47618b9e1d843654f659d5e1e3a715c62d1c553d8e27f85149c5738ac7b0c57b0ca13d7e1fc84a09ebb1a040b04bd78f261dc428947778eee166a5c6c26b1eb619425becb7d17192e6631c8f5c96fb2df45eb8143173138ce3478e32971b2e346264f5d84d6194c7adc6a90f453d6604b83049eaf1d6c3d08d6282bb032c0ae4f558d4e104a7a9c6430cc93bd677a84109ea318b43278799179f1db43be86130a292e365e7814717192df609e813f16f92e7e0a18b9e9e9f088c0e94f4d843a074a46fc8ff11d60ca446f4f4b89d6135a7a4c525069d3d1e25b8f0a9e8b061c15481389e8702647a0c18100fd3cfe1f683689e5f06047974f3d8b6e3c6279dc4ff1add3ce62b68f378a363cd66b686509e6300d47984ecd87fe3b3228cc4ff0a313cce2f782d30f3d1c6e38d834a8da302e436880409e6300e422646c18376014c3608e3c9e5f087c1674f2d8ece1eba795c22500fd3ca615382d08d8700b43614f27837638f2792c5050c9218aa791c07100de178a28fc05b04090d361f0851f06993c8622080ad830a02b40744eff87ca3bfa702c16b1c0a036278fc2c304a60aaa78ec4c500ba059278dc21f05b1368e2438da29e3313f428a4f1787ea11442094f15852a0c02789c2951c413c4634486829e1f12ec3414f0d8976387a785c3ff09391d8e05381388ddf1bbc3b14f0987f21c82783c22505ad3c161fc84209e0716f43414f0187de179277fc31906c93bf63b7877a9df71a143414ef98f260b4c2f84ef786260ce277ac75b0f5d3bce34386829de312d41fc84229ddf0eac7484ead8b663ab23dac1310f693bb63aa876d0a26185c20843bf895a0cb41df4eeb864a36ba774c3f9084d3b9e25b805d1dcb04c40b14ee38c9609f2770c3f708493b7e34584f89dbb1e4c3bb859c9db70fdc2114ed98c96039413e4ed783de0ac276ac4b70756126a769c4b91d993b4637987ae9d9f192c072846b08913b36098849c9d971d6c3d086529d93089416a4ec78d1a1a0a3b2c7630eca1d543cd84130c22194a1dec5b907793ad62558eb49d8b117c208832507a938c61fc849a8d8f08f436341af9c620b8a0d0c1af034201fa2cfc59f0d053b0e14883049d8307bc2d34ebf9c56193a75ec1ef05553aee0f78eb9849e0aaa75bc04f00920ef2756c04f009a3ab275ac04b00923ace15b8eb183260532757c79b0ca53ab627f859c9c3f1a3c34141cd844a0aa470f400b9c1e002c0e64eab896e128273cc1971cf2014a754c14700a50b0610682dd05813a9e28185a49d4b083416e86cb0e5a0b02012c087076e009402b4ea3897e059238dc71b00812f165e28525177d3a8626983ff09353a7e0c280ad02713a762e383d29d37140c2f144f7890a13ce27b867f09e53a660298e7903313a5e058824f02713a566c48da3037110e60748e8f023a10e424d4e4585ba05b47224e9382ee099406a4e9187fe12cc265849a9d1f03a421e811c829f029c0be814f027102ce09c80b309350e4e1c980468a87063c26b453d8a7a150c31545098a1218aa746c4c30d051bfe18e831b0c55010e1bc852300861bfc0e642f785ee1a0a745c5fd0d053a262fe865b0b213a1e2df85aa9cc700d47314123853605cc0914e85858e01fa741c5c31ae5363e0c78d8e9d0311a41fb87209cff0c241a54e7d8ba601fa73dc0a501d139e635d86f89cef0c5c19e4e75895a19ea739c3ef1b31363e1168d8e9ccb37c405d4e598b7a16aa70dce1b0331381e70380b89ca701bc03682d49c97080c3414d9f841614842f58d9f0399381e36c86ce9b3308b42f246e981ae1ba409247b786220daa3dac24f05611c5e104871703d11ece2db877c8f6308b416a47ad8b7e1a0a3d5cd930a311afe05181690d7a1ae435f8e030dca1bf406a8123032e098414c82db059d1a6e34d80528f4f0c4419e47a58cf61cec1714697897a06e218bc317062a18aa140c22d05ad09e613c8623050105d60ba869680af012402b4447888e11223cec3191b31079e02681e68f2b0284725478d8aae36823c2c16b1cc91e0e0b58e528e0b05ac382477f80923962380c2110e0100fe015803e808700ac0214041805601022cec66b0b39166e335859a8b3319ac2cc45178c5e145a28cc62f0a31048e025812283d301340f4412580960492093c04b024d0d36018834c80a70124029434b80620d2a1a8c03106a10d3e018834e839b00bc0e640db805a036a06bc02d01ad036601680d881ab00b406a43a1809e0e8202ac04900a9105e3188416882b18c420a44138c62104a328c62d0ca10a76336829c854719b415142a18cda0a8214fc66d053d19563168654882318c4208451b8c5e146a289c62f0a25145631785148e3f1e7438f476f8f3a1dba3bec7ad0f551d3e3d6874e8ddf1eb437746998f2a1a62369c7950da51da63d28e068d27) (ReplayFast.packedGroup 6 0x7c1b6807500d6005c1248f1d0b8a1afc6a5837f1f7634fc01f83390d5e102473246bf89720bda10ac00517de015c01c821518ca007c01a8039187600dc659808900ea01cc0ff81f5178233340298e4f0d7e34c210acbef042a015a360c65f0201085600a807302720a6401c803719661b0410a82111a623d1466646c1807200dc6598089003e07fc0fa8bc10d823332264c16b013e022400f80290d5a1abc35986d90ed237c437e878301760664215840909b2132474d848a800b2fbc02b8089007200d409d8147027a30ec5e08c6502d607fc00a807302720a6401a8039187600dc6598ceb1982382c0ec80050d5a34c43858f451e4e33327fcc41b0671338625b83d0998300e400a820b042a08446708f4519813f96701809f0f0a06fc34c4e439c86382a02ac14700a91a5602681bb0d293f0e0118055810a0152141c64b05053a2e2278039006a3bc4406844d098e132c74d8e1b901e118c4084bf3802e12ec7f24bef806600e45b54bdf885e115c22d8e9b10452db60198b468fcb00e40198b6b200e2dd22fdc5fb1af5015e02b80330fca2d7259fc03500662d023f2c0570fca042459f45539c3600fa02bcb6d00ae3fe42a94b7f8f3e195202bc0571fd92db61b980570fca00e45b68bee80af0db400b833b1f861f94084805682033fec17b40579ffa040401a805708662f2a02bc1011ffa0f7c7e187e5006e00d459f837917ee2f2c5ef817900ae2dfc1e383c307922fcc17b8be5009e00a400142f785ee3a2c70c405786da197c1da801d010640245f28ffb096e0bdc01b8bdf005238642fb8bf9042e015a804c083003a00dc5ef80290416015a7fec0391ffa2fc2800c2e90bee38627fecfc31ff304243f24fe78d4e19527e1c7e51f8610745f44fc386da3f6a708c6370ca537be0c984e28fcb13b412e87e48007022c0ec820b0ed21b0c3568003007d368621981d90fa51f9601c8b3f17e20ddc5fa44ed80723f0c68683771a35107e01c80331b420c361bb83791aa904061b6830d0fca37bc7fc8e1106e60ddc080841f1a8104067fc8e11061a1f946f784ed06ee040468d4e11861a1f946f78ff909da0db401c8e1106fa34fc7f38d0c9c2300e46a3470584223842276c68f0d1613b438280391c3233aa382c68b0d1e0ddc70c8cee89db00dc7fe8377196e354c347807500e600d42768c91187e1c14130826505ae34da7fec69d03b21f727fcc30d04ba3f0a7f3c41f0203040427c441f802e107c7f2c4bd06713f1e2e286829c3301d403582489bdf37bc0198ffd061937be1868def064a00e45b64def8fca0c341b6810908fa3f925b6c1091fd51f963f2882496970994698469d807200dc659430f9a8e0e046a5430d80722fc459f837917ee2cfc6f7836d167e0dcc1bb8bef17ea099e23e8fda84c7149410b8e0f1c1a0d44008830f061a386413382630c9e1a743cb4b3f80662cfa3f2c03309b23f9c3f28b3e906b1d147068d9b1c1e002406b47e58fca13647f38039006640045ac810916d91f9626c8e9b1fce00e401b8033089e118c22e84571ff2204440e88351f8e192c77887e520022d2c0e187daa00f0dc45b4500589fe16cc28a50019fce4002801c6250c3e112a3fcc7c903261fe2800ce9b00ee01d401c803700662d347ff878d16e22dd4231845d1ff20dbc408883516d2107c2928b770bca17ce2fa85f29fff00cc7fec10916b93fee2fd85909fef13f42894fe79fee09747f34ff988c6117422b881d1022191c7e34ff79fee154c1bc8bf68aa700e45f8454f8aa6187c2a74ff7807237bc5f84ff389823b6a6f7cfe706da3a6c01b80350052005c1b9837717962f7c5f78bf51fe6106c19d85910b8e17a434185fd0bea043c5f28bf917b2022c0ec820b046e0f840b587b91bdd3fd63ed87cf0caa12a46d54ff386da0dcc7ed8bee9fe300746fa4fe797d23f9c0818d1b00723fbe1bb8d0c9fcf00d4019811b1fce0db474d848b083a3fb601c8feb9a1a3fa61b98d089fcf0db42358fe306e63f967ed8d089fc700e46864fe188d63bc27efc3ab0b49381613282151c093f762e3805d07a937de2618df69fb7005c19e4fd9896a1a0a7ebc19102253f562e38dba9fa7090c1824fd180ee01cc26b481b82d61da240cc81b0b022062146c645051a3df27e7c3f508213f3632282891f6d3f2e11982e69f9301dc0398039006a3f1426b4fc7807200d41fb844a9d370a5474d8fc71a39206640c87e303861f4a7e3c07700e600e401a84d70c863f161ff844a9f8700cc5ae4d119a2214946944e9b9d36197c03b807308ee3f0626b8d1c9d370a5474d807300ee11dc26b84891f863f0274dc07700ea00e401b86410cc615442a986851d353f0e3ff88370692207a7e0c0391a213efe25c8fbd8262057a7ddc039006e0de40ee8cb29f7312e43414fb7806e00d4126827e9f6b16842d1854a858305b41604dd582e205cc6ea4fb384a60ab27d8c4b902c93ebe184836f06953eb66cb83649f570fb41b24fa98a76074a7d3c07100de179a7d2c04d00962d441548b429f471004190c3210c553e8603586078626006a301c6030cfa181a7cfc4b707463a82374c171014604f43744f9d811e011a7cdc1af0ca93e6601a8033036e04527cbc7990eda144a7cac6350c9d3e4e325862a9f230fec19d4f8f89fe144a7c6c2871bc53e2e0c08f2a9f13))) (q (q (ReplayFast.packedGroup 6 0xcea131c5d10a9d035620f8197001613b40878057013e001401b803300520ed41e1826305822d345a3816b028e02147e180678d7a1aec701826d01ae019c1a280d48583002c0198b3c84c700cc0248b3c833305ac04686c2832f0014005826300660ba45aa820b083e13b40878b6d011a05ac02b809f005206645b48309004e0b041a3841b04da065c34a814716a207e459e43478066013402587bb16a22d0c346828b039a0c0a160c2630416023403a807300660b6c16e8b6505823e9416a42c180662da4013830902d6098c04f802904da37c434a8b510a5a02e2136c6db068e1b120ccc005001600cc1748b55083e13b402b819904c6082c0878b6d011a05ac04f8073006600541368e9304ca1b84701872d0df60b040cb8299027604f409c8b4284db00cc5b4802706121f940878b6d04c62d94148816b013e00cc01487bb0836066c0cb84d90a5a09b45a886950d890666019800b05d200145aa87e5083e13b40878b6d00ee01d416d82dd03320f841ef83d916ee2d945b98b6f04da13a4272859f0bc50666019800b05d200145aa841f09da015c0878b6d05ba098c105808d0fca197c0b5809f06da00cc0148b6916ca0c24013843708361b1434a8b510a5a066426c81be8a5b00cc00a813b027a3d145a144378f7a08cc3dc41bf813e1b0c3b4842b0d9e06fa136c03300ee01d403983e107be2ddc5b98f01050214cc296826d09ae10dc315441b8df61bdc7018769068f0d1c06b42e98016107c276810f00ae00cc5b6816b05d2386416d81ff167a008c0a380851cf10ba6019800b16d20014019800b00ae13b420f87e50bee2ddc1f082630a4a17a432f9007021e2db404f836d0612040420d82e90866154c6ce835085d3002c20f844f00662dcc27282e90faa1f5c7fa832b09821f4220dc033009a01245a881f716790ba602b80050052085c29283e10612009c7f287810b9d098e01b8033169906fe3e280ba801700141bc837300ae007c20f84ed021e027c1b6807700e600dc34e82630836022437c800b197632bc32f81bf007e040464d87d30d2e11ac36786d90aa6135c65c41bf86e600dc657801f013e0db435686af0db21cf46f8878305d20d141a383b507860e8465a400b8052002c1bc81bf03fe33ca005c16b0112027c70581d904161ab435886d91bfa1e0c1a48347001506fe0b5808906da0dcc04f80290cbe06fc0808ce71c16076410586ad0d621ee470786d9068e1e0a0dfc08906da007c04f8029002e1a5c10186cf0daa0bdc19d86d90d660f0c01f8e0b19da013c0df46f986da0dcc1bc801f013e00dc37c8bbd17462f1c34b865f0daa1acc0808e0b17511be61b9809f06da00dc3bf86f9195d1dfe0a380490112007c04f80290efe00fc70381bf82d6022400f809f0f0a1e0c0e081bf068a0d1c6fd47c58812122a3bfc147003e027c724441b86da0dcc1bc809f1912324c20d8b9d0df3020c00f80170d2e0cec36983b50d7a1dfa20dc03718ea007c34b82030daa0bdc3598e0b18f1098e02b800509da107c34e8373021e0db4131841b1911098e20f836d04c6106e20d8fda84c712dc25284b9083e13b4002837306f2350c32f8b35166e00dc657816b0112113c02b806b0052017c5de8049028e1f143e486550f421d9c26e83df0866381400182631a5a339c8008d448d3b12cc243847d09b20db41b98379021e1a743f986f91032350a37cc36d06f2005c19c83b51032324c37c814703fe2f1a37cc16b0112007c0cc86f903fe1aec02a8bc690330db408047f39fb6339a34ec47d06e60db434e87d3806e07647ed8cae8d3b022c00f803f0d5e37c4356847106e6043c04f836d006e00a434b87b90fa632bc64483470416206a233c147027a2e4a20fc005083e0ddc1b98d4100ae02dc1b68ef11fb5107e0028057016e00cc35c836f08622da420f869d102e118c233469d86da005c5f7869c88cf30ec276441f800a1ae41b7803316d200dc5a6841f00ae10c427680b706da01d45f98cb319821a1c27c84671f320a3c3f988190fa617a41198d7b16a9330605b881d08cf119c7ed4cb3800a1ae402b8431016e11847454c3b852a20725f7c039006a11347f984c71d36386c22e846110451ae60198b7089db00cc2768b5c81ab008c024809f02d6015404286bd0d72380c34c8769038a03525efce0301ad2f0600b83c71ff113b6002837900ae0db401c8037178213b47f58ca31a3e382c66c8fdb08360804744868297833fb402b80351852027c3578df1003e0db434b45fb806a04622a9c1790866035a002c0051fc5132605b8118800b00145f78039099233ac2a980570bf62fba174c06b002e017c19c813b05d11a7677883388bf717ec04f801f06da1a7470586af1be21a5e7ed8409017917ee01c80351875154e0028bef0072043c2a944c989920db403a80390bf61a5c5a5cd3f06fe352a34bc0170b8e0cea264c4c9021e0db401c80170676154e6a3837d1a7d132617a821505ee00e4087830e842b01cc03584c50d2d001600280391919001601c8035000a0854264816b187513265f780570112007c1b68039006e00d46598c3b19d6027c70581d904161ab42a986d909b21e0c5ef8d470f721322174c4090175085610a800517de015c01c8037006a34346598c3b013e2f0416d82e9169638da5e0c0b7006a00e461d809f0112) (ReplayFast.packedGroup 6 0x18dc6094dab9b56194a141c0e505052e763088e8a8bc31d6c2f04adb8c7218d44b24aaf9576118c51f497f92fe11744a74aa793f2118c4ec4a5192c211844a54a4787460f2a51ac3e709ad28ce51a8a4714662aba520c4a7173928d651a8a4114a128d65538ab908b628d2520c45508c22902528ca5108a62b6a557caaf08ae28f27f2c6390c6a26327b2c62d1ec93f8e7ee82ac9a7334e426d8c869fbb095c00d4fdb8c7218dc49e4fd18c6e18e44b74b0f87da0d8a530c19102bd29562448d868af329842b6857914a92986587857314c12cd62558b349f8711642318a448ddf12ac3774ebf8c5a3afa1bac37b06ea34fa7ddc627055536a66d486529f4b0c9479a4fa38aea213a6b6cd6d0c9d3e6625a83f908423e56189833a9f0b191c3154f7184a60b2c1554f6d88fe108a7a5cf4b095212ac4424f4b950612c44514f499e922a3425888aa9e9312a4255888a9e8b2bdc2548a969e8716d42d98a70969b17145a64f358b663cd47c74f3d86563cee7c78f279ee21dca6b8c62303a21552286c50d1ae13c5e22e832b08213c061968eec9deb192c7d14edd8d0a161c3344ecd88be25da762c4bd09e13ade2c384890cd1386e70d87729d5312b43c945278692159c22d86530f3e1dd42934e1d89fa18d470e4e4d9c9a182274cc2531d1f192413f4499893218aa745c6311de93a262c086629cf7191c1ad84449cf318f4317855b1c5937f631a8dfc9ccb06dc27a4e4f9c9e1e3a360c4b90d810c8618f83209cc3115422f8ad29c9f1dbc28c4e4984a60b0c156487f9c92393c43f84a9111d393e25584b114dd392625684a7095e220a723c1930f49390e2ad8f9485cb1bd439d8193056e0ac4155811f05723ac417280510462081271bc5b50b662a5270dc75b082d38662c1854e9c0f0fa43024e05880e04dc24e4dfd8ab6194257ac5bb00a92b8e57a845115c537ee323854a9b8f0c641f283b29137115444d4da78cd613fc2d98db09b3f19042aa4d838c8e15526bdc0c51cc134b603d82d694c715b42b78a628ef71dec3b78f8e99db118c22d8ad699cf0aec5a847ff800a1ffa663c18705a92fbe2db8bee9983117c64d86549973100400d4cb59c8e194a659c3250f1932be0ce807e993713143cc87551d8931463238444987b105461dc75b0ee530e6201801a982711547b24bf387d2178a5f7c56d178f1df43cc865497831de43c385ec977b190c23984449753068c78a4a3388b2118c519430f8036095c201862a861b0c341874ba39dda1e625cfc3e905812e7622f84168b3f167c08d4b938b663cea5bbc5cb15912dce1958da696df1ccc6e34b6d88ba11445224b5583262d460d78d62969b090c1604b478cd63b725a1c5b70cf52d062d88b14967f08cc77c4b3d8f32193a40dc62f10352cd60c9814a9537115c55546ef8326138c377814a948f117422f8451148d206e33585b309fe3b7240ccb230b6e2c4240bc2270bc5203e0428e988fe70634747404383ba010a31dc0270c7501562ad80548fcb076c6cf45198b66146221ac63708691a5601786948fab0de480347d387c23d223e8c21f1e851f160c18f4a8f7b008c75447bb8b723ada109c68b0c11079e10981e68f7312ec7b646e189721b82351c4b50d451e362628fdc8f0b1a347e947818b623e123bfc5591e791cb60c782808e37129c78b46fb89723b3237cc6871b0511be343846e8def032c7c646e18262127a360c131093a18a415846bb87de089c03f46b18f361942351c13105ed1a76129827a8d2f11d4226421d843a075a31dc40f0179001e0038001001a1c6a2fbc5b70a2517863d08f948bbf18a413f45cf849e0ab22cfce7b023914ce45082b5138514b668c8d2b0b2e331a28cc32d0a3113b6276852d0b7216dc548452d89da2c3c2dd8a9a89db16c42da85b3152510d622a83f50869119e2338b9f18a113a625d842289cb18ec31b8b20879315bc1e4443794be172c532430d861a1e3220fc1f505610c3e5ba830d861a0c3a20dc3c914b215ec47043c98afa15e448c4347865a0cac46e434594be0ca454c4339811e017a17bc3f909390ba60c4876285831a34302426d85620b62133c685052a198a0e2c5c5049106fe25f81978d163f1a080c01f011600fa06ac18b05ad02ee2ef807d0bc1015e2dd851280ab18d427e8f970ca100a6014880f08b22032014c45f08aa205a005c5bb1add001601a8005001600a459f8377187d00a600584ed005200d40878c0c805300d400584ed000a015c1b680370176007c1bc80d5076a065c0148c1318862e1c32f810100aa390c60f402989820db47ed8028832f03541b68197178200a20cbc3b506f200d401b80291826310c1e483c305ee30f460f83d90616382c356873d074103561b68017067600a205dc033001600d45a04029806a2cfc1b98c388017107c02b84ed000a002c0cb80d50051019e35186548053043c04f836d006e00cc014801704ce01240118b6f169a2d1c1ec830b02d6051c0428067076a0ce4204847d090202ec0df86cf0db21a4c0e2878480cf008c024809f02d60214033805484cf0db4087809f006e00cc5b78b4d168e2cf41ec830b02d62f041368b5504ce035c371874706a2148c3608b7484cf00cc133426d86da00cc5b783d9009e00dc5a6809f04160664133c42b08662dcc1338fd081ab03541b68197002e)) (q (ReplayFast.packedGroup 6 0x30060b68c00a23f0074020429f84960a7a88ec1890271446e00c833aa233327c1328cfa9a731a1c27c48a59a7234da425c85b1096070c45242238446074255ecaf1157a117c58543e587ca0c641b54e5b8442396c6bb511787c6137288ac55b0a55444e1d58eaaa22308ac0eb510f8d4e3842815c64320554436844801b0186097a885c50506be1542884c24d1dc53d462b685b70c5e3d44307860d1b611096067847f0849441e0688de2a20b12e477d510381a23bc2880c5030a9943fe6b08420a1fb381c2e985a4a1f70ae40de827aa1f30ec424d50f7850a378a758c2b50ef90c0e121868d06052f0612584ab056a3ac415d86ed1c2e0a7a2cccbc10b313b8e1438ee28eef18bc3bb50f58b8a3b1a879c5250a42344a54ecb110b762a72878c17d02710bbe0c082eea1df05e42178a509f5f0f7c7d7430b87b20c2c1a5481785e61a0a2d0c5a1102d0bde25a82f6a1db32941328d00a1d7140c76050e989521df2873c64b103d4396683852519f5438e1cf85a4a1c312a426e4f6d898603347b650df88fe3bc286ec24b04d1436e1b98d429b53129c22f8da8a1b300e401b8c9f0866329a86bc4af1d7d43562d78f189eab3d5432750d384960aec13450d184a63af2867c5c50d1a090c30050cd8c923eda760c5c11d81432e1928396904710ac014881108a2208a2a3c54721052cd615b8b3497531a245d450a78972429a55cc5bd15713a7602e8e9ca0bf12e482f5029898640a22cdc5b30b353e3e2d98f8e8f7b02143de47bb89521eea785c4b31e153e4e25c8f929d4b12d47824d658c8a35926eac1691ba920d60b68ea482eb012c0ba43cf805a20d21e6c3cf0d020f32864c16b14a12f3e3178bce8483090411d807e9b8b047c6e250c78eda146a862c0e904a2097a861c47d09d106be0d78650a183064c25584de9c9b39342ff50bb81ba09fa060cfdd003603040968403217542fe313861f04f925ae3248550928f251c4b5509fa13e28a285ec401064542ee06f80b4a017192c80550b98b9e060478350b7849a3c92785c4cb1e1542d60668f80a1670d2457750b18cda19ac4e94ab98ba2169a545ca8b157212a453c4a8b894e12b4545507fa0fe2aec2568a8c9bcb032c6f250af831e0ab2856c12d018e058a842d08519ed42ae25384e2a153129c25489e8a14f031c0978162a0df153c8318d908acf15fc2b389209f2704bc8374cf787fe3e4a65ec24f04bd0bae17585ce96f32de465e81d919ed294604f80d6928f29442318946a14b2d7c66d81d91949428e06581189dc7039450986a51dc5428611685e686cb0fac1b2509f93ae0aec4c94bc78c5a2f1a84ec3a70795426e7d58602a0ef12e4203812f20ee42667fc84a0a0ef12e483b849d076604bc6cb494b825612724a3c9471296117c4a750978c9242143155095a11218aa849c2bb13a5424652f856911d1423e1889088a11b231446882bb11b5422e063801aa113094400d508787fe41da842c2550035420e11581d2800700bc00150818952138a83fc4a7095229ea83ec2bb05662d4283dc81308a2207a6f4cb6119ba07646544aaf8986358400d80c908452a9e83e907b155d284e3258de892ff039413c496b92fe25aa501caa713ca280c22e8a12954f2a9c230845f13b941f65358ad108ba2c1283dc46108be294a003c031000d41e60ac8682995f01745e64c9985660a82054c0a9015618aa0c1c18309ad2d4e0d38cae85ab060416a4b49969232640ee8b529d3b131474e50778972126a83ac28f04f541ce42287dd0ad220da838c05902c141be203849c9693076c0ef8b48a0db16e47154e85858a3a12835c129055d41a602c82410409419e00b803300720cfc1cb4fbd897e06ac0658fbca0cb419423084551489419651d845b1555418e323854ca0c318e44c8505f8262128282ec06f00da0b5a82dc31106cd23962b985750ada239282cc1ab09e5393e2d984ad1c9d415e3358aca97df18bc5f74a2f865a28ba76fc4851dbd1bee26586faa0ab1a2c25f8682a0a719048294f3b865615bc79d50538d0e120c3304a2f865628ba828c4c30845413e22c8aa8847f1a3411f8304a09b191c315904b8a0a006a824c45515b9411e09882aca08b15d44894335866a109a5bfcb7f0a29410e09886fb09aa3c1a820c5b3206940fe2ba890a91ab15d446a446988d23b6a81ec2d7045a08a42a7503b86b60e5281cc5c307a93e1620085051f0940de2008f24a0671a347414b7f8ee22dfa7b5c4ff1ed51dee3bd859a8e5f40cc32a432f8e5e0cba487c55b0aea243a722c1d91c89393e317866b1c9d40d632790338f323d8e3b68f628a3330ec28c5031865a0cac516502f851216146c34ffd9ffa2c0a816c32b14f53a26342864505123a22815c4730ccd40a606684810845409e2e18efa8b3713fc2cd4d938cd6364c7c75013a0260b8265dc1c319751dde3c984ff0eed4096280863d0b96408e0e18528a04303440b2501f862e0cea79ec45d1e79407637f836a9b4f18bc6d3501b9876146a80cc32d1e75405e05b844f0825405603884d6a0270b4c39b501188020d54191500f849e40361488e20a017100431550098512378a14bc2971b11401e14786669e0f0ac478382aca00308cc2f74ffd8b962bea7fdc66b164d3fe61f383b294c3047c5304ff5845607427f6c28b1db13fae1ad8dfa9827) (ReplayFast.packedGroup 6 0x1f1219ac4c10669447e041911e9bb311ac6ec42ef843e0bba885c647221516861f485a09f5f10b47d74e31896a38c289bc5bd226d449e019801a982718c4609461d8c62187279dc5b31e7540662d990189e7b129c79e46ef856e1bba293c6370a4d20d60468834a13b12dc84e46cd897a1b321dec4a907791dee2d9877a948f12dc5234b9f8b862e7a69fc171224d0d361b8834c8bbf18842ef476182f61d825bdcd3f16f60ddc1b78b689a7f351c69f837d16d53b163458ec4a35b3a542cf514589fa156c22a91ac9db712a4196845f22893a360678eda97472e8c32a463f8b8a3a32295c5770c7e0d2427e81c30a5548163d48e17053d480e31e90dca35b46b47e75201808a016404d51ff87f23db28fec5b90bd947ee34784bf09f147e619984209b8311f46e04f339e661942780c4ad1e0136d63208db4a3ef13f465451f5856e1e3a8d6cc3b0a2529562c28a549fe31a348d64df596422ca42e58b268393012401580831fe10046041801d007e1ab436c8741009200ac0bc83df0aa610cc6fa801101b207241a851f38c8e112a8f8c62f0c6228da8f7c50303e5089e2d585a5044e1792386c04d0e1940962b290249edf0fd47b7871aa3db09f4352827ea3d7088c75c82b10452061c16b4dd39ba609a276cc2c304a63b628f4c0cb02391e46336824b0f21479e8cd86252225479623b8f52a06b116481a51e388b238428f0c4512345477e5358a5308b2292272cce711cb115be2b7856d14d54776126862aa3b71a34781511187ea18dc7aa4f158d123c52847c5352221237e01c908e868f0d1c46f88f091c31bfc1b148df91be0d1c19388e0818f031c8254347868e237a8eccfdf1b5e189c73b4eb18cda3ac28ebc291197947560c58229059d1b7615d89e687b7103c05f43a187b60e820f3c1bb0dba079a8e9c78f0c26144a65cc0ab1971134626884f29fa71a2c14881b71fa5474636490a10555473e85b801aa39b16ec2da8b1286cf1bfc1b351cb91d215d452d4e5f8d163c0a48ac4751cbd238e47185590ac62382471c8e30ade24524a5c4cf12953f7e2df8fdea393117c75f51c78cda0ad47b24d698b861a2c6b447778b661dda71dc57b1ec208cc71d51c58912191433351c38ba243aa8e0c68d0b8a090c3044e398af63d8471c81e29cfb175473e51bf865a015a8dec6131add46ee12682871db1019e2bd823300cd46e60728471236a10041af844aa36f14141af854aa36b006c0618f8c942709341438a12a027404c2f751b3836a13da8d8c6210c5209f28d7d0830b4d46b612182fe8f1316dc2ac84fd0bda1e242894edb88d63b6a8d5c253146946a619b8c4aa34f164483750cf8b06433a483c575120d469622a91a387ea0cb42568410946b3b4c51a905ea343170c1d59136946b42bc51a519f8ae6146a822d04515ed46762e081ef0b550bb613782ed05ad466e1d58e86995f171c6574f41845a3d023a4c08d0e9146662e384b707a9465e05d85e507d216aa8cac3a5232716fc753519180de07423a1c74312451d261078e0e8e2b1d2438a518f880e02d28c6c6e7024d462e2a085490c55036e06d8d9d06150f3e044804086970f3c1a5434f8dc61d1c1a75189831603a28c3c6ff0a82006c203862a8f8b10ec3e25185862e006a8c1c3ef0bc5460603780710bc945fe02c816496f735041b98b7093f7283c22f89fa963b2c745bd517d9442274415d898ca2f7262450e82bb139d45e66b18988a22b13f488a5177940a285422f8a28929712e44a54bd5963a2f525f1cb1d17c50d36184834ca2eb04d42e751018ba244028b9c6c3079e00441a551718562061c1554de9834a13ca5a4cb491bd102c60588138a2df25b44df82bb140945b64e1897505762832432c9e7056e0acc432516b8cda26923c5c6450f1545a625784b114e53b7e25f81ab1dbd3c3e1fa845508251d766b1875d1abd2e063458f0e88cf119c5c0516788f213a27f9c46b019e3fca8b2c4b30d05458e2e38d72a2c3188c313854a9697155c1bc8b4aa2bf0a54334515d896612828adc5c51df5456633585b509621df28abc019080a3aac88ed11d093535b66b68f8ea2ab12ac25388909fc7006c09b8fe2a2a713c434085fea2a30cb47c74f398b6e3ce27c3c5bb07823e1c28d514f8b923b028a6c17714a1364e2d98d92a29718e40d75063805220726c1d0631b060d6c2c851498b82408e28185a6995318f48114c2f995230bc1328d04a28f0aec33682b31ae945167768b3ca28718ac2aa822904e207428a0c66d1d7d1b861d586e0a15f062485750dd8386437289fc02b011608240344d7b87f2094c09b8d7aa27b0fe48894dd987ee192c6ec50ff898643fa767c3f71d9d126624c82b0a27718e47b051358b8207bc15782ab0c4e125c2d54b9787de44aa55cc50315712c7689a8b1d172d44e62618426a26f17447535135828e2e5a899c2751bd5432621890c8a26318f40e190d2989713042144bdb8652015a5e8c631095e1df25c0cb8117a204fc5ed4b97972e04f45c54b1d8286312a48ec91d163a24644928559123d2476898891d122e158448a491d8ab615b448e51318ad215d42bd8b08963b2c7458a856516152c762af8571163944be2bb8b14a25b0974182512b845a178a894c2910235449e05180d6a24b061c15480b2a2471b4c05f51218c9a1642381c20d0e05)))) (q (q (q (ReplayFast.packedGroup 6 0x10ac6868d911a2d0216045801f04122cbc5988cff1bd6328c0dd8e0b03b21ab435786b50e1637c434f8e3d03d202e411b8235056a16c40a287a4807f2fa45d78023000e30a404f8005197a097c12890f118b6050c01e8cd9010e1a6a01ec007000a32f412f825121e2316c6f18c2903ea389c6628ca305de079c67f400797d230a463f8005000e2ebc0318d1b02f6044a003c09f0046051c042869a800b00f47d880071852001401e8be902f6045a003c00504be094401e8c7f1bc632f48938fb11f3a001c1b68cff1bd607fc8c4818b0126328c66c842b06aa0b3c017820b011a3434112822d1e5233146908c5b009a1f4c1f081690d41001e01e8c7f02da0ae412f8251000a18a43118de3197a449c0478f9d01f63db468d800718b6057c33f84bf060219940fc81ff198a336414d82dd133a265c4cc400786da00cc0c280ad08560d5468684450062125c269807f1a2e081c027830b07b2383470781ff011a3362002c25f04a200f463f8de302762fa45ae801f011200fc67f816d000a02f4614810109720594047908902aa1fcc68e811d015a110468683df085631fc5ae8089025610e430383ad1a1201fc1b98207000d02f60b6809f017237cc36782dd0db233647498e27194500165f48b5d003e00d400280bc807f00f47d88093197a378c168403d807e00f2049c1ff19b2378c6f58ca304be189c3118cbd035231fc182808d0cfe1a34344815f039a061c66282d9037601d411690891a421f9468f85910b120d5c2aa408f997a2fa4037806d012602440478cd918fe2d7400f82750276378c0e88ca31c8a0b6467f4275812231fc5f4808f16ba007c0498cd9010232f41978c291d3e316c050813d02d202e46f986d505b60b743598cff1c1609d4651432f812231fc5f4808f16ba007c0498cd9010201b4037816b17d2027c65e8de304be3a5c62d813d1be60b6c16e82cf19fd02f65ae813b007a02f40448c7e83bf02c403984b722ae42220bdc0b71bc63e7404781510726347c019809f071e0e2c6848d0d004e02e436787410db20d342a98d211a3a363c67f8e931fea328a0a8c03302760ce4101910d1f3a048e198909c80c7027c03180331f3a0ce41b683b5221a0c1c1988d09004e18ec207832f0dad018e22780d3099100fe0198be90276378c12f80f31852043404f8d1b007e2ebc01180b90d9e1b4c36c86bd21de014c68e8063010e294466c84311c4e343465183eb1d261f4467f403f821a346c0798c29013e00b404a804706da094409d803302a2006c62d830703f2331401f8d090c0e237c68b8d0d08620c2c6ce8d3e807f012c013863b0d9e1b9434981230376328a01ecb5d02f62fa400f825f04a2378c09d8035020202b40a880f708562ebc68d803d223e1ab435787411be20f6c684860711be00fc68b417b97d22d7400f8de3027632f4614809f02f606a405c8c5b0d9e1b5436c86e50d66048c6518e411c1633fc7978cd8824737ac1118cff024633120bdcbe9003e04ec04f80b90da61af40a88baf0106014a080c1010106022c5d781ff19b104065f4801f0276316c05080b90daa1acc0078040817b2d745f48c29013e1b4201fc30b1a19003e6f1825f04a20db465e800f081200145f480bd16ba3e747f380fb175e31fc68d8023028e103c22e8d09101e181c1a08169195e00fa05ec00504be378c65e9089060e09441b6800f08122fa401d801f007a346c05e8d0d06e6342430383411a2e0ed46578e9f18b6040407b8c7e82032fa40508191027a1fcc05c8d1d0d9e1cf41d040bd807a346c00f800521120c1c128844111be3c8418c80e901ee342462d8d17031a31fc19380a11a3a04f41d080b90daa1d2a01ec37706fa343446f8d08801f2fa41b6803d16ba007c00780bf017a04ec04f80a1185200fe74f8c5a801f0db401e8b5d003e1b4c36a86bd0d6600fc63f800f175e020c029813b028643c462d400f86da00f45ae81f903fe331466c800f020100fe36a86b30da61af41b6803d16ba007c04487bd007e2ebc0fc81ff198a003c66c403d9f3a3f9c5d78c7f0f7a051c01191230d79003e002803d03be076468f8ca31bd6423c0ea8cff1a4214ec686837706e60f8468d8d090c0e345c2cb800f02e605ec0bb8c5b1a3a30a421e80ac801f022c0158209227e1c3436a800f017902ae315825f0156461259acb3509563b4270dc4ad065a386c8df51f588fe46a26e9cdd305c53b3e31785b71d61364e3178d929bb316dc8fa472385761c8c909436587ee11ac2108dd91d9e0c441b24fe7812a011a7d1c6350ad2194278bcfa3115d32a62b98fe71e2d14062808ca8a44316e42db8a96a43f07b42d4521d81ce02d22efc64b0bbd486e0f28ab8a433289c4a2913b11b5485e0e7897e8bbf112c114d1b10452177a906d20d10e5265e22f89969c8f12ac7235215965224a41198a28a4270aec14f52119132483e2558abaa41b0aec4304c7998f217ac64a520b91e216dc47a5209956616cc55a4ec589963b12903cb250b662c5a382c62308951b7e14f829d1a7e1b7c38251d5815e4622174c2e921e213ca88ed11d0941471631c8974818b031400d4f018b763c0248ac64712293c5e2538f16a2af0e9c8ab51158c6a445289fc04d227d43f62de90fc9d6712ac7594db58d1236d2147c28f238909d613a91d4a36f191c8db47c587d6) (ReplayFast.packedGroup 6 0x2b0a0cdc637238904462e2821281f300cc05580f9000a044412c83950a92461a0bdd00b210903e60028259016314c429c80b0815f02bc218842f1a9102be6a384331aa5001e019800702f603b407c837304be02bc12681d1221a01e411591b701d105ee003819b070e3d340ea8f4f03a61a9484181e9051e01e41ed80ff020a1bdc3b18c3105fa05ec61b8c19180a0e4c728417b85fa0cbc0bd8c1a865f0cbc60443db870e0e867c681d48727303c61b82dd184505ee2f58a1f02f628921c5ce390b96248a1c3c0ab000e0e1c1ca80330a9215041ab908904e90e1e003838b020e04441c3419b800e066c1c5810702220c1c1c3c25f1f1a0ce67fa9160860f3d3484186028337001c0558033072a151c3018f4d1c4e0d5c8da4007808a0e4c00381d503a601e403e833909b20e1c1d086230c96135c0cd830718810e861c380070d4a07540e5c24d03950e1e003837383aa0d360768f8c8673001c0ea8f8d000e420c3528f4f1e9a018c07f80ed020a309c6048031065e311460f8c17186a0f84046804d02da1c0a197cc2505ba306a185c42d184d0c1e61f84db18190bbe31b9034859f0adc6d342a7849a09d211bc1732369001e0798006841738bc10240f38a72093429880b1806609d2003c5310a7200cc00380a184b609d2003c03303a203cc11b807d00f237ac1118eb91c4e001c14882ff03ce097c733868f0352135c31480b10939001e15381d100f237ac1118eb91c4e03cc2988539006612cc10582090c56425405891570672001c5c18c1d17fe02845e44007970e300c0038bca854f00cc07981d100f214c402285390726082c0dc811704b209d63158209880e082211bc915080230e211ac1ab097e057a105c0f30a62011429c83930066082c0858c28841712e408b815f04b204bc3158209880a006a079c5310b0a011429c839300c602ac01980f3226603b407c8f8d197a097c1118e2703a218a4057908903ce01e421280e9217a1114104820b091a125c0af420b8406427419c420980f23ec47b48205016219f427c820900822f9c62b8cd5000e2eaa104cbe308ce2df45ea82dd22ed05ce18f90b681570e440b980ab1e9a07548418603051e24720f4c6a51e9e3ae20bdc56911ad02ae0198391070e05ec0c2853f0c923e3412d828701550616324854b0a0a46d20bdc033030a181c0bd418587220e1c0e8822b22c200cc55b818482f70e1c1c881d1045645840bd838f00662adc8f981e9030b05ec1c880c3030a02d20f4ce271bd6088c75c80450066006c19881e90196017c7b4911c83d30e440e8807d00f206148ae84d70945079e14882fc8337042c6ff417b87220e1c076817a8333361c14781d4830b0db40cc818517960e1c5f8838f17ea10c47c682231c4e07446f58be117ca081c1158beb009a2fe40bb83e122e602345ec810b17d106660cc818502e60e3c1c380331f1a389c0e881d5156e08ac48a860322c2097c6e5810b181a32446468c7908622b84484857515d506667c68191030a05cc1c7838706da00cc1118e2703a237ac0ea8ab7040e08ac08b851d23e6180c0f38199033630d404f81e8833331146698d571a9a027c026843103320f7c1ec8d5b092e35420cdc2dd02da02342f582390e321a7c37e819b1de20a443fa87f714162804365845107c2351a0f3cc1f19de33ac67a90c90862079a0f4cc3519c634c469e8ccb1a6e05ac04683e1009a10c43614185870e05ee07c818482e705cc0bd8c42830b378c12f81d103aa08ac8b0417b81f2347a0b9c173071e0e1c1b6818502f607446f581d5045607a4647810b1a2507a628e8bf71aaa34ec6ae8431229a079e1f0834e830b05ac0b9838f070e2fdc6aa8d4b013e10c40bd82231c4e07446688cf3040e08ac026808d0d860f846ae417b9f1a05ce0828d1e82e31dc428b4151a33a0fa476041458cda275a080caad16022bac2288acc81ef06ec10881e8817b33c42198cea817302e40b8816b02ee313205cc0b902d205cc60540b998022ff2050c1430081024e0f78710811f3ff457e40858c5a38b2041c137231d018e1c6853b008e01bc0e94053830e0a9c0584041a41a21b201fce67060a06cc7a04027804e324a017c02d005e305201ed191008d009e26d8d5480470ffc22440139aae17ac677400f85a23f7478340078046021c01e400597d2001465e80071d3e316c050804b1bc6097c0078cd903fe07d47138baf198a328c0a181bb005e008c01a9089060e1a6435e80530f7a020c01f400f84be001c65e8de3000a3a7c62d803517d2003c67f8deb2112328c18380270026022c046803f807e2d72013c00517d2008c00f8027175e2d74684808f00be0cc40234013805e0284025803d175e07e466281bb0d2a004c35786d51c1602e40a88b5c807f03cc63f403d8142050c34d400f84be001465e800717d2003c74f8c5b02e60ae411880a1007a2d740798c7f05fa04f404682dd10c637cc14d8023198a07e45d7403d82e60834050804b0056007c0458795008231fc35686af0ed237c405c80f70286346c5d7863b0122342402f88df078634341ec8d16800f001465e8be9185200b404f8007032200fc048803d19b2378c12f805f03f2077c0318cc518b6346c026820902e205ec5ae801f011602140f3829b194607441158d21231a1abc36d86c50082035c1f083dd06da)) (q (ReplayFast.packedGroup 6 0xb9c39a879b07b61942214c44f005200d4019819108710ee63fd82b70c7201d40358037006a358c65a87a303261cec41282e1090a092464e8265184102f601c8035098e02f460f438b82861f743fd8233107d085620788448287103c42287e7028610a4204821508be20946b483b8842b0e2c31c807300d600e401a8033088a155c2c1882910020e5c19284311ada045441981b9042a397a1c5c38b0f95111601c8033073510a63f387cb085211141c5c7fb095e113c2428d63104a1e840c9838a888b1024039806b007200d40199067072e0c942188445022910c605b84311ad22092214c7cb081e050c3f38029006a00cc40387db038610a421c807300d611166b481b8885300a43fd8037090a043c412819318e9050e3fd8143056e1f2a0a1c409076a0ee46c286310fce00a401a8033028610a421cc25d022910a62278489108a1f2c6b1879922b200e401b883b106e174470c43b9890a419a0a1c4ad0c621f9c01482950872113c24284750212043c41281430fba18f4256856908520e4e1c98d628287209403583b500be00e401b8035103a1fe43e487db0386301c5958c71172a2f4c2198f2d028631dc1dc8c49092e31ca21cc3b50812419a218c45f1eae2902214c7fb03261fe43e3841b8b763b6a11bc455221e12bc11b440f852a00a21c3c485006600d41a5c1ab1bcd0c1e2868e8a84170acc909402984161fec183834b104a103c214880d005218dc8f187a10ece106c21887c103260e1c8604431806a00cc1e48825101a478c3d1873b0322040c37b8cbd0fc210c43f5441b869601cc0358035006605dc20d811a88530d2c3ff807300d611d41f481770837032c0dc440f8ffe01cc0358035006611fc0bb811b019a06e21a5c20b10261ffc242834a860f082c3ff830710220e8623f834b819e05da105c3070416211219cc7550e35082e10588250ff61ffc01b8035006612140bb811b016e032c0c883a1081e1154708834b185632943cc82650eaa0ce43df440f8ffe00d401c840f0d2e207a207c4cb103d0f6e2ab839a874300cc01a87ff04162094242811b032205dc05b87fb006e09e47db82b921ce0d2e22a8e110f321e8c3aa873b1bb63c3a105c7fb0ffe00d401984a708be082c0c8819307d2044c1ed80b70695082e105845f09b21ffc20d86f71f6e18cc6d483878072361463e8035181210cc214420b88be13643fd87ff0742103c20d820b0fc60e1c32987a30e7610a40658cbd0fda10c615982bb05c510a63fd8039006e00d40198d850f86302463e8c6f168a0adc6d08cb48837117c2538039006a11d434b8177098e02dc3b2440f87421fec3ff819103260f6c1f4c035006611d408d43db806a00cc3e183c98196044a1d0c45f094e00d40198e1107ea1e643aa8413016e3f5c253845f1c220e4e3d0838b8ece138a1c3c20b1b510dce2758fbe86e343b4615434f849e411a1a5ce110d4e3c3a19cc4af1e1d0c1e7e683070ffd0c263208664860f01d4183858700d609243fd8073006e00d416b883f0fce1f741198f7a860f1ffc815807300d600d40198489214646b2153d11918650a6e2d98f62851f00dc0198b78846f11547e7422b819e3e020d6c1ad20e108a60f78ed7055e189c129818f05023b02105c6370c721f8a103cd770b4d07a60f48207161615dc52e42078ad6157c52c41e991ce24642ae891e83332dd486d8d4a830b189c31183390aa105de01985fa824f033c77840f980fa0b62079c291019e001206dc4c30851036615d90dd1eb63e8a055c59719ad02862bc8b1114c62c8a047c48b14663492030c06111ca106c52b857f122d01860308a67225e2492030c3c9083615c4473403d87c60f746a74007800e011c01e806f03a601843248033049a1bfc8da406386e2351a030c007008e018403781d30a7e00f43248033054d01860198007008e01bc0e9803d030a14c432482a6800f00cc07c8027000e081c05081d2805b028c219803a800f009c07c80330142009c0318007005a03e4082822b01fe02ac1b68f4d03aa420c1308d2119b234341f181790866036c06c8061011a1b8c7018c910e8e023a06dd173001a0d2a058c16b02ee321a04ec049009e2e3a016c02700c603e4082822b01fe001c0558033005a027405880db2106348206dc36d0a6a355c6a68c9519ea351411b843102d602341848d5107b20d2a058c02701f200cc0ea80a18a7214c405040af8b4a082a04ec0271e9a03cc713402d81f2009c016825b016100ee1a780d6805b08ac07c810503aa001c069802700c6074c2ef822900fa01e413086a51e9e3d3407f80ab06da00ec7e084f3092e02e466c802d18d231946318c4f08620f84184808d069500b6016804b0146380436d86e31c061b9c3a38127013a0f84047874919210276666829b1a61023e01683e1086239fc3a48c888077041406990bf01fe09841b680330646006c04e80a70172457426b80af1a92036c6a7402781f2041411580ff000e034c05581bd0076066414781d51e9e074c352908303d201e403e8229217e030c065825b1dc6072c09c8633060e0e541f285ad22ba135c48e8d5d011e009c6ac408f9bea023c7fe838b15f10c1e1478306865f32045d9813f18b90a3e07c80ab018608ac019801b06ae0e52115c10701f105ee325844b200618a40bd40f981f20e82109c62f0c62) (ReplayFast.packedGroup 6 0x102c3c844c98ada19e419683e90c1e184479385f6891b3a2c3088f648893032c78e44478b8e3c42222c5c31b75015e256832d0836183c3088f2700ad0fa67808b3c8743070c6e9436d890e06ac69c4365873e44da17acddf202e4022179c2b304960aec31c90d318261b7c13542a98c72021203ac01500ea19ac53283b122d60bd41794075a2d60bcc3358a65055201d489a8e30855345ac098887d06da01d425a866b14ca16f476389e714b619cc15c82a917023bec55c8a5314d6297c0c9855b229625441b291df1f350bce8b585cf0cd6299403a84b505ee45ac1b685bd1d8e0bcc158862704a61cb42d342f385ee063c25a83f909420ebc2de8ec703e20a942d182f319ee0b5a179ce5f0a8501d63358a6506da01d41d5913714be12dc52d85bd1b5e0c941d08efb14d62a9c17943a18cd629941b680751b5e0c941d5913714be12dc51f8a5b0b7a19c43378eef149245141d043db802a444c09b83ab055239621c3c1ef1f7646721b6c3db07f20db43358a6522d60e1c89a8ed4870f0e1c5348a5b07b612d41fc849b1f3212042b7859116710f6e8b5866b14ca01d41ed836d22690f6e3358a65096e45ac702832e87433bcc535438786da19ac532913522d50db63358a6522d60e841c383f906da0f261dc82a922250db61c384b507f20db43358a6522d612047cc84a1026e05e48ce43878742063c1c3866b14ca45ac03a84b707560ee415484a11cd618841f791d8877316fc1d5919b0b52140c73943a186da19ac532916b06960e8471884811f310e868b5866b14ca01d41a5ced50dc218941a5407594b628fc518834100e90e1e1b6866b14ca12cc2e08ef286db0db42278387024e2a9a1c3c38706da29ac2658a4908aa0e4e1158a3e870f0db41c38aa71b7e477a1c3c36d089e19ac5328387147e0fe47188ed51f310e1e1b6844f14d619ac532840908aa29241ff8eef1d2228c41d8844709e6296c1a080f5065a2cb21b9d10301a20dca1b6ca6b14d219c43398f5114b50d2e25b83ab2336449424f4339947a28bc52c432f802a082487c801a85f7093c0988ed685eb04dc00d42f38cde184c721855b1f2d0a3e3158179802a39c20bbc233202502e619689d8813f16fc6dd407788b236aa03ac32d166d01ce00a82091da500ee00a908a80531a2c2ff4015805200541498015007612243ff403b802a0e1c412802900761a246c48db502ee049c2ab80b700e6204c41b882f0e3613f470d875910121dc486a8dba80e700a400a8db9103d00ee00a844f0076209474d84c71e62049c83d403b80520054149844f069500e6148868f1ee5005600a87dc806f343c65285251a4d00d633f8304806718a4382402d8d1e384a00ac7ff079220940148291074200b4227801521ee3edc86680b7108a439c409883720e6178438d4015805a11d4227802905220e841e48825108a005465e80b7103e1f9c6b187990672204a00ac07300520a440168845089e0054252867f0792209403a82d9060206441c987e6805b00a414883a1002a12dc833401787ea1e4200ac3db074200cc01b8029005a005c17c82fb169200d4179827905ea0f24039807709ae0fa4346844506da00e42c4851d002a1f9c7bd90a503b2040c6088bdd193e027c0bc90d907be00ea00ac029005a005c17c82f5079201cc03b84d70772111400a828f020632f412f81390c52127200bc029052200b41dc80150d06171c00b9067020632f412f8629223900b6014829107d20bd41dc8449091a07740ec8cd900e60f2403b802909ae1a341b68035002a07fc17881f51d7204e405c8d1f0b121474197802d18510cbe039801502720cbc3e5402d806a00dc13c80390fce44641328c5707be00b2224c02908921a0a246c03719451126100830487d31124014803305220fa45a2444985ea0f2422483b900ee01cc00a8103021e32f412f81390c52135c24e444987920bd435c84459046418a1f4c191005200d401983e90522044a1f4c1911ffe00a401a803322510bd601c80350d2e0f242638825005211d41488fc907d218cc0c888451b52204a00bc077002e17042e383b2851f00a414782f51a4510e605b90f6877300a414883b8886317042d34429856a3d42207c4a51d610f261e483db852200a21e4c48506950ee60148035006606a41e44387890e0d2e0148035006606dc08d42158abe3fda0e2c4b31cbd050e25a8ee880d7158403540bd8b821a0a035c635017900a6014828700d502f62d885cb1e6501ae3ff802904ba437c409814300d63b7c10a80bd105e15d43ee40bd8fce050c10a806b105e00a431c882508be194c3cc80cb1e0220242e287990eda2094253803900663c7402e810f072e326c19286170a2d01ae3f382150c7219340358143017a1e640e2882508be0d2c3ec882b0aea3c04402869122c50d2e22f87fb04661f5c2b68f391e020c943c687ce838b0e1c0a140bd806a00cc6b1844f08be0d2c412406b881e1f9c0a18845005200e401a80330c7201ac0c8810f03562094253845f1b52194c26387990d2e1d541cb83251f9e207a035c0cb006a00cc08a848508ea207c31c844f0ca61e643aa8825094e01d40358fcf017a07141928029007200cc35f8398817b113c32987a10ece209405e84dc87170ffc48a41438fce050c10a838b0f9600cc01c83b9089e1fec31c82b70852))) (q (q (ReplayFast.packedGroup 6 0x1c0c38285750e17413c559470591f6116447e47039cc2115422f89068dab155c34584852366454c6f486d48dcf03941c542cd85960b3403f46e591b615d450e46e38c6e1b8681f8ae48dbf155c4b586dd8a0a1a5236dc4d70312128236cca4308aa28da2bfd1cb0afe15cc48d46d780760592300c6810cfe180236ac5d900fd1b462eb83590a9d1a6e34d86cf8aea15b449346cb8a0633da363c0b71f1913e625984f88d870ccc06246a384aa42ea34fc4a9094e29c231ec2090c791a6e58b857b123515be8aa84af1145143e15b8bd089a310043384393876246720a3c39301e628fc534856f028e1e643b6814112a218e452d839309a20a4465e85391e724014282832d14ca46741d48a3089a329a452d877f14bd0e4e268895100ea296c534887d0ade279c2db82b7055212ac257839314a513d61278ed7025a138a268c1b10281102e196851a86e70fe4351824f06e6410c51a41b18262093c1a78073031e3c1a0a0c09f14d504562598e1e813f254404f8141022a269436180f310fa296c31c868d147e12bc0d88aa7238e16bc2dd8dbb14610a7e2878790836328fc52d829f089e115452481b703620d04518832d0d3e06dc01c829109a208fc0c38c58853f0a7c15c8038853f28fc31c829f0f32102c32740238996008a14fc7250eaa0a7c34f8a49234635a45184141822a027c35e84f512a221943168075134a296c43e89e702821a6c52991df1c8e064c1fb85bb0b661c8c5188a650d6b047c889414182821aa622781268283279c43e86391ac62d443cc819108fa1c940d8829f146205042dd91c683631a2c0d844f592a218e427a811510ca18b404f8075134a296c51f887d13ce2a9c22a84af14921a7c90987270e561e6c38f867b028e37f486985b30aae297c0de8a650c8e440234fc11f1e1513d608a88650d7a027c4a884f50d3721f44f38b5514a513d64a886bd0d1618e4432862d00ea269452d8a3f10fa279c2578b51238e0c1c0c885bb149228c423881b1897a13e208ac11501e606c2205c57511d106c604f81150362296c51f8aa714a61a34474857500ae458c51841b1822a027c0d8868d09e906c608a809f12a218e452d8a3f03621a34474857507d2111451842f38762169208ac6bd013e254417989a513ce04542058dc323bd102e15984c31ac6339c3cc81910e4a371414f42f392a21af404f863900ea269452d8a3f13ce0acc1798aa714a6358c67384a70f3206447b287250b760a7c518811f00ba13140b042f3897e1a2c159862d00ea3c0c53285b308160aa473c867b0aea1aa439582f2881712b47418a30822b1a2c27a409f94d6018404f80f312a21a7c4d2840b0d7a1ad422781150d8e1e640a341158d7a0b4404f88790d36033c2c881148d6b1af44a886390d3e2694205809f0c9e1e6435a86c78e4a0a7c534887d13ce3b3c0a0914a8d6b08ac35a469f80c2027c0798951013e102c4d280d10d7a1a7c22791028d8b1a446b9469f8c72130c32787990e4a0a7c08f815f0322339c4f344eb844641ba205c09f134a0acc07989e6853b1a3c7ba409f94d6018404f84eb0816113c4d28a3f154e1154259829d0d8a2922205c07514b625445348a3f10fa18e42db90d6813f018425c809f089e102c0d480cb052205947ce811c8817027c4d284eb053b254451f89e7154e11540a38a490f323c2c392869e813f269427591f1053a296c53485b700ea254451f863907d2193c75f8a310f32129c529868f013e102c532429d934a13ac35e8a5b12a228fc4f386390496358c1f487990f4628c4392873b053a0b840f282311f0513ae27586c28d8b1a3c2658e6489d713ac4d180610d8906c622781b08d8b0acc4f28a59147a1b140d480cb1e3a16441a08a2f1a151b16159829113c913ae03089a5056613ac22789e703622a9a275c6790cee296c4a88a69147e132431c8a310c9e1e643b68eed09d60c946d78a648d87269415a887c836306c48fd456f94b615bc53441478ca218e44a8411583222fb40a3813d177631847ce8e9f02291afe2ed85dd00fd1af635e89370d7a1b744ca46bd934a0aec4a846bb8956021235cc2870d71166e3b5873f0b351ae60678de28d6b21944d089df10f2292c4a682bb03261a6a05ac0b500351ace35984b1095628b2359c877095221d2357c25f0c520cd42ef46ad80de35fa1dbcbaf1a2e0edc68444e981a2036c7c884e88d43034465e469f823e484a34dca5913be452c4a644f589863704066847d035613d424a815e802b005435d417b802a05ea13ac01504e9082600a8208807f005401f40c5802a0312007c015001d1a6600a8e588d2f00548dc4695802a46d2349c015197119ce00a904a8ce3005482640c7802a031a31ec015239d18ee00a8e7c8c3b00548c24607802a3d022fdc015212d17de00a8fe2861f005418745e1802a43fa120c0150481177e00a910c8183005406045a3802a2d4a2bcc0150c0d158600a8e848aa700545574551802a422211fc015047d152600a8fdc8a8f00547c54541802a3caa29fc0150d8d068600a81a08a7700546c74539802a35e203fc01500fd006e00a801a8a1b00546b0450b802a2ada275ccb31f1d138e0bc8ec089bb18dc22a8eae816702cc24f43078c6e0fd412584dd060e142c288861c89bb18dc1fa8ebf0c9e1e643aa87910a1e3f3a205c4ff1ada) (ReplayFast.packedGroup 6 0x233e15989b291470acc4df489b943a0acc4e74887856e0acc434476391160fa444c4713915e0adc50e43b386be42f21ccc399076601ec3b1871290273afc15489488f73204c3dc488592ba12c4430487992fa129c4b4486790ce292422a8a3e90ef0ffc338486f956a12ac44a486788b61184558486395fe129c565485f958a129c57b484590de12ac507481f92c6129c4bb481d92b212a44bb481386660314406c50d22cd201e0cd8084900318b43c780850ede183c31b86390a2625c23e1c4a51e091e564a182b710bd1d2e46785751399137e7df819109be131c0394741819a130c0af47038e06219c15b899a8e5b228c15b8a0e8e070acc15a886e88d3130c23440458e5a0112374c46d0dd1091e12388fd095223aa2fcc7032019011602285f9124d1cb62bd856d12351c1608d839b23111c0e2ab818506ae1542374c3ff099639ea372c68f0d9b06dc36646e1896e171c1ea83cb00b60e8c37045d787fe175a370c5610bed0446370811112c11b8622f845912bd1b5642291690e951b463688895095a2222368c4af096229d22ffc977095621722fcc575162d175e23a8e7a8aff0cb411b44dd92c611544b8439d8c6e18e44b8439b823a029408d40458afe01141cd839d0b8a17e47ec439d808a15fc2ab850d0b8a182433f81288737155c2e285ff0cfe14340944281830e0a02094c47f084611fc8fc80c4808b04a4022833f8f1a32bc02e90a70af1057675c917105ad04a6371857f004e155c2eb80450afe3b7c2ab91c10afe04a440e90b107362034382907f0dca204c31c8d630566092c67387991eca2e64392875509ba484c20b8fcf0dd104a62ab91c1008a15fc094806f00da1cb2094c557004e093c19f8129207a3c1c1ab812d003504a6127812922e206040fc815c867f173c75c812903d601fa088c45512dd038e3e1845f209101162e2857f004e155c071806f00da01c412287412382180c33f82d7008a016c10283d51caa0cc42fb40458afe038c2ab8245022201c4036806f0c06179c8e0802705ae200475c81f9008a0cfc04d810f020632f21cdc44f004e155c381864706b6201a19fc39b073a0d5c19f40e3804e155c2bf80e30dc6175e2eb86d11c4e180a2ecc5bb14e91376288870c826b04d426e849f0c5242ba26ec1350941133e2e2805e81c717142bf855701c60444431853f099e1b52071c6e301c61e54400881f0bb201fc78b87050dc21b9482284dd056e064c39a82e3057245d240fc81f049e14fc0fa917090033c5c37282b71001038e2bf802701c61b8a43ac5391979038e23a855706b6142c071891500fe037c2ec86731bf5218e3458e4c8ec326dc25689ac8e33117c4db47118ec21c62385ce610e1511a606884688d3f1a7c3888a828e331c644484845a2d2224a39ecac908be2bea2b4c97908be2592041c2570105159e39e864d0ad2159a029c053030e20fe3b1825e8acf243c2b3483b92ba12b44b64837952e12b4562482f905e255c2568960906725ec2538966905f12a42538952905728542538a049053260422f896c904b00ec2a8825e81c7191c1ad80e29013202425584b112ad208e4118899095a222a411c4af096229ea400c8011e2d1d8625784ad11091116346844487c70f8c3b0481f8aae180a40ec02722f615d4372881305762312400c0270dca4114382819308be204c6738800902723442ba89ce9023068c08d480f858e3ae2406c0271001202642a84a910b515be8aa856f1565201e0c2903b100b0c5c19f4801918a15d44c446c98d92017a048c09104091ffe25d8e8c8ff70e6477847d596961f545b547f996ba0de468647f5814e3c1a3f9c9c5095226b2353c6390ca61a9c24686158c2a10423f6c4af094e22aa3f5c2910bbd1f9e259911c826708240998eaa8fcb116c2308aa88fc71d7450e47e18ce6153211fc291058e15840d9823e8213040c08483008fbb029485f47db80b60f423ecc5a302c91f5e3358b1a8fa719ac59247d18cd6248a064c0c922711f3e22f845514f91f2e7a791ae8f93213c15b88da8f8f19b44df47c39576116455847c19136223a02fc05f04091ef631387bc8f7f03cc24547bd8c3e47b23cac55723811da652384d6837301c403d81b88ecb36cc054474b895a221a361c47f1de21b0c75245538666154a3a4c5bb21d11d062ab85c50a7e18222b4c45f0ad22af239ec55b0aea243c22f89008e3312c453845698ad223fa2b3c56712191c4e17b83e70731009e01386e38dba1b8a388c4ad15651b8e48d856916191b7e07582788dbb156c2ba89208acf15a4578454b8ace424221ac24d0e250e661fc84b5223a029c2504247894e12b447741cb80da4052013c6b9004d06361fc862a804f15fc34d86e7004e06340c781cb0bae0e620e5c18d031e072c1ac854a8397091c0e786dc831b0a1c1268649039609ec0c681cf0e7a091c2eb854a87331764123c4d700fe1a2c24281b509f1009e34d857f0dce1c6437185570e22194c3cc8755048e1cf43708705208a129c7e78325004e0e62123c69b0afe1b9c37187190ca61e5c1238287049a192413f80d30dbe1b84382834308691b7632485570dba15322a5c6490aae1b742a5473d86ae1a52396c5a300fe14fc90047118aae1a2c24287108e33155c22787030d161c4636a85d722a51c368e68a968e0b24142ba8ac48e07)) (q (ReplayFast.packedGroup 6 0x132c3f980cb1346058a3b0ca05095e21ca396c4af1b4d134674b883e899732cc79a440d834e45fa1b9c4711d890b9623884cb20b101ae31c840d008a19443cc876d002e0dcc33587ff0ec213b403582e505520adc396871322a2222a172c7ff104501ae3b08373002e1ffc31c840d008a19443cc876d019608d43b1806b0f020b92035c6390ca21e64392811f04161db44d9824f025a401406084d100d51e068a886fb11351d8e8028ac48e5b0adc448440d881a0dcc00b8639008a1d8432889f50f321db4396879f0eea1de42388e9109960ffc1cf8dc718a21e044229151142d1d860cb83728e5b280450d915113e102e619480b8881b0dcc3ff801686e70dcc00b866b008a10343968dbf10fe0aa42d985b51506117c7a1472d881a0dcc00b8639008a1d8415b86510f321db43b1889d111e220c8a8872c913b0adc22f889192d222423b1c045089e033c77083251e6a1c4a3b0c6390ec225a44fd4761889e033c77083251e6a2872206c01706e601146e187610c7219443cc876d0ec6227420682e5150522768028ab28ec7117c3b147618ec20acc31c80450ca21e643b68017113a228c46790051505233e8a885951389228e6e18979156522761b9845f0c72005c6e1897915891d861b980171b8625ec4fd437386e6005c3358639008a1d846df887f1d7e16cc4cd476186e6259402282b712ce22ba1b9c045002e370c1b987610c72253454b47638cd63d0c3b147618cd618e42da82e5055212a48208ab286e7259431c894d06e501ae4788a93046601aa2cac24f20850dce15981b1139d0b9633585b5095a0aa200bc96b002e0b941b980450d521652206c66b0b663cd420680848b2b16542d9856e8b2b0ff431c86510f3219ac2ca80850ec21154287840d1e6a22723b0cf6b1589165615b889908aa22821fec1ab08910dce022863906e62e4c38543d58b6635ba1b9c44f0c72033c8d48c4b1f4a234a172c0170c7225ac02286510f321db41fe84ed05ca16541158999056e0f5422a83731101165617284e9002e18e402286510f321db4802856f958a115457243fd832e0b921b9d15111390b9600b8639008a2e4c46986c30e15005e17283730c72011400b83fd095e410445743fd8c724104562401785ca005c022856f1ad20ff42d985b1162d0ff631c86510f3219ac1fe456f85ca005c31c80450ca21e64335819709da0ff6042829b0e250b9600b81ab01963c744b58639008a19443cc8725002e06ac06584bf02be047c105837305ca0ff4820876087fb25ac31c80450ca21e6439280170356032c25f815f023e082c172859506e619ac1fe856f010916562d985b5135915be022889b07d2233a1fec6390cd63d0c451808485cb3ef400bc37312d6005c48f804505ca0ff431c856e87fb18e402286510f3219ac4b48703010a24ac2ca89c1113a0ff4569459587ea273c31c862d0b2924ae4db920907fa2242172c639008a0b942b7d0410add0f5615b889885cb093c31c804520822b1457286390ca21e643aa8fcf064a2bdc2e386390ca21e8c45782e5096e07e41ea492583f20f3248fc01706e625ac02280cb0c723c74820819120fa1fcc2e389b7138a25bc4e047f380ba13143c8d0ad123d1d8e83f82a88b2b1d742ca8790802f005c1b9896b008a1d8c43f866b0fe6266c15447f3856e22ba3b1c373002e21fc31c896b008a19ac2d98085056e1d8a00bc3730c7225ac02286510f321c94335862d0196268435789610fe6082c83e875d023e06440af84a5055224942da8595002e29fa3f9c66b0fe624ac4d649a18d5e25ac1598639129a273a357c24f041228d21b9c22b06e513a623e80cf101a13a220cc2bb1c490ff60c9907c86e701144b58373019e130419a841908460ff400d441992ce18e432880cf066a13043cc872513423ba42a886af083203f405a89a3823e082c4e749a1819e0cd42608dbd049e3ba407e8419016a25f609b801a86e70dcc4b5804512fa18e4022866b12ce3d2c042899b8b6a2a5a4bec2b712fa22ba3a0c0cf066a15447108f1d021e3bc21b9c96b008a18e432887990e4a0dcc105907d023e06443a043738986033c31c8ee9064a3cd41b989ce9333011433588230551265e537845914d926565ad8b630b2e2d3a4b7c3f512191f9625489a68db31f9436c48d391a62b4c2318a4291a7116c52d4845940227f481288d290270114067884513b62654409484582860c9479a884490270114335896f10252656389897d8cee1cba4bdc63912f301145c9496f8b6628724b5c639008a19443cc829b143925a631c8b92921b017448649678c72410217bc3f921320bda4b2ca1d12c318e44a6c0452081250e6c98988925716d415441978966065a2ecc5d9157d24963358f43136e0acc154491f8f1a15e4657454b8a96082a035ca8f00d62a4a428c2b7056621422a5c13d20f9051e3268146813f193404f405788be015a0f4c54b03d1036631a80d88cdf1834337436d897e0db248cc4b91dc9243e25b915687f7006483b409d80960272109c62d04250a961528e0884e709cc8ea433587f60cd2486c4a719811a5e3238696921318bc8e942e589560b92483c4a7239116662d885988eef19ac3bb466f8cde46f247ec4ad203123962d98f3c911b2554254896e8f831f0422f84591119214e49582b510a5235e4dd82b313fd) (ReplayFast.packedGroup 6 0x3d61fc82f70626128206dcf250ce617ea06bc9ed065a27e200bc0d7002e263a06bc01701ae036c11580f505ca04864b684af10c103d600b898901b6011427f86750279036e00b80db131201146d340db808a005c06b80db024203d41fe829a81eb050c07a896c8287050c14dc94504d70adc4304143928a0acc37d89348243005c09089890cd601142d988068243048406b80170286250415b83fd10b9050e33b804509fe04f60cd8d6e8243036c3358017008a048409e8bc7010a200426e863712aa0cb44af413d81ae005c09e8941056e0acc42e8fbd126504f600b8045033613fc0908d6e81eb250c4c4832d12b9036e11580d7808a005c06b80db01ea20a47f980cf23ea252207ac4a50caa03d43cc80cf0e821db42ff8f8f064a3ba207ac6750e5e207a06dc14301b6005c335804501ea0aa42d9813c81eb036c00b866b008a03d20a1c0db01ae005c33580451fe6033c8fa894901eb2f1c2d9898881b7035c00b80450c9a036c0a182a90222251c135845f127e0adc159885b1262032c78e8b93197a03d431a838b0ad109ae49d82b70566215c49780cb1e3a2e4c65e80f507162b6a0a1c6550f321db40a1900512ed050e32a87990eda050c1358945056e0a6c42e426b8b8e032c4868611099625041598ee71265050e802896281b7035c7f986770e82036a06bc017008a035c41788091b86033444686371de2050c22783251ada207206fc85110a5035e33580170242011406b8bc71052011400b80d70cd604845e3844f019e201c77083251285035e06b8017008a037c13582b710b6215442e805710ad09ae49f89391282015c49d40df81ae005c0908045019e036c23583f71dc20c944a28851056e093c42e8f3500aa18cc3ca901f0c3a037c48a40db802e011406d82b710b2216c177885c81b73f6c361881281af035c0228017019604843358bc710522f1c2278dc301b60c9440040d7808a005c06b82b304d60c1c2ca80450d5e0c1e49789311266015c49642a99d9a258a135c0cb09863ba41928dc3002e01140cd8f351311035e49c80d7128104f64148bc6824316cc2da895881af24fc02b893b1b8624f47ed845923fe35b41948936818321bc25384af114d02d60c990aa810719443cc879b0eda242200bc2a90106005c0608373045622cc5658b13095e0adc6b48639008a19443cc8b250b6e2f3a041c2a90182005c1b98083110e02d406b84230c72011432887a30e761e5c38e87990eaa1c941838ab5138e092c15d820b1abe434c13582e31baa048407b813d0e1e3c3c5ef4307808a064c849914a81af221c31c80450ca21e5c38e87990e4a18b44568895114e21a422f84a70cda092c15d820b1abe434c183826b1baa028c07b873101ad02d631c80450ca21e5c38e87990e4a19340678ff323ea050467688b308360cd44e3855104960aec105826b023e034c28680b48837064c83e89d281070dcc00b80c10106106c4594423895e12ac55a441b95fe18e40c980450ca21e843b38acb08be42aa041c2a90982033c6de83350a1a006c21180fd01050aa61548017153d0aa68e68017153e106c0228017018218e432887990976137c15b86d10552184c3b68b13237e2b2a26fc76d111222b444a840b8b76102a25dc4e90976137c8e68a9e89bf0adc31c80450ca21e6426f8a87152212ac5e744df819e18e402286510f421d9c3cc876d02861b0c19288451fc2137a274c639008a19443cc876d111222b42dd851b0a1a0c94194842510f5137e0c98fc32101106e00b89ef143216ec20d84df0ffe27fc1968639008a3cda26fc41b002e27bc50c8639008a28243c084bb8976033c77490c3101a3e4220dc01713de28642dd8639008a284420d89ff09be282423580cf1dc20c9479b44df802e011431c8a11083627fc2dd84590c9e1e643b6851b0a1a0c94194842513c5030600b8639008a0dcc32887990e4a032c06084c500ba058c08f820b1dce274a060c017153e0dcc31c80450ca21e6439280c1002e032c11a811f0416137c2dd81311395137e31c80450ca2030400b84e915961e643b6804508162c4a060c017153e137c6e180170c72011432887990eda03045798ab50b760cb442240c1802e03042dd8b12818312a426f8dc3002e18e402286510f321db42ec845f157e415c04280c111ad176625484df002e18e402285d91b8618e402286510f321db455f80c11376235c8a040c19b86093c78c80c11f0a2b1a26fc017153e18e402286510f321d5426f8017107e2b5c8d28af2907f18e402285d988362c4a26fc639008a19443d08767002e20fc55a8a751556176425484590196137c4dd88d70cda0212422c51b15e520fe26180cd002e2a7c8e68ee9064a18e402286510f321db428d8b1282df16e48fe908121c217c488b820f02de37e23c0c9ff08aa0fa21b9c017144501ae15b82b310d9005e3c083730c7225ac02286510f32005c4bc806b0b62481a035c66b0a1e22ba00bc06b002e18e402286510f321db47f987628f0301ac1b985c70c9a0ff43624373802e01ac1b98045002e01ac4b587810c7219443d08767107e211433a85b3115e2bdc22f8dee908b20fc31c80450ca21e64335850f108a241c455484592d21c4a41fcff3008a20fc2d98ac4907f3fcc335883f056e483c154483f9fe622623c0c6390ca21e6439284c500ba))))) (q (q (q (ReplayFast.packedGroup 6 0x355207cc4370021010e55c858c8023010c8e08011008603e4121858d0b7a174416040f985221a342de80f90366068c14d81030cca187c14b429b8b7a372c31382978c76169c0fa82c081f30a443c2404381f20b940218291197a040c14b829a85cb0b940218011052207bc75c8f1f0e0a0fdc24582f1096602f2172c04300220a4465e80c302f203e47bf8f15058a07bc2e081dda32e169a0ddc24f07ad03e6021824f002216442c582930a06190465e81ef0375010e07c804303ba0a6e03083c681f30a4414d804303ba03e414e8a3300c20e2a07cc29b00860774008811d073607d42e0823b01f20a961088d77232e141c6cb40f98b82084412d80f90a7a036c18681408537010c0ee801109160a362e08114842305e42d34207833205020eec011052636247be8f7f051a188c30f825f02063c54108830703ea170410340438b220a4c34480430cca1884311861f1af9010e0ee80430022162c281868905260bfc0d9810321ee372c18385470b82017c2d583a90aa1010e00881f50b22068c14d810300850a6e6e586270b82169c2c585db0481084614986890609077614881dd060a1a242c841dd83ba108c2c841dd8b2207d400886890cb203042c5825b0a0606ee31580f98a06170429c831f0b55023e65e82d8802707e415840118026004400ec2910d1a09ca008c0130022023c148868d04be188c13380c1034606dc245801c81830a441088300811f0044148808f034606cc0db81031d2a28cc172408f85221e1400940118522004c3468273002100766f180c08023004414880f90486004a008c08f0536004c2c0801d0021023e009808f048606ea055c0ab03b22652055ccbf0156337a0ddc68d05220bfc2278db70c46372c18281b30c3e18842c085570b8a14e40ee8e07054a07945a685c91e7e0c8c192877b0376296a047c08f05cb0a4468d40119b6e188c6e582910d1a377c20d858104861e142e281a3036603ac15281f9169a3cfc00a8cb716be2ec46158d0f214a004469142a59faa017a0eec607169902866818c2d04ca329a047c0130b02007614880130d1a090c3c285c51fe206cc08185df1b9618a431382a522b6133c0ee8205078a2d3479f8322802702841488013012e0a72009c0a108660074177848b05ca10cc04b8047011e01bc0388b230bc6004a21bc59108670a4417b40c1a18a0462050c0c10086007405085911aaa419459340438522010a211cdb50b1503062118341018239bc24540c1889e0074060442385ca0074532841f8522050a172d12105c9106e7138deb05fd0b9600e82db05c9023e14880450c9a025c14e808e81f30a7407c43f785220a740f3848b0e090f5e3248274878f06dc2458a3307170a446924373896638ca00ec01d052201148908d1e86c71bfc6cb88e085ef1a24139cfe71eb1084612f8273022507761a08d81078e3da20ccc7d5033107366868fe916b906ee7f78b5c8027004c6aa414988663452084c0c504bd007600e810914d604240a48ad10376114c57741c9972e13ca0ddcad1116e12bc0dd8f3b163106ee1fa8aee82932ca4084c291053a3594243809705ed0076148801d01f3122c5198d1a803b0a4400e80439b6a162c6c4401d8d120a4400e90f7049a19143c5810301e20c1413f8f4d0a6219141268274803b0a4400e80431efe155c455887d1132228445783f511c9010e05d801d052222d472b8d20803b0074148868900862ea40848f1505fe373412f84d10c52189c71380f904422fcc8c184a281f3367c6c887c50945010e32080431b9a093c06186730c56101429c4043860e44ac07c829100a6190434480430186040c1828673029236441b1816b8636128a0a4ce270aa9010e183912b01f20a44029864104be18a431391431b22128a00ec01d01763ff41488d20803b02ec34482910cd60dcc6e6824f0206041c0788109060a08c420f81ff1c4e07342c5838b0b62052421b8d2b186232ac6648c8516c62edc0b581dd037608440e4801d00860f5c1b48d14829312ac0a4857d0ac624820a4cb3319062ed40a48ef8871729a405d838b1b2204f21c5c52d162e157458f43738d120a441b9838b021200121c5c0bb05220c1c1b4858b1efa188c12f81071a3e1fe421b8d2086e71a2414883730c46196412f810702120c1c1b48d1f0ff229a21b9c6890522162c331430780fa385207cc18f01f2150a172ca23060e0b9219acd151956148c6954307860e2c9c2278335052236dc3118ddd036e0a7401c821f03ea34e427b848f031e09b219acaff01e636e4565845115d10c1e59382910912346a172ca2305ca2c9c14dc44f01e60a443448db91b6e3774311825f05360bdc177c2ef148a28ec2288a4e85ef0a440db870500710bbe1778b6d08a62b5a177ca9b15690b9659380c18182049e240812681832c940608a64827b1fe468f40c1852204f47bf80c10afa238a060c689052204f46c48f7d0c46097c0818305046202dc24380c0827b0a4409e8d1a853703fc7ac413d94ca155c1488005090e1a2414880b702060c141188b250183030409e8db905362b5c55a8af30b6e0cac80d8b72853736e4344829b1b7613b209ecdb9052216bc340829b156a2bcc195844702790a6e2f887870eaa0a6c38d8aca85372aac7c48ade8287347c5ae837f1a1104f61a08d088047192c23880e50045) (q (ReplayFast.packedGroup 6 0x1b8c474839b0d8614ba041c62d0106183c3068bd6838f071c38b42078b7616dc1034399865a0e622fcc55f23ed09ce1fc827283bf093c0ef439b8b060e6a0acc50702b10f8e15b8b3487b71bdc2fc421984320f8a1e4c3db07920d2a309c45f19510ba605382e88c0f2bfc02b8aca8bff16ec2db8aa28bb30a2c1618ff08b4f22d475889d48abb15742cdc63912d9165685784d6853b0a4414e458f8b8207bc76091710d7e07721c5c66f071515f61968329147d0c1e30183071f4d11668fe83bb0b92438a07ac4b5026e03d21ccc62d07321e64327860d17390e663aa857c86271fec7788ea506260e621a4c34908b2118c52443498692294a22dc28b05390d2622d8adc84db0b1413642278cda23420bfc3ab1fbe12dc8ce822707de01ec059411da2da1af41a4917c81d3047408c817f01d115fe30686b08afb18543be45698d7e0bca2a5c975141a22842a589c28ac726fc5028ac9120a03644b6455d904626fc53d8899120a2b3c33682b520d9151e345916487170e2c042453d9d622202297c9051236213c47c857f121500a62de85d10b0600a2296c66d1365148e297900289ef15c480244eb9dfe3eac2d444e9856e391a26fc3a500fd1376865877a899f166c80244cb819606a4148830503fe3ec225dc2b30e45120671b8a9c8887110c2408916891f18e41258b8c890316e490544718b8a08f4302403f852200fa235c3f508a223f2226cae31585112e0f2875c888f16ec53b44438b76482a220c8a9112e114444f4423884621c415a899c887f20642d98b40887730ec38d4437a16629aa19cc32107a50bf617e8338886718bc3d54427863e006a19dc6250a0e0cec2134423856e0acc435431f84120c7a20fc01b07621a62179c17905e6006a1fbcae908aa2b2a1e6ca0d08aa28121c5c60f053505a61f78226824b1fb490840f784160e2c6af40a382d2028c09286eb01ed0f1e25689b4878b267c15a8872873717442818fea8717079408f91e68703267c125894486ff0cb461e91be86f71bfc6cb901c86eb10141d884a086c301f4696435f868e129c7fe88628603188430f832285cb0b941808b1486bb272450a82bb13010d4e003813c868f2b3c5bb8aca80c7018c1ba83471a85018e6aa80631a810d1e1b78d4a863f0ec4191430d86320d4c11343018b6e16ec55042fd85fa0c04561419980320662184c56d00ad0c06193832b15290bf6194832b14f10bde33f866485cb16e42db8a94854b14343dc429b8c5e36c2139c019096a0ec488e425b921e006a128cacf08be2c0a103ca8908be29da0cfc1f5054906661d887e682f71b7c17e415987523a1a089c3e70b51040e3178631158102ae2e58b0c811f0ebc750401d858e173a008c291011e0074008408f80220bdc2c880611a3d00b637f844a8023004437b802c802300b414880110d1a3f1c12187851fe2055c0ac8f69033e08940474011802236e4016900f005a0a4400881a901e6032c17781131e3a16442208206805b00446dc802d00220266884824d206e1a52016c17b088a00b201ac0ab192d00b60cc80f302f60a4404c8251005a32f412f890f0aa100b62c7829103aa2d2477f87a7052200b41728e6d020600d2128c17b03320a44008825b197a097c12888df0b22050417284410876044c8788f4684b700440cc835f0a7102660cc817b0522004412d8cbd04be389c0ff862711be0f3477f85910282360c04c82e484b705ec079819904b63bfc0ff87a70799096e079817b0022191c0ff825b1cee46620ccc17b088a0c040cc858f052209ca0ccc0f30602163c0bd8309067a066414d43098b1e07541488309169204f4016430983fe171c061909d0af23382180c17b088a004414883010612097a180c5910309090634980c30ce105ee0bd8011221200440bd824d21ee40dc29c417b802236e40bd421d985233fc1328ca2840f0d04103417b861a05ec079831f060208741488cbd04be237c2c7801102820b942a8844106ba044c0d1824086030c3418f817b01e6096c10e80c3052200447d686ff06ba090421f84431021087610e8341060102661f682210522004422081130132068c03f431f802203cc186817b05221644713910b063e21d40a0431f8682107a186c291000a05ec079830d0522163c0ea8b4900c20d041a38d42861b0044184c0c304b621da17fc35f030905ee0088db9048605ea178c1e91a3d08fe32386730aa905ee346829100220c1417f823f21ee093407282c9020605ea11fc0f306820a4411f868d060a0014081814105e2346a11fc68d060a0bfc008823f197a040c075830906c20fb42c686028613134c226417b8c9609fc0bd86931f521bfc8c5909a85e32d741be8d0885cb0bc4172838106f62da2183c5bd0c110c060f4858d0332051c016894f19762972178c2e51a860df45ba422f845e01fa060c019067900b60a388e68023030414882f70522030400882f1012e00b2178c0110f7e032c14880c1002243dc12f809704a206a417e8117a312045a060c01105e21a2406042f185e200443df868f01810bc600882ef852206a48f442e59a822dc41bf8d54818306a406580c0802303cc00842c18ba244dc2758ab88537051c53542978d4a3d3417f4273997a04f40a041098aa2042207cc68906110046008801d002203e4219829104e61a3c2458a3300c2) (ReplayFast.packedGroup 6 0x141c1c942978d1a1ac414b45639c5209e22aec0110dce44222a9c5c1076205a4197454b8c5e1d22063c0c704e914be32286851d12199407883a88a533774245c48900210ea612691ec816712dc05943238b7e0c341d4832285fb0d0424582fc8a4f2a941968ad085fb0bf45198d40899715f481644c99daa3f7c8cd91130396062400a44bd8b7e3b541d5816888532c142548aa4884b1f3c4cb4417866205641d489248807100c90e43458b6e12b41a2440d82e644da1fec63b1699033626180cd08190cee2e2833b1e0617d42d28f951dd10f8603c807b0bcd0f6e25689f887a3154c2f042ff8016017417f84c50116005c65783a507520f6c11e83d087b732bc1d483a500ba13147c181ed07a300ec3ec42c183d2140c16043998a061afc7f542ff80160ff417f438983da3e0a18fc12d056105a60b485a485ff022c00b85bf00161934362408b8016022c177c68d0995022e0458011001619341ed891c8117022c34684cb0015022e005808b040f1a3c265408b81e60e2404582071c3a113c008800b01c61cf41cc8291201a0bbc281882505fe0e4418f408b811619543cc876d0712002c2ff8b7f0a3613ec192831e81170e2432a87990eda4014045432f89723e4c197431f8b8200441488825061a0c7a1ccc08b1ed620a21c4c35700150e062aa83890a990d5e06581a91e390d162648398861b0d5c186428f8a1a0a3a135cbf3195d05be834856081bf1e843b3879f05a61e643a787bb02dd022e3038a9e80d71bec54c400b84d61a6c04580df0016005c1278344801709ac326808b001601ac3488fd480d7022c00b80df0a0609ac0058fdf23363bbc2e481e5033619443cc879f0e4a0b4c1f0806b01ee23441e889d480d71c940358a2710e6267c1c08ecf05421d8408f913c87c326444a288c507a316dc800417f8c2a360a06fc00b011609ac7f286510f321db400b85bf01be05fa135c26b0016022c00b91a10db909ae045801700160eac89b8fe50ca21e64392875507a20f841358daf064a0cdc1dc856301c61fb47e7854b082d0f46045801700160eac89b83370772027c7f286510f3e1dd43cc87250116005c00583d1084a03dc4e189d10a562342212c3d1013e3f94328879f0eea022c510808b11b614ac50643d1813e3f9432887990eda25d44c684fd0116005c00583ab0b7e149c2e480df0b4909ae784847904d50ee61d584b70b7e0ffc7cf8e691daa06241e8805b00fe18ec90f423989fa149a099c1ef02b9022e04584250d3504862df84b7066e0eac4879193003604cc3ed86be8117002c008808b0c2218e47f2819b10c23a04090896d0dca20a432a87990eaa104c05b8291197a1ac449a842920c1022e5c980f30ca21e7c3ba879907720044005808b15fe248c459898f1596218c22f8239164a16dc7678eed13a60c941e24239969a47042e485830bf22c6a045c00b097a19dc33c808b0ca21e6431782390b4e3bac79c44bd8ca21e641dc808b097a1c943b6800b0b6e26442e383370756037c4ea85ab0496079415082090d69022e3468243169a022c8ed44bd8cde02143f688990d762aea212c44500150f8625e8e5e878b00442e383c487930a447f843c582461b821dcce6f00150d2e2e490ea866f0eac8ce83870c4a0f22135c3ab0b7e0fe474083371c62444c0c48768847307bc75d83b90695037e27d8daf064a145a045c5d3007d002e00580df001609ac0458017151a257444589f503260adc8a582b905763aec4d9408b8016022c33b823912ba3dac54f4239811619dc70e800b11162a6415a8503136607bc0f1c24f233a0ac41d8897c811709ac34c800b0b662a7c2db85b300220b6c00588f912ba17fc31c828d0ca22a643cf81c309fa1c243ba852903c2078c88a820f01160f842e687150471037e2ba88f88017002c2b685730aea037c306434583de43ac2ee815c81bf0044079800b0aea0114371869b073614ba005c64d04d6157400b800b0b82037c3488fd880d701ac1e240df8c9a157413585bb1c3a002c357801701be19443cc876d0a1a146c1928329084a0d12387ca21056e22c21a2c14123860d12357c5bb0d333d241c5400b84d615742dd887f07161a64307800a8d3316ec32887990eda146c19686ea8abb09ac34c80f30b76002c27d860f09fe194430387990f3e1db4169851b065a15743578ace8d3309ac38786990e2f1ac400846998b7638747f286991635002e2dd800b16fe18e4414470f8022476c14684b50b76387437dcafb00ae2b22146c5d1219d09ae135828d008a15b42ad85730aea23d446e802911e50a361468017032e09ac2e0866f0c9a27d44ae888b11f22a8c2ff8639056e08cc7158e3b1c3a35bc7998823037a2a6427d85c9054a469c753428d8df609ac4ae86391ade13fc1468a9e8df73f4c2ff426b89f209ac2b685730aea1836306801684d713e400b85c1032e16ec13582a5028e0ca428d87730ee21db43a9879f0f0e194431c8fe520c22214281845884d716ec411838b0dd60cb428d87710f3e194490c863904d51bae44c82b71409037e00b86391fca470c06f46df91260ad44dc44f980221a3c0db848509f11af619690c68d63160c8e046afa29e47f234cc4ff001515ee2bd88cc882b0cb420a457f8c5a1ccc39a857f0ef91a4e28185fa8ce716ec19680828c2b088c8a4460d924e))) (q (q (ReplayFast.packedGroup 6 0xfde34486650c46097c1fb80f9019e2b221fbc68901f23d4c573868901f219a42ab82cf0022161c33286210c3e0fdc35446cd865a406c20a46a980220fd458f8b0d15f616dc35487730eb610543668a988d53146c802832d16361eb454c43f78e361d643b88b1f161a16dc28d9005065a2c6c25e8a98859f1a2433286231c45010e021859081eb1afc1fb856f0d522ba42b786d9002e1bdc07a8045079a0b3c45046e186621a5236cc6d9089e0dca36cc0e30d7f033c0798f8d002d1aae37b801681eb1aac07a86f7040e005a354c0450c6e2e4a07ac0f50d52219a07ac6ab045603d431b8455008a2b2c32887990eda1d8a07ac44f01ea180e45084af156103d67528f090c060ccc07a801a8d571aa405140ef988e34940778bfa8d3f3ff457c44419b46110431246618c821982345c62f0f6519de2dd86bc8ceb009c328457d846615f2301c3f90e420c4a2fbc4611745176e12682ab0b9e3d3c09b863c867f05b419f4415895a10520ccc4050331175613082fe85170a2c76c45c38bb6465201fc67f007d00b6200802c8afb16e42f8430d8a0e0c321bfc4ad06fd15063e1907e8a7f121c69c450985163492160c2c100c104ce345813288e3093c3428133826617542384459851215f2219c5b905a61d443b88bdb065213ec22c43a3859a434212ac23d0dc104fe0ea8322826b13fc21940e78d5e022a06fc4a901bd026e62f813f1905016e2b082aa801f3f5434580e7001e12dc34f805b026a19dc12a809b092a1b6c29f8137204e170c127801b1d7221dc29d86030246163212ac00f0d3e07fc12a425d94522c140c988b684ab19dc1f7800f096e170c03e80e70136125434690270c0604dc00d86b5024642dc2c640e7801e07e434f409b84123aaa007c675075619dc24983a70746125c25b82570bee42bc15885410a7e016c81c8fd50d1a1a2c00786ab0a86192c07382550136142412e80071d311aae3458257215e17dc346800f030635ec32585090dce39da33bc677096e126c2028e0500351a7e2e18ce08cef12dc7028675874e006a307c6bf21d506560ca90aa8b6307ac16282ae8a27047c15c8fb28647070c65142378c8a401a033c5b7046e26242db8ae500ce009c2db8513064619d43639110864716dc5624067846e16c42db867700ce3e3437b869501862c4c1c9825a80cf26144b18971128222fc2c0845500cd08de2db8261046e005c2c083230b6e287431c86530f461cec2db86770bdf389448d458185723aec8bd43238b6e15ba11bc3570b6e144c31c85b10bd219d45628b1315ca22bc34d83f500220a447aa8323046d144e36c86e50e150c8e19280b704be18a431383230bbd129e4c8898d0b96263a247c6851ea50f6e0fa821e83b32d8c0ec8cde83c308cc2b885b7179e1c1c39981e121f638921e3c1d519450cd619a8ca281130a440444335a1e60cd2044c0190bbd00ae29c825e804300ac1be80891bda0082123c581048d0d7e12b8ed6867f023472e402180420f3a135c047023509a615d86ab01ed091e3428f78824b097466a40c7874e00ea051c0a3024a0d5c83f40a384d209ac1ed80c71516091c092813b0cf2005c41785930c7219443cc87970e4a1c7411483c70576123c6af820b21a6028c8a54229826207bc114426b867e0492123c247024a0cfc545424784d61a7c1358575048d09ae01382ff10bd09a637b8124844304bc2039112818f1c5406341bd8c8a41d2063c85f018e06f42538912837b2414063c0c7037a129c56741bd9606031e063812520fe1c8c0d891630cea19e42b8882b04661cbc110873106ba389439987350e6e1db438f82d30a2617bc27d860f0c320d7c1348641195e06f41d3826b0a991cc62b881250cea19e4253916f1c4a1ccc3b6851309fe218a063c12520fe1c8c43c8731103e031c49d84a7127d1cc645d84a71179031e092907f0e4608cc2b8872f018e20ca397c3ab195d1c8e02e90a70c8a0934144861d104a0e9c74e40c7824a41fc33a84ff0a261db43c385ef06be031c4b684a71301144e659851287b742a41ed89ec878f1c8c1e389aa8e47129c3f240c78c8a402412680c684d7197441242218e46088413547239caa3e0a38ac4a522b517ee10485fa8d83191414486631942377a114c2290d811c2626180d11dd1004e127812d002642b237dc6310cf51b860f582048dbb04dc20f46bb9c5e43dc14281f51c1205ea161c2c31e3e43dc1428f4f03ea05ea27ac1331d7a08b427a41499a520524618442d9a0633ec2168d008d6b093c0ae421f849e087a29ac68b096613c2232c53521050dbe216836f1f5e1d143af8464827f04fc5da46af83de3c7a350c011002d1a6623b85e68c4b1a1c56c461581e24292308c2950d411106320858a87ab292427281e914be296c5328a6b09fa0f52133c58104cd0f663e0844087a3022464340318062013c1ec8e0e8707339465681d916cd03261fc83d100360e0c064433b86761bdc306c08b002d0cee19d83f90a0619248ee433b86762ae42e881f50c050cee17f858301a2130c19d46079dae189c8ce45f98c623aa22facd9120b60f2a2f3c6430ccd178603c806d049117763438d6a843f0aac10f815c8b9b18bc31888fe8b4f01fc731818123610c1e3458306884f0c34213457d8a5e378a201cf4f0d4a0aaa048c09100bd095612a84028727) (ReplayFast.packedGroup 6 0x86c59d81f3009e01245cd85c1000200ec28383b30aa50006215800d00120004032804f009205e400d8169062214745df83510e8a1d1c6cd86b70f062e1421e8bc306ee0f3a047c4970092013c0268015174a07b425c808f0fb10a7e11c812f210e0ec400d42398472072c19742398972456c0fbc12f003617040978179025615a42a9416f87f240a200ac0150b8a441200ac0151082012c027804d18ce314c0fe81f70b423ee462a8c6d0bd6316c32e8c6a802b05bc33e8685053e209c095812f002a04c402e880b04721fdc15d87ee802b01640bc85a50b56005419742bb80ba012c026866d0566210440584a90f7616e43a687511c2e1e4c30582a0853f05bc342805d053e209c128c80b0262094214fc497065d0a064058251908208e641e804f00920ef43a6873f1c2e16e4025804d0b3a1fc43fe8619193105be0aa8e4a82a305442e081ef02dd071e4238141891603e2088c3a9017303c46f1409f813e2c8414490090a5e027c5908645049a4024144840304fe029400d86ff0c3a03b40788667072e162a04fc6f7004e0b0c586870f11621a5435c839315921cb458d4085882e1a52035c8b10cda1364005802709560ad4167806b14421cf45f78445163d0156326808b0016183417f808500aa130c04f85bb07f237dc192911b022205042b980b90952118c0e3865481730214326808b0c1a015400582ff1b7e0fe46fb911b022205042b9809f0b760c947e880b90ca1071e3cc87a10e9e1d9c1e0908100a20644810409f8016015404282ff0c1a022c32683f91bee446c088809f028104462bc80d783de17041c38607050216a204fc00b010a015404582ff1b7e18341fc8df701ae118c88d85c10af205e42d285ab0b920794088823913ea027c4d7875d12b5027e02a800b0986183405e808b0c9a027a088c9eb13521d744aa40d780aa15cc17f8dbf1fa219443cf877514fa255c06b852b11dd035e045800b0c1a015417f864d098602f4542809f86761a4202ac2ff00aa2a3417f80551576021481880a30c1a16ec57a809f0ae617da04fc147149a470c04f4055810a015406b80570aea15cc47440d7810a0bfc518805508be15cc309832b0caa185c3cc876d0a2d015602a808505fe1834005808b01ae28ac4a9811104a20364475411188c60bfc4a98d630f461cec3cb871d0f3e0b4c3cc87250c7215cc306859314e6044453b85b7020217b41a589a68223470c55c844b134d035e088857301ad0446042860d028e027c23491c31471035e2dd84630652195405cc7990eda467a02ac0a3010a0bfc306808b0c9a280c06b811113d224ec4ec85bb0172170431c857300aa194c4fe87990f3e1d3c21983bb06ca2802088c2ff011627d4306808b0b7602e402b80550ae6051c04f91c313c1035e042808b0c9a280c05182ff13da035c55d89dd0b7615cc5d14085810a04440e382ff011627d4045829f1409071e0458195010a0bfc00589eb23fe281c4fb88d500ad02160428111a3fe002a080c2b31abe434c20c8700810b065417f80850aea040421288ed0016183404583731c221e643aa82ff0aea028c316852d02220acc3be85111f9e23aa088c2ff0aea231a080c56d0aea156c051862d0b76071c080829f1576478c3cc81110f8e1df2088c2b31191040647d81c70b76028c306864d0c5a0cb415d88cb056619ec246872b0222117c0808d5f24362b5215dc66d13850a7e31b91a508aa3b2a0e3c00b0c1a022c1b94085832a071c05182ff0c5a066c32887990eaa021421282bb0cda2f1c4ae8a7b15023f3c1fa829e85770bfc306800b01160fda128c373134d0216306800b011616ec0418085065a12f20e3c2ff0c1a002c04582b3033619443cc81c70cee10520e3c2b307ed06563068195038e0aec2348323073609444c0896d06122642128c5bb0116183400586390d3619443cc825105661af420a42518c1a022c34d800b0c72028c2dd8251010a12f61b987c684a3028c2dd832d010615b412886a688d316ec70e441586e626fa191c2bb05fe1b8c03542bb88d2002a0e3c00b1b860654306808b142a281402b855b0ada28841cd8a26832b022c17f89f5001611a4191808b0c1a164c17f800b014610547f2895d14f62a6422f8dfd0f321e5c3d087a30e3a1d9c39d83f70e4a19b415982bb21a644c46af868b032a071c170443b849e47aa20ac64d011618341cd86910c1a17047dc800a87ef26cc1b9c24f09e90c8e17f8a8c859f1ae400540918b8a090c0488784858b417402f42ad9692050c47442ab91b221340c9891085271584156413fa37e185c20a40f985261a2433480f90b0e004207cc3730d120aac1fb82cf1ea603e448d877f0ee61d6c079843a81f303e46ee81d507ee04fc1918980827f03e46ee81d507ee0b1434480f91bba0aac1fb82cf1ea61dfc3b9813f0eb625d438d80f312d910ee48589130e362412162c9890646246a155c6a907ee0b3c34486690aae0aac0798b1709fa1b949038acf08761452155cb170db21aa41fb82cf0d1219a42ab86650c3e188c31080f909fa03cc1b981ef055612f416281dd0b5e14543b9875b0e0e2aec1fa837f15111c1e38d8ace8db32c5c07983f709fa1a2433286a9059e18cc6ee86d90dcb0dcc58146d98c5e26444ea8acf0cda092c7b746a987ee1a2407c8f531bba25cc0ea8323124d)) (q (ReplayFast.packedGroup 6 0x279c0a780db0c82099c0a18a5b0c5e00544748951029e036c3208a69046616dc8a389a5049e184451f8e7700761e34518401594a6053c43e8a5b0326051c25588e901b6190403a81511f961cec00a41438286028a0a8c26714d1053e02b8a5e828f0adc0a340578a3a025c47489510386025c02b80da828f00444f34143824e036a096c12d02f1036e04b8a6b0d4229ac06d8097028d036e53585bd012e036a09ec23d0711036e52d80db00a903be23080ee82230c5c19c40f1812e18342de809701b74154005406982da083419f86fd00d10086013865501b603d401086750c6e2bb407886f70d2a180c57283930b6e14cc1c540f1804e195406d80f50cea18d431b8ae70a0618cc126818c81df118c55d40218042009c32a86750c6a18dc06d80f515ce00a404b40e384a60b2c0e7828281b7008c010c0270caa00841a486c301c5008635c80270caa19d431a864d154e1b9c39e400180020082069c0010431000e0008002815f000441a4069800201a204bc28701a6025c2c680d301b6093432480ae81b7025c069824d04be163474780a50c79025e126864504be025c13f80a501a614bc31e858a812f191404b824d01a602bc201409781a6093432280970d0a162c057c53104e9025e04b8a5b049a191406988e90022036c03c806d00f6074c123853114d218ac2d38d67015e1a042e382031eba21944f381e10a7e1aca057c09701b6093412f80d300f2074c298808f0c8a004412385e114d2119452d88e9015e1a0c252815b10ca03ba06dc645049a004406d8e3504f9036e32280b90cc9034e07880d3046e018406d40f1812e03c488480d3046e0a1c35c81111a4a28cc0e283d48223034c11b81e881e30a1c126825f018618f206dc2871a3d034e14380db01a60934015827481df07844f340db81a60a1c08840d3850e192432282f0812f0a1c04b80db039a025c06d824d0022011c00380d31bc603b40838e8f0b1a018a069c24d0c8a06f413f8e5301da32f204bc287012e034c06d824d069a3e3405b80cf01e239dc32286490b1a07a46898b6106ee03ba04bc0db00220a1c0a186450c92025c0a78e53008e163409e414f850e09e40a186490c8a036c2c68352812f050c3248287049a025c2018278812f050c3228649050e163404f8cbd0dee036c0088277066a053c02380971fce347c0839181060e009c2b582ab1b49053e14380db0279050e12683170d29036e06d83110d29036e34a831d0636006412682870dfe33dc06d864506d201c4023858d028500ae31385050055053625c8de4825f10041aa8bbc82570d842a1410587b60b42063c1f51d71031633f866881531a1475b409d8a324782032c48901f1015e14a83c6809f0a441e3404d83de1b7476b404b83de140c307815120d501263188e74807715c419690c70f0e15f2004c2f90dad000600080090f3200ec33a8635107218dc013865510421ae440a845f0d2e209a01dc7df00121e6400087e90c7219442ba883080130124004824f00763b5c09b804b197a00ec0f7824f22e23aec2e084e3051e08b41768fd8809700ec1c980c4809300243f887250092012c10580648013015c405803b0b82012416d80010c9a0eac19b8fd50412444c76a8189009a1a441dc81cb0992135c31d800903f216a2026c03b0756013c0268d8d03f2333a02bc8310e9e031c40a403b907a20c400080450075012641880490ffa00040458027049a1f7c01d883d00ae21047b08dfd0c6e20e4365882080af00040458027007620f434684450b7a07144058fd9104e015c40a40498ffa000402580490f321db43bc80a910821a3400884451062022c756828521ee0a5c04e85bd01ce3ee42b1809103f2014c5c5409d8002022c40185bb0139031e02780490b760efa054c7fd01520004045883081531e643b688310b6e02760008027049a3c6428a883909f60f5a047c649015205cc00d403ba00a3bf47564001908e00040e3803b0f9a1fc43fe82b7013a209c75a8193011e1bcc3f487390c8a0a2417182b90bb61a7204ec0010f9a071c3fe82b7108e013c02686870966177405e880b106220f4258881a811f1f7c0e387fd04c200043e682b700761fc442384ab1d6a064c37a86f30e723f2c42086850b8a11c40078fd9107a202c40a866b0b6a1bea01dc0010f9a0a644238001011e00ec25a88270d0e11ec2ee80bd062500ee047803b0566211c0258049104e205425984af013a1ca4379814d032214fa04ec8470076012c1058d650fd1023e01d82b3108e012c024804d09563ad40c98bc10de21bb437987571c2e1ce4150861b00ca20543f482f50fbe1a147e5884080cb1ae43f4403b838e1ff200ac62f1685003625c824d0026082400d905f1dea46aa000c847038e0db400040098092013c0268ba500fa0fbc1f591ef10722f140e98ba0800300540258049009a12e40008131045202740b08b8903d600241fd85a3075a365a004c0c7123100060b78001002a013c02680a300121ff43f88831107a0acc40d40098b8e0eac5e64001802a000402580491721000625c915b104e0a04027882700120054024812b009a2e947648bb900022e6c0a78239011e0a7a000c8270972456c3fe82dd032204bc00a8009000208e414040098972456c24b829f04a100061ff84b902ca013c024804d174a126c5d68ba7020a) (ReplayFast.packedGroup 6 0x55c035817b004e00843cc876d0a2a13ec78c83d70dbd055e013806b024605ec01087990eda145427d8f190376027a035c0210f36009c316806b0cde1bdc0ab81950b76065c05186eb0f1d06560ab812314f5055e37b802700421e643b6900500d6048c205817300421e643aa89f5153e208c44580b5151a00a47c69109016e3c3c54040b58f421d9c22f80b480d70654346824305b6171401087990eda009c2ec90f7050a1c5c8968ff1102e055c0de805315763c6403589be832b1a3412185c500421e643aa876d004e43dc1428717225a02dc7f88817094a055c78780530aba3c64573417d89823ba2089c5c7238607bc1d1811302b213ac1d285d307e104f606d82210035048e17f869502e6171c091411b9faa05f434840f784c2002c065826100aa002c25f860d1cbe06ac11a917f03ed03be89d879904c2002c02a80830baa26cc07780f70cee26fa07bc479220503be3a5856d0af5038e130801705f6038c130801701de20dc051863901ee3bbc393879b0ade194a077c9bf095a26cc17f89ce81c718e42b686510f461cec13082ff002e0bec33c80e3095a23e420c89b281c7241420c89be800f00cc07282871426025c23a8007023500ce0ca8023033a36fc0ca80e50c96009c0d380331d32038c07781cd038a3f12019c1a7033a36fc0ca813d039a00cc509819d1b7e0654072802704e2073c284852319ed073e07280ee8067073c07280271fda25fc0778032839f0b2490b41cd88ea05ca09ec195027a1ab416a91ba806700cc0e2cfa91a49069e1438194833b44240cac13d032a06dc005816e832b36fc09e800b15ee064409e819500162b1431c845f0ca61e843b390aa832b002c4c4413d8c9a06740d581a703521bdc00b8195038a16fc3628caf027a137a0cac083032a28720e2c1a90dee020c0d58195002e370c0d3819d0322073c154863903ce073439a879b038a19420f3c01705660dcc38c89c8839f06a437b80830356065400b819122f21e843d187670e760734159837315ee42044d641cd8b020b8a0e2c5570732159a077c44f01de00541ff8f668363114c00a4073849e0714007804d0901003625c81310f6a0d3c0d8807303d6003426681a120e20b320e3c01101b620920e2c43f066e0b920b0c1fd02c106f627384ef0a6906be22f80f31589067e3178dd882c71fcc0be409b813601742628a2901961bdc0b18993023e12ec3c889d6833728a449488b7056e3f5419b83ab13ae243c0cd825d0d220ee489b8aef1642139434a8993213e092c1d0419b866e275c51482b70b8e151c90a82690d2a264a0bec089052200442ef825b06620f1200ec01d121e1faa00ec01d058e05f406381e6831b2dec1cb80148313103434a4173812e020a02dc1f100b5057e59484f7164d044e2e090d103de0e8c29d811281e3166c32840838c9a0054021800b0ae601540b980f10b220bfc2ff815f068206240d580cb1d46322c8cf81ff0ee233a43cf82df0ca2020c31c883a8313132c00a417b8b6e111a0b9c04300aa002c85a801500860044502846102da15cc17f83e913e905b631c894482bf010c00580d10086015400584bf08fa37040d5815f092a13ca021c0430022005c326816d02e605ec0b784c301a2370c778819b089e19443cc8725131206240c8907d139d06264d1815e82f7005c1b9816e82e7004450e4043802228740b980110c9a005c0b6816f019626242c0837322960b440c88f1d06822b14326801508c22a5c1938d2f0086112c4e741738566004400b816f06e6273a0b7c0d9131105b62ab82c0829f15140a74155839a0052052c24321ea1abc0f780931d72203c0aa824f04d9026e0c8844881230cac00a408f819e47d2033c28914aa025a029c053011e1c5c294843f09da1ae42ae8067240d023e044801b00a60b0c487809080a70a1487b80530a0605e405287bc80a702242d780530d1a3b1c12190fd007e2d32029c5af011e18f435280970036105c1268cf7050a1abc02982c90a5243dc0ee8443123a16240fc81f5169203fc04d86b908b6041c1ec8d24811f0a1487b8ff1011e05b43e5827902f6029411d819e82db1f740bc408fa1ee140c324808f086a16ac07581f503cd024614286bb012213b20b4cebb03de4174082805e8267002c50e40d984c2002c50e816904c2002c38988af02da2a5c258851d04c205bc28e8261002e18e42c086e3123607540d780d90386328c0c989cf04b204cc57b416f802e193458b891d244215fc0b7416d84c2002c38981690a3a005c31c864d02da2c5c48e86510f461cec0b7c5810bdd05b6130800b115e1c4c0b4851d0c72005c2c086e3035e064c6b48af682d3098400588af0e26005c0b4816d0aae1a6c1308ab90ba2470c0f281f522f6273c3008d5f1cbe1c945b78af682db09840058b0c82d318e4130800b0ca21e8c39d801702d21c4c2c082e082d318e4130800b0ca21e64392801712362c341198b171572470c0f28d5f139d059628e89891236013e0e1804e82b7171412782b11d8e090c1028155001e0a440484151a05e025a0a7c2232045051e385844c821b2c4c2e58b1681572c1c0558b0881b712e42e3805d074e0cc41e94057820e04347ce8b1c802b015c06d80150d0e0a5424386650c82297a0a1c7050b9d005604b8011002901d612782411b9900ee14a8698802b)))) (q (q (q (ReplayFast.packedGroup 6 0x17c07bc1e5099d03d62c986b11f4e3fc4181868d0b8a090c2c986b10c12155c2e4800701ea01f41f680f700be0794087810b09b903de341907902a63da417581f281eb090c2e282ef0d91001e0038b1880e7001c039409b800e026a078c007033503be003815e81cf001c12e40e3800e2c8206fc00706dd036e003852681b3001c21440c9800e0bf205ac007086d02ae0038422814b001c172408d800e0512045c007242902260038df4810b001c84f4083800e3fea03bc007108501ae00389f280d3001c550405d800e24a202dc007145101660038b2880ab001c5524053800e275a027c00715dd01360038b048087001c4c94029800e2b42013c007116d008e00388f68043001c4814017800e2b32005c007164d002608680aa800f002c0038029161a3e8c3cb871d0042273c00b80090dee26240e19203078e0a442c040218042005c0048023014a0dca011c00903de170400b802320d2093c76b804f025a163a011c00900420dcc00b40218dee005a00cc08d00d1005e00c80230016010c0138021000e00242e0864d0d221a0c014858902e612d414391091f1a030c34a814702f20bcc21387cb1cb6005a011c019005219342c480070086009c0b9805d00460a1c242856f1a49008600485c10012010c357800700aa00843cc805300b23c34388804c80b3001c01087991e960136003862d115e3ac44e74019808600843cc8009000e18b42de80190d5e014c76388af081e273a00cc19700860934004804d00860a1c004801904e6042200cc0431bc6093400485bd0052002c003864d00b20064283900b080a0ec420f87cb028e07b40fa805b04f2378466384a280b703b430a40598d2a010a02ac17300860214004404f80fa016a021c0290016001c4c48b0d009e0362014c009005207bc28181e28067140c0bf4029801200a439781208053001c0048033008600a414685c10016045402a839d00b22c5c7b087990b8204540038b17098e18b44e78f4524423ac419788ae80b3001c019839d000e2b9457b8f4500ed015600485c1005204540038033008636fc05185d7098e262457b8639035e36aa014c009000e00cc0218029027a0482014c033000e45ec00480290b9217440058007162e273c50e869b24420acc0bb4029800e00cc00485c10086140c00584310b4a07940f6822307620ebc02a86210c66191c035854f00b200a404180d901921c2c3f189ce8107001c4c4405980660154310800702de002428185c10b4a0ebc1d8843103da193402c406b800e45ec021864d0aae160c32887a30e7601ac02cc4b91f721a440d0894b00fe016436b40558012140c2e085a5075e0ec40198431044607b4168800722f6010c005854d0aaa0e042ab858306b60e341c28ea5073a19443d1873b00aa01ac0d084f30926154429b406b800e036409987031c4a261a02ac0070e1607d41c14033849a00cc0044045a33a07bc24c40338a060f5a00bcd25071e2d22004c009008a002c00388af00aa1afc56284af02e600cc07a8ae50c6e193c3cc87551e1e02dc2428f8d002e0a440448039036e045a019c00900160154011800b0012015400b868f000e010c23680331fa60a4404480390bbe106c0e4816506aa08fc586405d854a05ca02ac6bf000e22bc57b84ab162601143168ac508be19543cc8055152e1c348ac8eb10e26273c127804508be19543cf87750f321d540038b1301120a448eb80b708261c6c1f98ae50ce200cc1458b0d0f0a2624086850080ab01140038af7158a117c32a800715ee22bc3268055016a287202acfd50d1a046a004c6ab000e0154022800b162e1bdc00389892276081c57b882d02e60b6c09d80f3158a117c00480df152d002625c805d22c6071c06d800880ab1bdc17780168017246c003c00707f2001c02a80831eda002a02ac6b9000f001c02a800b037e1b3c0358007001601540df8123154601ac09180070116038c07b893881c716dc0358007001618342c9808b0246257431c86510f321e5c3d1876d0e4a1c7439d837313663c64080406b800e002c306808b06e6001c04580e701c612b40358673056605b409f865081c7039c003800b00aa06fc367800701162814159866d0b76002c02a81bf0c5a03c43cc877d12da038c56740e7800e002c02a81bf01ce24bc4de80ef1191039e00380e7027e194431c8934827f19dc3cc40e7800e01ae0058055037e1b3a003c02700421e643b6875502ae06540bd806b01ce06640ab80210f32009c09185ff1366001c337850f05f6222a073c15700421e643aa876d004e04fc073819900421e643b680270246067480281fb1e3e26c20cec123004e00843cc876d00d6055c07384ed0eaa401428a8617033a0454543845f034d039e0cc815700421e64013812301ce19dc4d941a78872104a0ccc15700421e643aa876d004e06640d3813f887204fa0d3c17b0b8206640ce815700421e643aa81230c5a43dc37b855d016e014c787853c833b129470f80a2833319b403580210f32048c31685ff000e0acc3be86f71045001e0358157004e048c51389f5068a001c1e641958d8e04fa0bdc12302ae00843cc876d004e401401087990eda009c2058a9e82af048c53d86f700d6048c0bd80210f321db4013862d0cde401428a8f1909f6055c0ca854b0efa2aec36886d5033217ea0cac123049a) (ReplayFast.packedGroup 6 0xfa019c019001a003c04781008053006400680ab01ae0d0c01480e30032003c04784c1000e025c6c080cf0a16430c6d38691027a002a014c00f011e36fc05a40238b8613046df83f907561b6c00ec3ab1c610066079800e802f01e46e8400f80ba007400b800f003243dc05b80070ae200a402a811307ea026402740198052001c0078571003a0154205876d0f0e1dcc3b3875b0ea61dac70b84ad01b601dc0218023049619b400b80831b2a0ad40138207009a17b42f883bb23c20e7c1ee804f0066002c2cb84b907fe126c25084c7023e138400c82a28067001c0078571003a015420587730eb6005c011808301b612b43368d95056a009c103804d23c2013c3a985e907760e7c3b687870bda172402185c1006607542d280e30b12189c30f81c3100a32c2011c01d00aa003c00385710bd2005c04184ad065a102c3b9876d0eb61e1c0118053009a093c2f685f11f0e47841188051009e024c09a80888047005c008800f0bd200e40a2811307ea1ba4027401d84260072010c4b7026e006c1988e6c803b008402e8023002e058c00e84b707560a442ef84d1027d008e01380d7002e058c02982b5011a003c2f480830f261dc4077800680430d5c00b400f80b2003c00bc04900b200a400b802700b6012402282b7010602342878733004201741438631002e035c041802301c6159459f4023849a005c06b864903c2001a010c0851c4a017200bc6f7002e004c029401780b6010c04d806b01460acc14c80850092032c11a811f04161c9439982e1004612b400b810d004101ae14c80850972032c041821300d30acc336810914c21e92024c00d00a6001c01480490c62065c051800d011a020c069806b00e61ea470b805b00aa12dc02183ab00d2082a035c049012e04c415981470dc201aa098c0d3009218c40cb80a3001a023404187930ee2171402a83ab1b5a44dc19280f581ea038a069c0490c62020c0698325026201542e284b707960e9c34a4147801a02ac159878d00d504c6006808d010a065c02a878d007d034e0cb80a3010601cc0984049800e034c005800d011a020c196805b056617e402487710e5603d40718ab903ca06246af804281eb085402e40d380b6001c1598e4e816716ec02a408381060154043c5bb000d020e041800f000e16cc005809b01e1020e02c85b7000d01a608f837500d2128202fcd1f02462d72025c4a11ff21272012c5c719c1003602281970026054c03b805b004e001c025800b09fe16cc0418045001a17a431780d7009a039c3c9867b0ee21cec37a805f00863ae42e7803f00ba079408f82bd057e1ddc5a38eb305ce0f7404380251b920854069405f80b6004c01380070096002c2d980830c5e1b1c07a404b816601160a3805f008a378c1298ed703de3dc42e080a7009501160a3805f04a63b5c09b825321a209bc0bc804480bf053c82e8013028e07bc2e0815700be05642a4801b026e3b5a0abc14703de087a0a7cebb028f004c0038083028e1dbc0a74153804e0adc02d414f81de01720a3c0d700b2009c0cf805a826b3e1429c91d68263002c0418134819301c40dc826a80e70acc02d404b82f207743248044802704c402584bf049e173c00982b1003607ac20284a1093a0eb40c781a120e201fa025c04b0262054a025c7f300e604c425c804b0d2202f406483ff094212747fc824f1f09032625c804b0d221a0c0988209094212741f38543030605841574069880e006a025c4b902621fcc02a8073009a001c2d88e49035a012c0058069009e051c31483f9052600a4064835908d6155c2854147897216c40d6806900963924250849d1b8e2fcc7fc83e70a0a35c42ca406987fe01a424e4073829e12e409880e3000e0ed40a9805900e6002c04481470f120e7c7af80da82a700342e74073800e1fcc02a85bb01c6016448e80730f0e1db43bf407383de01cc2f685c909c5053e3f98054828f164c00380e309fa0164044891d0b3101a626a84d300fd008e034806b0466008a0a2c589123a1a3c25980bd011202ec1488d2a827f10142504039802202dc87b91d7090a0a7401c82911e36062c7bb413da26e2ae42de8263029e3ed2099c11b00b904b609688c1131615c44c1412d825a15942af8986825b249c2ac88be802b0ddc00a412386f20052090c37d0029046e2bb8014822f115c00a411588ba0052089c5bb0d99043615984188217116436041098cda4812080c097010903d61f1851309d1035e07a822b01ad03d601384af0051035e02684ab004d02ce0068eba80c70e540318014801b02cc00680f5001e1714080808f02b2042408980d70216095435a410b8786006c0be80a706bd04262e282450a3d040600686b9001e17141b9816880e7095c18f400d801e003407a81970572084c12782b1001e1b740398083007d03de10f82c481eb07bc059c00b0cd6065c15c800f000e18bc2d9800d007f013402d84e9004d003e00882430d1a003c005803f07fa02cc0c08ec28167003c005803f07fa068c181403f801e002c8ed82430d1a17143028071007d003e07a903301ee01ec1218b9f0d1a171430283ef001e02ca07bc6b104861a342e286050b2642841e440f5969a1ac42c982430d1a17142e486090aae03d41168101060a0f84142800705b203dc0ad4101800e17242e282430d1a18242ab81a90366)) (q (ReplayFast.packedGroup 6 0xae42e780a71d72006c1278015004e195c016867f0c3a3c140fd81f90222008c00983b71a36254c540845112ad009e00282b9002a008c65e8eb903de031c0078edd0446173c14c85e71b0e02b405d8027185e00bc4628b4919ba34ac68c80ff07ba02bc6414027800a0ae42e785e7015a361c75c80c7001e3b741118013025a0dc40138927123615640028ae715f611440938900804f328c0ed8f7a8047001465e800f0b9e029c00d824f064215e418c86570729005600282b91d7232f40fd800f0b9e029c00d86650cd21a0c00a838d072212441804015800a0ae42e7800f1d723d4c05681fb0d06002c33081ef1dba088c00984910042008c00a82b91d7207bc05d80c70446328c012c4a703b1008e15c821c802b22f4461890b123622e404e88ba8027001434380150572004c75c81fb22c9004e002801309f20054011905322fa42340ea8ca303861be48bd84fd08de45b434384830cca188c2ab8d6b04be02dc152916f07ea0dfc4ae4023800a005400984f9001e11bc8b68127090e45bc0d88d1a802b001427c801308de121c31286410046003c00382d10029008e00286250c46008c259853f01fe372a011c005004602a401280050d0e12cc29f81b5034a004c312864103aa177c05e8683075a02ec10081fb045d009600280230c4a188c7898621090e004c23784b30a7e06940da84a1093602b4266811905d201fc0f58eb88047001427c8da30152004c312864103aa188c78985570c3e121c0938687020a0b441b08d991b9a02dc25986830a7e16bc0fd819101fe42e408f84f1092e16b4651802303b200d41a38009116612bc012851b0ee61bcc0a582b7144500960028687065a35ac54f4023800a004c27c86250c821a1c243862301520d846cc82d109661a0c29f81fb217213c424b861f0b5a348400ec743124100565ab8d01002a048467d905b19f1006606f8d02802735940024007800e3e74009814d008d004e02380050026049c04b8011001e0b4404a801908de11dc8f2867f003a0014007806d09a2123c2378643012a3e74008807100de025c73583ff03a2008c7e280ed04be189c2a883750bc6367c012802722de010408a8466804f025c008800f05a233fa012c0970022003c168835d16fa212c6514023863215443ce4019800a025400c81cb096614fa00cc0050032025409380970022003c16884f3003b00741ae8cfe803b025c008800f05a222948b781151a3500660028095010201b40378013020e121c0e5801904be041c04b80fb1f3a004400782d11d2e074400e8b7d0046028415383df109e328c62b8c25038205d2011c09710c100760078011012e015c0204019800a072c32c807100da364447086291d2e128a009c0051b461a6400980190c52188c331867f008e01b40e58e97093900666e580048027001434c8da3001e030c083804722be199c03681cb0cfe188409c849c801f0014007801300320a5465e801d1f3a011c061810700c63e840124019800a003c01d80050026003c14a8cbd0032049c00e8047020e072c8af866700c619fc3108ef70935007600282950026003c00e805f1a2500760028295001e007402f8005052a004c5ac401d800a0a5400981231a190066002800f1b45004e0028295000a003c34c8005049e32f40078011012e10ec009864106d2416c038804707b60ab2009c6ff06ce2384587807b0fea1f82007c005049e004c32f8659197a11dc0618363000a004c32f8cbd020e093c32c800f02a9004e002809700260a540114013802612cc002829508821a1c7e34013800a093c14a8dcb0186375c0938011012e10ec00e815d03de14e400986651cee00b41b186850b1600ac6cf81551e46011a009c005049e0a5404b80111bae00740ae81ef03f60064310861f0c82195c6be80c90025008e00f848f00ea162a00fccbd01da03ac0568142803b01bc356826a8033004404b83da80274744302400f883a39da006d17b0abe4232005c1270009001e14a8005801e002c25a83f9000a11fc2104005801e00640068013004e007c06b80070c5e054c00280550b7602343d786f301ce002c00e814b016e437a00ec039000a015400385bb0026007c06b801902a618bc006808d001e12d41fc832500160ccc07387a5010a1e4c3b8811f00961a4c07a4013801e47fc005c00b0026023400f8033000a001c3178019016600fa009c00f003e001404b80d10066014c06c800f096a00e400280070c5e015402185bb00d1002e00c800c800b006400680070c5e004c00c808d003e001400585b3001e023c019803e800b003c0478033003e130400280191b7e16fc00e80231bc207a42fa858d1a65007e115800e80271d040074005801e00a4261850d025200a4007870900260064019809705a203343a08047223601140028d3b02462d92002c63f019a011c26185f30bfa034428690510e1204ec204800516ca2fac69e8ce3021e03f400f83d1041e15e461a80bf1a6a02c43698030808b01842c88d3a805300a402a8045032e006400780070c5e00340468087009200fa022c0290072006400680190156029406b800f008a012635c8084808b006404680070c5e022c6ba40398032016a019c019020100a60148007001e023c0994029806600a4007808f0b220064006808d000e18bc01c85b301e2002a01cc019032e) (ReplayFast.packedGroup 5 0x9240b3818119b230240018b44804b00440038d051906008e0c082d6803f1224002401b800a004428e81d71946001c0098d1115ba43942448005194603e401b84db05ae060463e852519090046002801300f201f400a8deb044a08b4651800f00ca122452a82d1049e3c1c6eb86ad0022005c00f859f0036008c01b8d1100422b7426d8c7e804700141b5831b07ca0e34062849a8043328c01b8d11085e0c2a00dc005002a003c032801305a2375c356848900f208941278f070022167c00f8017023e32f405b8137024e2954054822d00fa2b9c00d86690cca0e3430f81491d82004c010401b95ce004c33e867f0422006c310849b07ca0524010c69f068e114451086ef1161006e5738013203a052434f834708a2346a008c005001e01941688dd7026e093c32191e50cfa006c190802101ed003e008800f05a100560038cfe801b05040024007800a050400340098a520012003c005000e025c52a8005000e093415c864504fa004c13d8f4f1d72039437b80e101ba04e4085867f03a6402400b85390642127a003c005024e00248bd800d22de0244684800500120034011801522fa190400380c106821e9c19e8e770af2171c18a8185004a077c7554025800a032c6b9865b01d1008e0028009001a004c1ae8dbf22de045423b8d1a802b0014006851d002a162c34291e5000a0034004917b211a004c093916d06ba045c27e811b014645bc04883f5082205c43ac4015800a0024846917b001a046c093869922de04740488d1320b6342a006c005001245ec8468013001a155c2c2858722fa00548b68dbf01460f1c0e1862f126a25144c880230cda0acc2db8ef8802b0014004800d0b0a45f42c3908d00260d74093848922de11440ea8ca30386005466d8023928a08cc4c84015800a00248be908d03aa328c0e184890402396c2ef80371a4e0c34253400d800a0024815916d00260d740068127091245bc2288d24801b0014004800d14aa45f2004c005001e1224002800f1dba32f415c85cf014e3ae400d822303ca093c00980c703de005433f80270aae161432b80bb0c3a3c1401280291946070c1328afb00560d1c004802d06e211445734009800a003c76e80270b0a0ae475c81ef197a088c06380bb004a004c0f285570b9e029c12780150cae18740fd81f9003619fc08885410052328c132802b0012070c3eb84ed0046007c789901109f61c3c14d402b994607640768c308053007448d84cf12450096002800f004e16142ab82b91d7207bc76e81e5004a007446184cf117d009600282b91d7232f401381ef001e3b742c280bb018e088c651802901da0092014c005197a))) (q (q (ReplayFast.packedGroup 4 0x19c0004011801a000404b8013014612ac2549107011e2122006c0131225000e46d8193109d000600280030152001400a800300020044093800d0912295406a905d06c20b5c1688dcf0492179465e824f22e214e40978ae7004207bc00e800f80261a7c1a3845119b628841198b1e80030004001c00f002900060028011000e00046dc80031b9e33fa001c005000211cc6dc8643002204bc00a80d505a2362c1874001800a147400880070006007c07c8edd000217941b083ef07da10b2000c005003e03e400180110a3a075c65180070026006c1f2802302560fac26b81831a0e340467e87b702ce31ec10b852107ba33e40008d05071a2d5a011c0050a3a000c00f801b07ca008c05684a3093e188417b40238006007c00d851d000e008c6808c25085e340a011c00500220f9407c836105ae0dac0c3816a804330c4694842f1a4d006e00280f9002214740eb8ca3000e004c87280d502560082001c0050a3a000c24480050022001c07c8edd0bca0d8467f4003800a00440038003003e03e406a8cfe800700140018489000a001c00980f9025633fa001c51d0026006c1f2801f15ba000c68e84db1a35000e00280f90022001c0018d0700463212001c0051dba03e4008851d03ae328c0038521004a0e3401e8cff000a03e4008905d05ae) (ReplayFast.packedGroup 3 0x1a8c33e900901da006c00781d880230014000800908b20934322851d021619f40089009018605e43e5827f04f6062c00d822d0f6207bc0ee401b8002002410881ef1d910046002851d0002003404b824d0c8a004424490090eca177c30e837b0642006c00ec27f01da063200dc0050a3a000422c80bb000600240038f4f0d4a3d340928cc319fa341c119859714450046000800b000e001422c87d30012040c37b8a27116a481c274400d800a000404b902b0b0a4422001c0050002093478980050002002c2e68011001a11644938009000e177c001891b0b6e007400d88da803b089c1c987d080371f243d24015800a)) (q (ReplayFast.packedGroup 2 0x340467d8cf9002e0062004c00500021914126800d2012030c30e837b012e122400e4003800a0044006800b0002025c0038003002a2b9c35284891a0211445644003800a0004126864504fe000c05c815080070014000824d0c8a09ec13f818b19460034001800b0012025c22c8ae7013e042c3d88e3f0912) (ReplayFast.packedGroup 1 0x28295000a000404b8a55000a000c0068001012e093432280070026122480480c306f6187400486a503a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26018 : (runProg 6 (evenMask 217) (s26018,get4 s26018 0) p26018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h40 h63 h64 h69 h76 h82 h84 h86 h90 h94 h104 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u86 (R u82 Z895 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s26018 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4534,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 (R u82 Z1115 82) 86),Z5614,(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨(R u121 Z2123 121),Z7179,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2926⟩,⟨⟨Z334,Z5003,Z334,Z334⟩,⟨Z1392,(R (R Z5724 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u76 Z2284 76),(R Z7450 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z584 76),(R Z5152 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1655 u94 94),Z5850,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u57 Z2518 57),(R Z7737 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3500⟩,⟨⟨(R u71 Z739 71),(R (R Z5493 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1838,Z6897,Z1838,Z1838⟩,Z2697,Z3821⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4619 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1165 71),(R (R Z5646 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2183 u122 122),Z7244,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z5028 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1472,Z5750,Z1472,Z1472⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7591 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3328⟩,⟨⟨Z605,(R (R (R Z5186 u63 63) u84 84) u127 127),Z605,Z605⟩,⟨(R u65 Z1704 65),(R (R Z5868 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,(R (R (R Z7762 u28 28) u40 40) u104 104),Z2620,Z2620⟩,Z3579⟩,⟨⟨Z788,(R Z5526 u114 114),Z788,Z788⟩,⟨(R Z1893 u45 45),Z6965,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z2761,Z3863⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4727 u63 63) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u86 Z1222 86),Z5673,(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z2224,(R (R Z7284 u40 40) u104 104),Z2224,Z2224⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 Z467 76),(R Z5097 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1574,(R Z5776 u114 114),Z1574,Z1574⟩,⟨(R u126 Z2391 126),Z7636,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3378⟩,⟨⟨Z656,(R Z5437 u114 114),Z656,Z656⟩,⟨(R (R Z1764 u66 66) u114 114),(R (R Z6759 u40 40) u104 104),(R (R Z1764 u66 66) u114 114),(R (R Z1764 u66 66) u114 114)⟩,⟨Z2655,(R (R Z7808 u40 40) u104 104),Z2655,Z2655⟩,Z3642⟩,⟨⟨Z922,(R Z5553 u114 114),Z922,Z922⟩,⟨(R Z1950 u40 40),(R (R Z7017 u40 40) u104 104),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u126 (R u86 Z2807 86) 126),Z4082⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z4965 u63 63) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1341,Z5702,Z1341,Z1341⟩,⟨Z2256,Z7368,Z2256,Z2256⟩,(R Z3118 u122 122)⟩,⟨⟨(R u76 Z525 76),(R (R Z5132 u84 84) u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5804 u114 114),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2478 u40 40) u64 64),Z7698,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3428⟩,⟨⟨(R Z702 u94 94),Z5466,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1808,(R Z6846 u28 28),Z1808,Z1808⟩,Z2671,Z3756⟩,⟨⟨(R (R Z992 u18 18) u28 28),Z5593,(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R u7 Z1996 7),(R (R Z7113 u40 40) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2873 u127 127),Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4550 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1132 7),Z5621,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,(R Z7192 u28 28),Z2136,Z2136⟩,(R Z2930 u104 104)⟩,⟨⟨(R u7 Z339 7),Z5008,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1424 90),Z5735,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u76 Z2288 76),(R (R Z7463 u40 40) u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z588 76),(R Z5162 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1663 1),(R Z5854 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2556 u81 81) u114 114),(R (R (R Z7743 u28 28) u40 40) u104 104),(R (R Z2556 u81 81) u114 114),(R (R Z2556 u81 81) u114 114)⟩,Z3512⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1852,Z6920,Z1852,Z1852⟩,(R (R Z2714 u84 84) u114 114),Z3828⟩⟩,⟨⟨⟨Z88,(R Z4674 u114 114),Z88,Z88⟩,⟨(R u71 Z1172 71),(R (R Z5652 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2188 u122 122),(R (R (R Z7252 u28 28) u40 40) u104 104),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z421 65),Z5040,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1487,(R Z5755 u114 114),Z1487,Z1487⟩,⟨(R u62 Z2362 62),(R Z7595 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3339⟩,⟨⟨Z628,(R (R (R Z5192 u63 63) u84 84) u127 127),Z628,Z628⟩,⟨Z1724,(R (R Z5872 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2635,(R Z7767 u28 28),Z2635,Z2635⟩,Z3595⟩,⟨⟨(R u76 Z796 76),Z5533,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1903,(R (R Z6987 u40 40) u104 104),Z1903,Z1903⟩,(R Z2769 u125 125),Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4910 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1233 u84 84),(R (R Z5679 u63 63) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2238,Z7294,Z2238,Z2238⟩,(R u121 Z3059 121)⟩,⟨⟨Z473,(R Z5105 u84 84),Z473,Z473⟩,⟨Z1584,(R (R Z5782 u63 63) u127 127),Z1584,Z1584⟩,⟨Z2406,(R Z7651 u28 28),Z2406,Z2406⟩,Z3386⟩,⟨⟨Z666,Z5445,Z666,Z666⟩,⟨Z1773,(R Z6808 u28 28),Z1773,Z1773⟩,⟨Z2659,(R (R Z7824 u40 40) u104 104),Z2659,Z2659⟩,Z3661⟩,⟨⟨Z935,(R (R Z5571 u63 63) u127 127),Z935,Z935⟩,⟨Z1969,Z7042,Z1969,Z1969⟩,Z2825,Z4114⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4975,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1363 u28 28),(R (R Z5706 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2270,(R (R Z7388 u40 40) u104 104),Z2270,Z2270⟩,(R Z3123 u122 122)⟩,⟨⟨Z545,(R (R (R Z5137 u63 63) u84 84) u127 127),Z545,Z545⟩,⟨Z1637,(R (R Z5813 u63 63) u127 127),Z1637,Z1637⟩,⟨Z2486,Z7710,Z2486,Z2486⟩,Z3445⟩,⟨⟨(R u7 Z707 7),Z5470,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1816,(R (R Z6858 u40 40) u104 104),Z1816,Z1816⟩,Z2675,Z3763⟩,⟨⟨(R Z1046 u22 22),Z5598,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u71 Z2019 71),(R (R (R Z7132 u28 28) u40 40) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2878,(R (R Z4367 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4582,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1141 7),Z5634,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2157,(R Z7217 u28 28),Z2157,Z2157⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z362 71),(R Z5015 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5739 u114 114),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u109 Z2330 109),(R (R Z7479 u40 40) u104 104),(R u109 Z2330 109),(R u109 Z2330 109)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u76 Z592 76),(R Z5176 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1689 65),(R Z5858 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2572,(R Z7751 u28 28),Z2572,Z2572⟩,Z3522⟩,⟨⟨Z758,(R (R Z5507 u63 63) u127 127),Z758,Z758⟩,⟨Z1860,(R (R Z6927 u40 40) u104 104),Z1860,Z1860⟩,(R (R Z2718 u84 84) u114 114),Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4691 u63 63) u114 114) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,(R (R Z5662 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2198,(R Z7256 u28 28),Z2198,Z2198⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z430 65),(R (R Z5050 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5760 u63 63) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u62 Z2368 62),Z7610,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3353⟩,⟨⟨(R u109 Z635 109),Z5424,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1739,(R (R (R Z6551 u28 28) u40 40) u104 104),Z1739,Z1739⟩,⟨Z2643,(R (R Z7777 u40 40) u104 104),Z2643,Z2643⟩,Z3614⟩,⟨⟨Z800,Z5538,Z800,Z800⟩,⟨(R u109 Z1914 109),(R Z6997 u28 28),(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u62 Z2774 62),Z3877⟩⟩,⟨⟨⟨Z247,Z4952,Z247,Z247⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5691,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2243,Z7303,Z2243,Z2243⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u90 Z485 90),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1601 u127 127),(R (R Z5788 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2432,(R (R Z7680 u40 40) u104 104),Z2432,Z2432⟩,Z3413⟩,⟨⟨Z680,(R (R Z5453 u63 63) u127 127),Z680,Z680⟩,⟨Z1791,(R (R Z6824 u40 40) u104 104),Z1791,Z1791⟩,⟨Z2663,(R (R Z7836 u40 40) u104 104),Z2663,Z2663⟩,Z3675⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R (R Z5580 u63 63) u127 127),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z1974 u104 104),Z7064,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2852,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4989,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1378,(R Z5711 u114 114),Z1378,Z1378⟩,⟨(R u76 Z2275 76),Z7416,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u76 Z576 76),(R (R Z5142 u84 84) u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1641,(R Z5838 u114 114),Z1641,Z1641⟩,⟨(R Z2501 u104 104),(R (R Z7724 u40 40) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3454⟩,⟨⟨(R u7 Z716 7),(R Z5475 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1821,(R (R Z6874 u40 40) u104 104),Z1821,Z1821⟩,Z2679,Z3780⟩,⟨⟨Z1064,Z5605,Z1064,Z1064⟩,⟨(R Z2024 u104 104),(R (R Z7153 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R (R Z2904 u40 40) u64 64),(R (R Z4419 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4602,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1149 7),(R Z5639 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2164,Z7236,Z2164,Z2164⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z368 71),(R (R Z5020 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1447,(R (R Z5746 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u109 Z2339 109),(R Z7578 u28 28),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3321⟩,⟨⟨(R u76 Z596 76),(R (R Z5181 u84 84) u114 114),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1698 65),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u18 18),(R Z7757 u28 28),(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3548⟩,⟨⟨(R Z780 u12 12),Z5514,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1867 u104 104),Z6937,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2740,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4707 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1206 u22 22),Z5667,(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2219,(R (R Z7267 u40 40) u104 104),Z2219,Z2219⟩,(R u57 Z3022 57)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5091 u84 84),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1553,Z5772,Z1553,Z1553⟩,⟨(R u126 (R u109 Z2384 109) 126),(R (R Z7624 u40 40) u104 104),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3372⟩,⟨⟨(R Z646 u69 69),Z5432,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1760 u66 66),(R (R Z6683 u40 40) u104 104),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2648,(R (R Z7788 u40 40) u104 104),Z2648,Z2648⟩,Z3618⟩,⟨⟨Z808,Z5546,Z808,Z808⟩,⟨Z1934,Z7003,Z1934,Z1934⟩,(R u62 Z2786 62),(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4957,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5696 u114 114),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2248,(R Z7354 u28 28),Z2248,Z2248⟩,Z3105⟩,⟨⟨(R Z518 u12 12),(R Z5125 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1605 u127 127),Z5799,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2454,(R (R (R Z7692 u28 28) u40 40) u104 104),Z2454,Z2454⟩,Z3422⟩,⟨⟨Z693,(R Z5458 u114 114),Z693,Z693⟩,⟨Z1797,(R Z6841 u28 28),Z1797,Z1797⟩,⟨Z2667,(R (R Z7846 u40 40) u104 104),Z2667,Z2667⟩,Z3712⟩,⟨⟨Z976,Z5588,Z976,Z976⟩,⟨(R u7 Z1990 7),(R (R Z7077 u40 40) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2858,(R Z4178 u84 84)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4996 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1388,Z5715,Z1388,Z1388⟩,⟨Z2279,(R (R Z7439 u40 40) u104 104),Z2279,Z2279⟩,(R u62 Z3193 62)⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1651,Z5843,Z1651,Z1651⟩,⟨(R Z2506 u104 104),(R Z7733 u28 28),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3470⟩,⟨⟨(R u7 Z723 7),Z5489,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1828,Z6878,Z1828,Z1828⟩,Z2683,Z3803⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),Z5610,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z7166 u40 40) u104 104),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z2913,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4539,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5615,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u121 Z2125 121),(R (R Z7183 u40 40) u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z2927 u104 104)⟩,⟨⟨(R u7 Z335 7),Z5005,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1393,(R Z5732 u114 114),Z1393,Z1393⟩,⟨Z2285,(R Z7451 u28 28),Z2285,Z2285⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u76 Z585 76),(R Z5155 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1656 u94 94),(R (R Z5851 u63 63) u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2544 121),(R Z7738 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3503⟩,⟨⟨(R u71 Z740 71),(R Z5494 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1846,Z6906,Z1846,Z1846⟩,Z2698,Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4666,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1167 71),(R (R Z5649 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2185 u122 122),Z7246,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z398 1),(R Z5036 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1473,(R (R Z5751 u63 63) u127 127),Z1473,Z1473⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R (R Z7592 u28 28) u40 40) u104 104),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3333⟩,⟨⟨Z620,(R (R (R Z5189 u63 63) u84 84) u127 127),Z620,Z620⟩,⟨Z1706,Z5869,Z1706,Z1706⟩,⟨Z2623,(R Z7763 u28 28),Z2623,Z2623⟩,Z3589⟩,⟨⟨(R u76 Z790 76),Z5530,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u109 Z1899 109),(R (R Z6966 u40 40) u104 104),(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2764,Z3864⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4729 u63 63) u127 127),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u86 Z1223 86),(R Z5674 u114 114),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨Z2235,(R (R Z7285 u40 40) u104 104),Z2235,Z2235⟩,(R u121 Z3047 121)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z5098 u84 84),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1580,(R Z5777 u114 114),Z1580,Z1580⟩,⟨(R u126 Z2393 126),(R Z7643 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3382⟩,⟨⟨Z657,Z5438,Z657,Z657⟩,⟨Z1765,(R (R Z6774 u40 40) u104 104),Z1765,Z1765⟩,⟨Z2656,(R (R Z7810 u40 40) u104 104),Z2656,Z2656⟩,Z3645⟩,⟨⟨Z926,(R (R Z5558 u63 63) u127 127),Z926,Z926⟩,⟨Z1957,Z7023,Z1957,Z1957⟩,(R u126 Z2812 126),Z4086⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4966,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1355,Z5703,Z1355,Z1355⟩,⟨Z2259,(R (R Z7372 u40 40) u104 104),Z2259,Z2259⟩,(R Z3119 u122 122)⟩,⟨⟨(R u76 Z526 76),(R Z5133 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5805 u114 114),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R Z2480 u40 40) u64 64),(R (R Z7700 u40 40) u104 104),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3430⟩,⟨⟨(R Z703 u94 94),(R Z5467 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1813,(R Z6847 u28 28),Z1813,Z1813⟩,Z2672,Z3759⟩,⟨⟨(R (R Z994 u18 18) u28 28),Z5594,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R u7 Z1997 7),(R Z7118 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2875 u127 127),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4551 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1135 7),Z5622,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2141,Z7193,Z2141,Z2141⟩,(R u57 Z2937 57)⟩,⟨⟨(R u7 Z340 7),(R (R Z5011 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u76 Z1426 76),Z5736,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2289,Z7466,Z2289,Z2289⟩,(R u126 Z3304 126)⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u1 Z1672 1),(R Z5855 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2561,(R Z7746 u28 28),Z2561,Z2561⟩,Z3517⟩,⟨⟨(R u71 Z748 71),Z5500,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1853,(R Z6922 u28 28),Z1853,Z1853⟩,(R (R Z2715 u84 84) u114 114),Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4682 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1174 71),Z5653,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,(R Z7253 u28 28),Z2189,Z2189⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z422 65),(R (R Z5041 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5757,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 Z2364 62),(R Z7596 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3341⟩,⟨⟨(R u109 Z629 109),Z5418,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1726,Z6299,Z1726,Z1726⟩,⟨Z2637,(R Z7768 u28 28),Z2637,Z2637⟩,Z3596⟩,⟨⟨(R u76 Z797 76),Z5535,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u109 Z1905 109),(R Z6992 u28 28),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2770 u125 125),Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4914 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5687 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2239,(R Z7297 u28 28),Z2239,Z2239⟩,(R u121 Z3060 121)⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z5106 u84 84),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1590,(R (R Z5785 u63 63) u127 127),Z1590,Z1590⟩,⟨(R u109 Z2428 109),(R (R Z7655 u40 40) u104 104),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3388⟩,⟨⟨Z675,Z5447,Z675,Z675⟩,⟨Z1787,Z6811,Z1787,Z1787⟩,⟨Z2660,(R (R Z7825 u40 40) u104 104),Z2660,Z2660⟩,Z3666⟩,⟨⟨Z938,(R Z5573 u114 114),Z938,Z938⟩,⟨(R Z1971 u104 104),(R (R Z7048 u40 40) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2826,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4977,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1364 u28 28),(R (R Z5707 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2272 76),(R (R Z7390 u40 40) u104 104),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u76 Z573 76),(R Z5138 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1638,Z5814,Z1638,Z1638⟩,⟨Z2487,(R (R Z7713 u40 40) u104 104),Z2487,Z2487⟩,Z3446⟩,⟨⟨(R u7 Z710 7),Z5471,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1817,(R (R Z6864 u40 40) u104 104),Z1817,Z1817⟩,Z2676,Z3775⟩,⟨⟨(R u86 Z1051 86),Z5599,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u71 Z2021 71),(R (R Z7140 u40 40) u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2885,Z4382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4586 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1143 7),Z5636,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2159,(R (R Z7222 u40 40) u104 104),Z2159,Z2159⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z363 71),Z5016,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1433 90),(R Z5740 u114 114),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u109 Z2332 109),(R (R Z7481 u40 40) u104 104),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3317⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1692 65),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,(R Z7752 u28 28),Z2581,Z2581⟩,Z3524⟩,⟨⟨Z774,(R (R Z5508 u63 63) u127 127),Z774,Z774⟩,⟨Z1864,Z6928,Z1864,Z1864⟩,Z2719,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4694,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1200,Z5663,Z1200,Z1200⟩,⟨Z2207,Z7258,Z2207,Z2207⟩,Z3018⟩,⟨⟨(R u65 Z431 65),(R (R Z5053 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1504 62),(R Z5768 u114 114),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R (R Z7613 u40 40) u104 104),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3355⟩,⟨⟨(R u109 Z638 109),(R Z5425 u114 114),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1740,(R Z6561 u28 28),Z1740,Z1740⟩,⟨Z2644,Z7780,Z2644,Z2644⟩,Z3615⟩,⟨⟨(R u76 Z801 76),(R (R Z5541 u63 63) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1920 u69 69),(R Z6998 u28 28),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u62 Z2777 62),Z3878⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4953,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u121 Z1274 121),(R (R Z5692 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2244,(R (R Z7338 u40 40) u104 104),Z2244,Z2244⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z493,(R Z5117 u84 84),Z493,Z493⟩,⟨(R Z1602 u127 127),(R Z5796 u114 114),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u109 Z2438 109),(R (R Z7681 u40 40) u104 104),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3415⟩,⟨⟨Z682,Z5454,Z682,Z682⟩,⟨Z1792,(R Z6829 u28 28),Z1792,Z1792⟩,⟨Z2664,(R (R Z7843 u40 40) u104 104),Z2664,Z2664⟩,Z3677⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R Z5583 u63 63) u127 127),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1975,Z7069,Z1975,Z1975⟩,Z2854,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R Z4990 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1379,Z5712,Z1379,Z1379⟩,⟨Z2276,Z7417,Z2276,Z2276⟩,(R u62 Z3183 62)⟩,⟨⟨(R u76 Z577 76),(R Z5143 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1642,(R Z5839 u114 114),Z1642,Z1642⟩,⟨(R Z2502 u104 104),(R (R Z7725 u40 40) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3456⟩,⟨⟨(R u7 Z719 7),Z5478,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,(R (R Z6875 u40 40) u104 104),Z1822,Z1822⟩,Z2680,Z3782⟩,⟨⟨(R (R Z1075 u69 69) u81 81),Z5606,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z2083,(R (R Z7158 u40 40) u104 104),Z2083,Z2083⟩,Z2905,Z4434⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4610,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u71 Z1158 71),(R Z5640 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2173,(R Z7238 u28 28),Z2173,Z2173⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z386 u104 104),Z5022,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1461,Z5747,Z1461,Z1461⟩,⟨(R (R u109 Z2342 109) u125 125),(R (R Z7583 u40 40) u104 104),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3322⟩,⟨⟨(R u76 Z597 76),(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u65 Z1700 65),(R (R Z5865 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2586 u18 18),(R (R (R Z7759 u28 28) u40 40) u104 104),(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3550⟩,⟨⟨(R Z783 u12 12),(R Z5515 u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1869 u104 104),Z6940,(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2741,Z3860⟩⟩,⟨⟨⟨Z141,(R (R Z4718 u63 63) u127 127),Z141,Z141⟩,⟨(R u86 Z1210 86),Z5668,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z2220,(R (R Z7273 u40 40) u104 104),Z2220,Z2220⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z462 u12 12),(R Z5092 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1554,(R (R Z5773 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u126 Z2386 126),(R (R Z7625 u40 40) u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3373⟩,⟨⟨Z652,Z5433,Z652,Z652⟩,⟨(R (R Z1761 u66 66) u114 114),Z6725,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z2649,(R (R Z7789 u40 40) u104 104),Z2649,Z2649⟩,Z3619⟩,⟨⟨(R u1 Z823 1),Z5547,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1945 u40 40),Z7007,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u62 Z2789 62),Z3923⟩⟩,⟨⟨⟨(R u86 Z289 86),Z4959,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R (R Z5697 u63 63) u114 114) u127 127),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2250,(R (R (R Z7357 u28 28) u40 40) u104 104),Z2250,Z2250⟩,Z3114⟩,⟨⟨Z519,(R (R (R Z5126 u63 63) u84 84) u127 127),Z519,Z519⟩,⟨Z1606,Z5800,Z1606,Z1606⟩,⟨Z2461,(R Z7693 u28 28),Z2461,Z2461⟩,Z3424⟩,⟨⟨Z696,Z5459,Z696,Z696⟩,⟨Z1799,(R Z6842 u28 28),Z1799,Z1799⟩,⟨Z2668,(R (R Z7847 u40 40) u104 104),Z2668,Z2668⟩,Z3713⟩,⟨⟨Z977,Z5589,Z977,Z977⟩,⟨(R u7 Z1992 7),Z7078,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2863,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4998,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1389,(R (R Z5716 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2280,(R Z7444 u28 28),Z2280,Z2280⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u76 Z581 76),(R Z5148 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1652,(R (R Z5846 u63 63) u127 127),Z1652,Z1652⟩,⟨Z2507,(R Z7734 u28 28),Z2507,Z2507⟩,Z3471⟩,⟨⟨(R u7 Z725 7),Z5490,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1832,(R Z6891 u28 28),Z1832,Z1832⟩,Z2684,Z3805⟩,⟨⟨(R u86 (R u82 Z1109 82) 86),(R Z5611 u114 114),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u121 Z2117 121),Z7168,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2917,(R (R Z4466 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4542,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u86 Z1126 86) u94 94),(R (R Z5616 u63 63) u127 127),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7186,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R Z2928 u104 104)⟩,⟨⟨(R u7 Z336 7),(R Z5006 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1421 90),Z5733,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u76 Z2286 76),(R Z7452 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1658 u94 94),(R (R Z5852 u63 63) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2547 121),(R Z7739 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3505⟩,⟨⟨(R u71 Z742 71),(R Z5495 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1847,Z6911,Z1847,Z1847⟩,Z2700,Z3824⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4670 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1169 71),Z5650,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2186 u122 122),(R Z7248 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z415 65),Z5037,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1484,(R (R Z5752 u63 63) u127 127),Z1484,Z1484⟩,⟨Z2348,(R Z7593 u28 28),Z2348,Z2348⟩,Z3335⟩,⟨⟨(R Z621 u45 45),(R Z5190 u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1712,(R (R Z5870 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2632,(R Z7764 u28 28),Z2632,Z2632⟩,Z3591⟩,⟨⟨(R u76 Z791 76),(R (R Z5531 u63 63) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1900,Z6976,Z1900,Z1900⟩,(R Z2766 u125 125),Z3866⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4730 u63 63) u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u86 Z1224 86),Z5676,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2236,(R (R Z7286 u40 40) u104 104),Z2236,Z2236⟩,(R u121 Z3048 121)⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1581,(R (R (R Z5778 u63 63) u114 114) u127 127),Z1581,Z1581⟩,⟨(R u126 Z2394 126),(R (R (R Z7647 u28 28) u40 40) u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3384⟩,⟨⟨Z659,(R (R Z5442 u63 63) u127 127),Z659,Z659⟩,⟨Z1767,(R Z6783 u28 28),Z1767,Z1767⟩,⟨Z2657,(R (R Z7811 u40 40) u104 104),Z2657,Z2657⟩,Z3647⟩,⟨⟨Z928,(R Z5566 u114 114),Z928,Z928⟩,⟨Z1959,Z7026,Z1959,Z1959⟩,(R u126 (R u86 Z2813 86) 126),Z4094⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4967,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1358,(R (R Z5704 u63 63) u127 127),Z1358,Z1358⟩,⟨(R Z2267 u12 12),(R (R Z7378 u40 40) u104 104),(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u76 Z529 76),(R Z5135 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1630 u64 64),(R (R (R Z5806 u63 63) u114 114) u127 127),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2481,Z7701,Z2481,Z2481⟩,Z3441⟩,⟨⟨(R Z704 u94 94),Z5468,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1814,(R (R Z6851 u40 40) u104 104),Z1814,Z1814⟩,Z2673,Z3760⟩,⟨⟨Z1023,Z5596,Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R (R Z7123 u40 40) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z2876 u127 127),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4554,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1137 7),(R (R Z5624 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2147,(R (R Z7197 u40 40) u104 104),Z2147,Z2147⟩,(R u57 Z2938 57)⟩,⟨⟨(R u7 Z342 7),Z5012,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1427,(R (R Z5737 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u109 Z2323 109),(R (R Z7469 u40 40) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u76 Z590 76),(R (R Z5172 u84 84) u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u1 Z1674 1),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2563,(R (R (R Z7749 u28 28) u40 40) u104 104),Z2563,Z2563⟩,Z3519⟩,⟨⟨(R u71 Z749 71),(R (R Z5502 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1854,Z6923,Z1854,Z1854⟩,(R (R Z2716 u84 84) u114 114),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4689 u63 63) u114 114) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1175 71),Z5656,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,(R Z7254 u28 28),Z2194,Z2194⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z424 65),(R Z5043 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5758,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 Z2365 62),Z7601,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3351⟩,⟨⟨Z631,Z5420,Z631,Z631⟩,⟨Z1729,(R Z6539 u28 28),Z1729,Z1729⟩,⟨Z2640,(R (R Z7771 u40 40) u104 104),Z2640,Z2640⟩,Z3611⟩,⟨⟨Z798,(R Z5536 u114 114),Z798,Z798⟩,⟨(R u109 Z1908 109),(R Z6995 u28 28),(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R Z2771 u125 125),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4919 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5688,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2240,Z7298,Z2240,Z2240⟩,Z3071⟩,⟨⟨(R u76 Z479 76),(R (R Z5109 u84 84) u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1591,Z5786,Z1591,Z1591⟩,⟨(R u109 Z2429 109),(R (R Z7668 u40 40) u104 104),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3390⟩,⟨⟨Z676,(R Z5448 u114 114),Z676,Z676⟩,⟨Z1788,(R (R Z6813 u40 40) u104 104),Z1788,Z1788⟩,⟨Z2661,(R (R Z7826 u40 40) u104 104),Z2661,Z2661⟩,Z3671⟩,⟨⟨Z940,(R Z5574 u114 114),Z940,Z940⟩,⟨(R Z1972 u104 104),(R Z7058 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R Z2849 u63 63),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4978 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1368,Z5708,Z1368,Z1368⟩,⟨Z2273,(R (R Z7391 u40 40) u104 104),Z2273,Z2273⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u76 Z574 76),(R Z5139 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1639,(R (R Z5815 u63 63) u127 127),Z1639,Z1639⟩,⟨Z2490,(R (R Z7718 u40 40) u104 104),Z2490,Z2490⟩,Z3451⟩,⟨⟨(R u7 Z713 7),(R (R Z5472 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1818,Z6865,Z1818,Z1818⟩,Z2677,Z3776⟩,⟨⟨(R u86 Z1053 86),Z5601,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u71 Z2022 71),Z7143,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z2899 u40 40) u64 64),Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4587 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1146 7),(R (R Z5637 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2161,Z7225,Z2161,Z2161⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z365 71),Z5017,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5741 u114 114),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u109 Z2334 109),(R (R Z7482 u40 40) u104 104),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3319⟩,⟨⟨(R u76 Z594 76),(R (R Z5178 u84 84) u114 114),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1694 65),(R Z5860 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2582 u18 18),(R Z7753 u28 28),(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3545⟩,⟨⟨Z778,Z5509,Z778,Z778⟩,⟨(R Z1865 u104 104),Z6933,(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2726,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4702,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1203 u22 22),Z5665,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2213,(R (R Z7260 u40 40) u104 104),Z2213,Z2213⟩,(R u57 Z3020 57)⟩,⟨⟨Z436,(R (R Z5055 u63 63) u127 127),Z436,Z436⟩,⟨(R u62 Z1510 62),Z5770,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R (R Z7618 u40 40) u104 104),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3357⟩,⟨⟨(R u109 Z641 109),(R (R Z5430 u63 63) u127 127),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1743,(R (R Z6609 u40 40) u104 104),Z1743,Z1743⟩,⟨Z2646,(R (R Z7782 u40 40) u104 104),Z2646,Z2646⟩,Z3616⟩,⟨⟨(R u76 Z802 76),Z5544,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1924,(R Z6999 u28 28),Z1924,Z1924⟩,(R u62 Z2780 62),Z3879⟩⟩,⟨⟨⟨Z269,Z4955,Z269,Z269⟩,⟨(R u121 Z1277 121),(R Z5694 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,(R (R Z7348 u40 40) u104 104),Z2245,Z2245⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R Z514 u12 12),(R Z5118 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1603 u127 127),Z5797,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u109 Z2440 109),(R Z7688 u28 28),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3417⟩,⟨⟨Z687,Z5455,Z687,Z687⟩,⟨Z1793,(R (R Z6834 u40 40) u104 104),Z1793,Z1793⟩,⟨Z2665,(R (R Z7844 u40 40) u104 104),Z2665,Z2665⟩,Z3708⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R Z5585 u63 63) u127 127),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z1976 u104 104),(R Z7072 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2855,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4991,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1384,Z5713,Z1384,Z1384⟩,⟨(R u76 Z2277 76),(R (R Z7418 u40 40) u104 104),(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u76 Z578 76),(R Z5145 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1649,(R Z5841 u114 114),Z1649,Z1649⟩,⟨Z2503,(R (R Z7726 u40 40) u104 104),Z2503,Z2503⟩,Z3458⟩,⟨⟨(R u7 Z720 7),(R (R Z5480 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1826,(R (R Z6876 u40 40) u104 104),Z1826,Z1826⟩,Z2681,Z3789⟩,⟨⟨(R u86 (R u82 Z1103 82) 86),(R (R Z5607 u63 63) u127 127),(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨(R u57 Z2086 57),(R (R Z7163 u40 40) u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2909,Z4457⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1161 71),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2177,Z7239,Z2177,Z2177⟩,(R u57 Z2948 57)⟩,⟨⟨Z387,(R Z5023 u114 114),Z387,Z387⟩,⟨Z1469,Z5748,Z1469,Z1469⟩,⟨(R (R u109 Z2344 109) u125 125),Z7584,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3323⟩,⟨⟨(R u76 Z598 76),(R Z5184 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u65 Z1701 65),Z5866,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R (R (R Z7760 u28 28) u40 40) u104 104),Z2613,Z2613⟩,Z3572⟩,⟨⟨(R u76 Z785 76),Z5519,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1870 u104 104),(R (R Z6941 u40 40) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2744,Z3861⟩⟩,⟨⟨⟨Z157,(R (R Z4719 u63 63) u127 127),Z157,Z157⟩,⟨(R u86 Z1212 86),Z5670,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2222,(R (R Z7278 u40 40) u104 104),Z2222,Z2222⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z5095 u84 84),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1558,(R Z5774 u114 114),Z1558,Z1558⟩,⟨(R u126 Z2388 126),Z7627,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3375⟩,⟨⟨Z653,Z5434,Z653,Z653⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z6726 u40 40) u104 104),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨Z2651,(R (R Z7790 u40 40) u104 104),Z2651,Z2651⟩,Z3620⟩,⟨⟨Z917,Z5548,Z917,Z917⟩,⟨(R Z1948 u40 40),(R (R Z7011 u40 40) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u126 Z2800 126),Z3963⟩⟩,⟨⟨⟨(R u86 Z293 86),(R Z4960 u114 114),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5700,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2253,(R Z7359 u28 28),Z2253,Z2253⟩,Z3115⟩,⟨⟨(R u76 Z522 76),(R Z5127 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1614,(R (R Z5801 u63 63) u127 127),Z1614,Z1614⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7695 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3425⟩,⟨⟨(R Z699 u94 94),(R (R Z5463 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1802,(R (R (R Z6843 u28 28) u40 40) u104 104),Z1802,Z1802⟩,⟨Z2669,(R (R Z7848 u40 40) u104 104),Z2669,Z2669⟩,Z3716⟩,⟨⟨Z980,Z5591,Z980,Z980⟩,⟨(R u7 Z1993 7),(R Z7097 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2864,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5001 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1390,Z5718,Z1390,Z1390⟩,⟨(R u76 Z2281 76),(R Z7446 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u76 Z582 76),(R Z5150 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1653 u94 94),Z5847,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2509 57),(R Z7735 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3472⟩,⟨⟨(R u71 Z733 71),Z5491,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1833,Z6892,Z1833,Z1833⟩,Z2685,Z3806⟩,⟨⟨(R u86 Z1112 86),Z5612,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u121 Z2119 121),Z7173,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2922,(R (R Z4467 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4546,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1129,Z5618,Z1129,Z1129⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7189,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R Z2929 u104 104)⟩,⟨⟨(R u7 Z337 7),Z5007,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5734,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u76 Z2287 76),(R (R Z7456 u40 40) u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u76 Z587 76),(R Z5158 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1659,(R Z5853 u114 114),Z1659,Z1659⟩,⟨(R u121 Z2550 121),(R Z7740 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3509⟩,⟨⟨(R u71 Z745 71),(R Z5496 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1848,(R (R Z6912 u40 40) u104 104),Z1848,Z1848⟩,Z2709,Z3827⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4671 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1171 71),(R (R Z5651 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2187 u122 122),(R Z7250 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z418 65),Z5038,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1485,Z5754,Z1485,Z1485⟩,⟨(R u62 Z2360 62),(R Z7594 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3337⟩,⟨⟨(R Z625 u45 45),(R (R (R Z5191 u63 63) u84 84) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1723,(R (R Z5871 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2634,(R Z7765 u28 28),Z2634,Z2634⟩,Z3593⟩,⟨⟨(R u76 Z795 76),Z5532,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u109 Z1902 109),Z6986,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R Z2767 u125 125),Z3868⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z4731 u63 63) u127 127),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z1228,Z5678,Z1228,Z1228⟩,⟨Z2237,Z7288,Z2237,Z2237⟩,(R u121 Z3058 121)⟩,⟨⟨(R u90 Z472 90),(R Z5104 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1582,Z5779,Z1582,Z1582⟩,⟨Z2401,(R Z7650 u28 28),Z2401,Z2401⟩,Z3385⟩,⟨⟨Z663,Z5444,Z663,Z663⟩,⟨Z1770,(R (R Z6788 u40 40) u104 104),Z1770,Z1770⟩,⟨Z2658,(R (R Z7823 u40 40) u104 104),Z2658,Z2658⟩,Z3651⟩,⟨⟨Z932,Z5568,Z932,Z932⟩,⟨Z1968,(R (R Z7029 u40 40) u104 104),Z1968,Z1968⟩,(R u126 (R u86 Z2818 86) 126),(R Z4098 u114 114)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4973 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1361,Z5705,Z1361,Z1361⟩,⟨Z2269,(R (R Z7383 u40 40) u104 104),Z2269,Z2269⟩,(R Z3121 u122 122)⟩,⟨⟨Z535,(R Z5136 u84 84),Z535,Z535⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5810 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2484,(R (R Z7707 u40 40) u104 104),Z2484,Z2484⟩,Z3443⟩,⟨⟨Z705,Z5469,Z705,Z705⟩,⟨Z1815,Z6852,Z1815,Z1815⟩,Z2674,Z3762⟩,⟨⟨(R Z1044 u22 22),(R (R Z5597 u63 63) u127 127),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u71 Z2018 71),(R Z7128 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2877 u127 127),(R (R Z4366 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4562,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1139 7),(R Z5632 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,Z7200,Z2151,Z2151⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z361 71),Z5014,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u76 Z1430 76),(R Z5738 u114 114),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u109 Z2325 109),Z7472,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z591 76),(R Z5173 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u1 Z1675 1),(R Z5857 u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2566,(R Z7750 u28 28),Z2566,Z2566⟩,Z3521⟩,⟨⟨(R u71 Z751 71),(R (R Z5505 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1859,Z6926,Z1859,Z1859⟩,(R Z2717 u84 84),Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4690 u63 63) u114 114) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1177,Z5661,Z1177,Z1177⟩,⟨Z2196,(R Z7255 u28 28),Z2196,Z2196⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5759,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u62 Z2367 62),(R (R Z7607 u40 40) u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3352⟩,⟨⟨(R u109 Z632 109),Z5421,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1734,(R (R (R Z6549 u28 28) u40 40) u104 104),Z1734,Z1734⟩,⟨Z2642,Z7774,Z2642,Z2642⟩,Z3613⟩,⟨⟨Z799,Z5537,Z799,Z799⟩,⟨(R u109 Z1911 109),(R (R (R Z6996 u28 28) u40 40) u104 104),(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2772,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5689,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2242,(R (R Z7302 u40 40) u104 104),Z2242,Z2242⟩,(R Z3092 u64 64)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z5112 u84 84),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1600,(R (R Z5787 u63 63) u127 127),Z1600,Z1600⟩,⟨(R u109 Z2431 109),(R (R Z7673 u40 40) u104 104),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3412⟩,⟨⟨Z679,Z5452,Z679,Z679⟩,⟨Z1790,(R Z6819 u28 28),Z1790,Z1790⟩,⟨Z2662,(R (R Z7834 u40 40) u104 104),Z2662,Z2662⟩,Z3672⟩,⟨⟨Z961,(R (R (R Z5576 u63 63) u114 114) u127 127),Z961,Z961⟩,⟨(R Z1973 u104 104),Z7059,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R Z2850 u63 63),(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4985 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1374,Z5710,Z1374,Z1374⟩,⟨Z2274,(R Z7413 u28 28),Z2274,Z2274⟩,(R u62 Z3181 62)⟩,⟨⟨(R u76 Z575 76),(R Z5141 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1640,(R (R Z5816 u63 63) u127 127),Z1640,Z1640⟩,⟨Z2493,(R (R Z7723 u40 40) u104 104),Z2493,Z2493⟩,Z3452⟩,⟨⟨(R u7 Z714 7),Z5474,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1820,(R (R Z6869 u40 40) u104 104),Z1820,Z1820⟩,Z2678,Z3778⟩,⟨⟨(R u86 Z1058 86),Z5604,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u71 Z2023 71),(R (R Z7147 u40 40) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2900 u64 64),Z4411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4594,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1148 7),(R Z5638 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2162,(R (R Z7233 u40 40) u104 104),Z2162,Z2162⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z366 71),Z5019,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u76 Z1439 76),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u109 Z2336 109),(R Z7568 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3320⟩,⟨⟨(R u76 Z595 76),(R (R Z5180 u84 84) u114 114),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1695 65),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2584 u18 18),(R (R (R Z7754 u28 28) u40 40) u104 104),(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3546⟩,⟨⟨(R Z779 u12 12),Z5511,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1866 u104 104),(R Z6936 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2735,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4706 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1205 u22 22),(R Z5666 u114 114),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2216,Z7263,Z2216,Z2216⟩,(R u57 Z3021 57)⟩,⟨⟨Z440,(R (R Z5056 u63 63) u127 127),Z440,Z440⟩,⟨(R u62 Z1516 62),Z5771,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R Z7623 u40 40) u104 104),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3359⟩,⟨⟨(R u109 Z644 109),Z5431,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1749,(R (R Z6611 u40 40) u104 104),Z1749,Z1749⟩,⟨Z2647,(R (R Z7787 u40 40) u104 104),Z2647,Z2647⟩,Z3617⟩,⟨⟨(R u76 Z803 76),(R Z5545 u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1931,(R Z7000 u28 28),Z1931,Z1931⟩,(R u62 Z2783 62),Z3881⟩⟩,⟨⟨⟨(R Z270 u22 22),Z4956,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u121 Z1280 121),(R Z5695 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2247,(R Z7353 u28 28),Z2247,Z2247⟩,Z3102⟩,⟨⟨(R Z515 u12 12),(R Z5124 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1604 u127 127),Z5798,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2452 u127 127),(R Z7691 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3420⟩,⟨⟨Z691,Z5457,Z691,Z691⟩,⟨Z1794,(R Z6839 u28 28),Z1794,Z1794⟩,⟨Z2666,(R (R Z7845 u40 40) u104 104),Z2666,Z2666⟩,Z3710⟩,⟨⟨(R Z968 u84 84),(R (R Z5586 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1977,Z7073,Z1977,Z1977⟩,Z2857,(R (R Z4166 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4995,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1385,Z5714,Z1385,Z1385⟩,⟨(R u76 Z2278 76),Z7420,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u76 Z579 76),(R Z5146 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1650,(R (R (R Z5842 u63 63) u114 114) u127 127),Z1650,Z1650⟩,⟨(R Z2505 u104 104),Z7727,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3469⟩,⟨⟨(R u7 Z722 7),(R Z5488 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1827,(R (R Z6877 u40 40) u104 104),Z1827,Z1827⟩,Z2682,Z3801⟩,⟨⟨(R u86 Z1105 86),Z5608,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u121 Z2112 121),(R (R Z7165 u40 40) u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2911,Z4459⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4618 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1163 71),Z5644,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2180,(R (R Z7243 u40 40) u104 104),Z2180,Z2180⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z389 1),Z5027,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1470,(R (R Z5749 u63 63) u127 127),Z1470,Z1470⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7590 u28 28),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3326⟩,⟨⟨Z599,(R Z5185 u84 84),Z599,Z599⟩,⟨(R u65 Z1703 65),(R (R Z5867 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,(R (R (R Z7761 u28 28) u40 40) u104 104),Z2619,Z2619⟩,Z3575⟩,⟨⟨Z787,(R (R Z5520 u63 63) u127 127),Z787,Z787⟩,⟨Z1871,Z6942,Z1871,Z1871⟩,Z2748,Z3862⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4726 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1217,(R (R Z5671 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2223,(R (R Z7283 u40 40) u104 104),Z2223,Z2223⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R Z5096 u84 84) u114 114),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1559,(R Z5775 u114 114),Z1559,Z1559⟩,⟨(R u126 Z2390 126),(R Z7633 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3376⟩,⟨⟨Z654,Z5436,Z654,Z654⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z6743 u40 40) u104 104),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2652,(R (R Z7798 u40 40) u104 104),Z2652,Z2652⟩,Z3641⟩,⟨⟨Z919,(R (R Z5550 u63 63) u127 127),Z919,Z919⟩,⟨Z1949,Z7016,Z1949,Z1949⟩,(R u126 Z2806 126),Z4062⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4961,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5701 u63 63) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2254,(R Z7360 u28 28),Z2254,Z2254⟩,Z3117⟩,⟨⟨(R u76 Z523 76),(R Z5128 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1620,(R Z5803 u114 114),Z1620,Z1620⟩,⟨(R Z2477 u64 64),(R Z7696 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3427⟩,⟨⟨(R Z701 u94 94),Z5464,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1805,(R Z6844 u28 28),Z1805,Z1805⟩,Z2670,Z3729⟩,⟨⟨Z989,(R Z5592 u114 114),Z989,Z989⟩,⟨(R u7 Z1995 7),(R (R Z7102 u40 40) u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2872 u127 127),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z5002,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1391,(R Z5719 u114 114),Z1391,Z1391⟩,⟨(R u76 Z2283 76),(R (R (R Z7448 u28 28) u40 40) u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u76 Z583 76),(R (R Z5151 u84 84) u114 114),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1654 u94 94),(R (R Z5849 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2512 57),(R (R (R Z7736 u28 28) u40 40) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3498⟩,⟨⟨(R u71 Z736 71),Z5492,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1834,(R (R Z6896 u40 40) u104 104),Z1834,Z1834⟩,Z2686,Z3818⟩,⟨⟨(R u86 (R u82 Z1114 82) 86),Z5613,(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7177,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R Z2925 u104 104),(R (R Z4510 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26018 ok26018)
