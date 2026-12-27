import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s37225 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 96764003221552) (lf 57349)) (node (lf 53330676293657) (lf 1117019160485757030) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161633475) (lf 126450951569460) (lf 14161633475) (lf 14161633475)) (node (lf 6778806309) (lf 6493884492663606050824) (lf 6778806309) (lf 6778806309))) (node (node (lf 79791760605869319544422404) (lf 819738704125280280) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 127005875364007) (lf 8412724187497681911832) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 8486529200181396406336) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114718383) (lf 8191120055436793167880) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436219409) (lf 112159514787892) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 1117004865827602472) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 8486529211176512684116) (lf 14295916691) (lf 14295916691)) (node (lf 141304358887615) (lf 855785093665898508) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805780631) (lf 981896874993221643) (lf 10805780631) (lf 10805780631)) (node (lf 12819259563) (lf 954857686116761644) (lf 12819259563) (lf 12819259563)) (node (lf 990912328639266970) (lf 134699570495500) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211553) (lf 882790194729222170) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597573) (lf 3375457) (lf 122058139566174) (lf 1597573)) (node (lf 8265006124671624741008) (lf 1035911484024356888) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125908377182403) (lf 918834386655871030) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 6124994647185017716744) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 83571944275992) (lf 1663115) (lf 1663115)) (node (lf 10920940888539839889416) (lf 1026915279751708712) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 44535388921925) (lf 8265096218100487585864) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 855758702970912776) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 136348770959412) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 123152416636968) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295802005) (lf 1117012562409242714) (lf 14295802005) (lf 14295802005)) (node (lf 2105537) (lf 8191029990041315360788) (lf 2105537) (lf 2105537))) (node (node (lf 1270031589404983306) (lf 981901276059746388) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 96114251527134608588390430) (lf 9371972904725949218860) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825498701855) (lf 1103473178505953306) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244331) (lf 882793493264105504) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 909835983359918150) (lf 4630585349)) (node (lf 15235113123) (lf 1026904284635496472) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 9371972910223507357750) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 6125039683181291503624) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385041) (lf 125351036780551) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 900819985864507432) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 9150620998433449492552) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 74773770665992) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295441557) (lf 1144014369970962486) (lf 14295441557) (lf 14295441557)) (node (lf 11437512784544503578662) (lf 954857684640104492) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716375) (lf 1144040757645885542) (lf 16577716375) (lf 16577716375)) (node (lf 3293449) (lf 8191102047635353419796) (lf 3293449) (lf 3293449))) (node (node (lf 14832378005) (lf 1026940570868416602) (lf 14832378005) (lf 14832378005)) (node (lf 140200551833759) (lf 1035933474257109044) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114587295) (lf 1103489671851704356) (lf 17114587295) (lf 17114587295)) (node (lf 3424567) (lf 891802893152731172) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 125355399856260) (lf 9371846792941266337816) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259987013) (lf 918839884214009920) (lf 57729259987013) (lf 57729259987013)) (node (lf 13355938164155175485482) (lf 8781388844198808289288) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1433735) (lf 1026915282100977708) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 1116998268757737512) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 9371954907919625748556) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161192) (lf 8191020978444014092300) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12282159251) (lf 954873081225707592) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 7527172396562072010796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711753881) (lf 1103503963624030216) (lf 16711753881) (lf 16711753881)) (node (lf 3277077) (lf 720658410730946582) (lf 3277077) (lf 3277077))) (node (node (lf 4228112407) (lf 123154631311456) (lf 4228112407) (lf 4228112407)) (node (lf 141300197630113) (lf 1008922871206674484) (lf 141300197630113) (lf 141300197630113)) (node (lf 6778806339) (lf 134705074077790) (lf 6778806339) (lf 6778806339)) (node (lf 3260743) (lf 7305793449980110340134) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548869) (lf 3490133) (lf 891820490707484740) (lf 548869)) (node (lf 10625756967207516225552) (lf 136347495776267) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 46734412161093) (lf 139646433312820) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 630578721601978376) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379382255801213173892) (lf 900803497686532120) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035927981531652230) (lf 1026904285038542872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 1035933474525855808) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2097390) (lf 792708308187611144) (lf 2097390) (lf 2097390))) (node (node (lf 10805715081) (lf 123154362794036) (lf 10805715081) (lf 10805715081)) (node (lf 91880723694654925561987088) (lf 1026937269984591912) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698569923) (lf 1035944469642133588) (lf 14698569923) (lf 14698569923)) (node (lf 1153061708850118846) (lf 101164465651724) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 88520954912905) (lf 1026932871938015239) (lf 88520954912905) (lf 88520954912905)) (node (lf 12752142506) (lf 8412697176895033917484) (lf 12752142506) (lf 12752142506)) (node (lf 14832853197) (lf 1103473178103300116) (lf 14832853197) (lf 14832853197)) (node (lf 3195173) (lf 6493992592248802672672) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597575) (lf 3514795) (lf 8191246185913173721150) (lf 1597575)) (node (lf 6644080675) (lf 774702702281457688) (lf 6644080675) (lf 6644080675)) (node (lf 125908377215173) (lf 954863183674900534) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526567) (lf 7305586267904576503816) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017446539126980612) (lf 1116976278524854283) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58826892337187) (lf 100059182432296) (lf 58826892337187) (lf 58826892337187)) (node (lf 42336231399437) (lf 9371900862525073948744) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 8191237149027105013768) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 900819990092513334) (lf 12013723795) (lf 12013723795)) (node (lf 1499315) (lf 1117018059967332392) (lf 1499315) (lf 1499315)) (node (lf 1728663) (lf 1026943867457142880) (lf 1728663) (lf 1728663)) (node (lf 3195139) (lf 6493974571253223391252) (lf 3195139) (lf 3195139))) (node (node (lf 14698143899) (lf 1026937269984591883) (lf 14698143899) (lf 14698143899)) (node (lf 12953575583) (lf 1116987273641803820) (lf 12953575583) (lf 12953575583)) (node (lf 12913288357932668928030) (lf 1103472079396962336) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211569) (lf 6494001601647080685604) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 3506547) (lf 999907975907491910) (lf 2483200005)) (node (lf 29140078370853) (lf 1143997876691959832) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736542807803314182) (lf 1116992771199942710) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500754985) (lf 720650712538939400) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647199) (lf 126452897726504) (lf 647199) (lf 647199)) (node (lf 97318390292621) (lf 1008906378532012072) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 9372062992111659581512) (lf 7449747535) (lf 7449747535)) (node (lf 17114800375) (lf 5682263784414951669772) (lf 17114800375) (lf 17114800375))) (node (node (lf 30238247673875) (lf 1008911878707740736) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107957927) (lf 94565113954348) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040021) (lf 1103463281693196296) (lf 2040021) (lf 2040021)) (node (lf 3244301) (lf 101165002719252) (lf 3244301) (lf 3244301))) (node (node (lf 120957017735316) (lf 119853881704459) (lf 120957017735316) (lf 120957017735316)) (node (lf 175926223028272) (lf 1026930672914726964) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556818512) (lf 1103503965503078436) (lf 193520556818512) (lf 193520556818512)) (node (lf 3350935) (lf 828755801064947750) (lf 3350935) (lf 3350935)))) (node (node (node (lf 581639) (lf 3506559) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 8412634115505134338072) (lf 30239321546787) (lf 30239321546787)) (node (lf 57729259986953) (lf 8412670166292385923136) (lf 57729259986953) (lf 57729259986953)) (node (lf 827469) (lf 7231871349203642138632) (lf 827469) (lf 827469))) (node (node (lf 1695919) (lf 94565113888775) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 981894675969933352) (lf 7449468967) (lf 7449468967)) (node (lf 53331750363153) (lf 9150621000632472748108) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249018041) (lf 7453178237092054122508) (lf 17249018041) (lf 17249018041))) (node (node (lf 18143619768341) (lf 1008916276754251848) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651826838) (lf 7822338316140471222316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275530) (lf 1103464381473275916) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277079) (lf 891813891356016662) (lf 3277079) (lf 3277079))) (node (node (lf 10805829783) (lf 1144037459715145824) (lf 10805829783) (lf 10805829783)) (node (lf 1153027619828400288) (lf 1026940568519524404) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6913024035) (lf 1103490773510832196) (lf 6913024035) (lf 6913024035)) (node (lf 3162443) (lf 891803992664358950) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286739) (lf 3440987) (lf 108863999836230) (lf 286739)) (node (lf 15100813471) (lf 1144050653250650123) (lf 15100813471) (lf 15100813471)) (node (lf 55531042021381) (lf 864791191127326774) (lf 55531042021381) (lf 55531042021381)) (node (lf 134155788370084) (lf 6124985639985762959368) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1138699) (lf 981868287690473479) (lf 1138699) (lf 1138699)) (node (lf 57727112241189) (lf 1116976278525526040) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410282221763) (lf 1144019866924957760) (lf 120410282221763) (lf 120410282221763)) (node (lf 2097328) (lf 909828288926007304) (lf 2097328) (lf 2097328))) (node (node (lf 1204243) (lf 126450682724363) (lf 1204243) (lf 1204243)) (node (lf 11215908654132547092496) (lf 1144030862041055272) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 186922681647172) (lf 9372062998708729348180) (lf 186922681647172) (lf 186922681647172)) (node (lf 17249067257) (lf 909804095912099852) (lf 17249067257) (lf 17249067257))) (node (node (lf 10268876937) (lf 1035940071326973963) (lf 10268876937) (lf 10268876937)) (node (lf 104465551409306) (lf 9371927868729675431980) (lf 104465551409306) (lf 104465551409306)) (node (lf 1843421) (lf 1103469879702585366) (lf 1843421) (lf 1843421)) (node (lf 3227943) (lf 747685504442744864) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3457383) (lf 891820483728162884) (lf 1335443)) (node (lf 11208532131) (lf 8486276976612030644248) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 981884781439172662) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 675614717875765256) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13758505101) (lf 100064618266664) (lf 13758505101) (lf 13758505101)) (node (lf 11745468587) (lf 116553870114856) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849541) (lf 9150566955237920948296) (lf 121509793849541) (lf 121509793849541)) (node (lf 1728691) (lf 891787498379329544) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 981884783385329718) (lf 1220629) (lf 1220629)) (node (lf 1466515) (lf 1144040757645852712) (lf 1466515) (lf 1466515)) (node (lf 2023623) (lf 1117015860944126048) (lf 2023623) (lf 2023623)) (node (lf 3293443) (lf 8191075026037589147668) (lf 3293443) (lf 3293443))) (node (node (lf 10671579283) (lf 116557561544788) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117039) (lf 918834384642424884) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862875) (lf 1103486373048336416) (lf 140202833862875) (lf 140202833862875)) (node (lf 3375413) (lf 747687705076613156) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074084997) (lf 3424633) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275589) (lf 8043645190834743672856) (lf 55528894275589) (lf 55528894275589)) (node (lf 13893181639) (lf 900825485704495168) (lf 13893181639) (lf 13893181639)) (node (lf 57731139051561) (lf 6125057697579801018376) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1187975) (lf 136347495235595) (lf 1187975) (lf 1187975)) (node (lf 96768634470540) (lf 1116992771199516712) (lf 96768634470540) (lf 96768634470540)) (node (lf 6375989319) (lf 954875278302806092) (lf 6375989319) (lf 6375989319)) (node (lf 17114783975) (lf 6272559594774731063308) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256632915856673923078) (lf 1035933474257109003) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 135802505339063) (lf 8043600165833586163756) (lf 135802505339063) (lf 135802505339063)) (node (lf 1843353) (lf 1103472077786349576) (lf 1843353) (lf 1843353)) (node (lf 3211535) (lf 891794095449096212) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 1117012563684425818) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 1144024264971190324) (lf 106115691389105) (lf 106115691389105)) (node (lf 17248821471) (lf 134701315325990) (lf 17248821471) (lf 17248821471)) (node (lf 3506497) (lf 855785095410728998) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1630343) (lf 112159246352395) (lf 1630343) (lf 1630343)) (node (lf 56628003266595) (lf 8043735262827291246616) (lf 56628003266595) (lf 56628003266595)) (node (lf 57729796874249) (lf 8412697187890150195264) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438324327) (lf 8191102041038283653128) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214731789) (lf 1116987274916986924) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 1117002666804314152) (lf 12819243183) (lf 12819243183)) (node (lf 12396644407632502259728) (lf 9372062994310682837068) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007261) (lf 738667310071709708) (lf 2007261) (lf 2007261))) (node (node (lf 1261025489527685140) (lf 1035937872303685643) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 136901614297241) (lf 8486421102795223040044) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610379350227) (lf 1103473177566429196) (lf 122610379350227) (lf 122610379350227)) (node (lf 3490073) (lf 8191246163922941165590) (lf 3490073) (lf 3490073))) (node (node (lf 12819095707) (lf 125353386131556) (lf 12819095707) (lf 12819095707)) (node (lf 6644342851) (lf 1026943867054456884) (lf 6644342851) (lf 6644342851)) (node (lf 15369789635) (lf 134703462809670) (lf 15369789635) (lf 15369789635)) (node (lf 3391821) (lf 999890383721447462) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3244383) (lf 111063023091786) (lf 1106053)) (node (lf 12953329809) (lf 900803493189976088) (lf 12953329809) (lf 12953329809)) (node (lf 112713432342723) (lf 900819988146356278) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029942616135) (lf 666607517010395144) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 614411) (lf 1008889885857349643) (lf 614411) (lf 614411)) (node (lf 26940786647049) (lf 864785690750451752) (lf 26940786647049) (lf 26940786647049)) (node (lf 981897982156300426) (lf 8486421118188385828936) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 811059) (lf 1071957875511640072) (lf 811059) (lf 811059))) (node (node (lf 3422740499) (lf 7113965579) (lf 3422740499) (lf 3422740499)) (node (lf 106114751766673) (lf 1117012562409111592) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916741) (lf 1026940568922259546) (lf 14295916741) (lf 14295916741)) (node (lf 2105593) (lf 5903633724897170210836) (lf 2105593) (lf 2105593))) (node (node (lf 12416458905) (lf 1117004866834595916) (lf 12416458905) (lf 12416458905)) (node (lf 69823350956079) (lf 9150593961442522431532) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826911) (lf 134702523662358) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 101165807829024) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1089541) (lf 3441003) (lf 909834883848290372) (lf 1089541)) (node (lf 11476983971) (lf 918817891967991832) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 1008906379203444790) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071983720075411622) (lf 7305604282303086018568) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112711552835717) (lf 109960491499560) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 126450682724392) (lf 1417261) (lf 1417261)) (node (lf 112713499443340) (lf 1026930673317609544) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007253) (lf 909801896888844296) (lf 2007253) (lf 2007253))) (node (node (lf 10182981044251920580612) (lf 100064887128118) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1387137825643986964) (lf 819749693805723692) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967005335) (lf 1117018059967381604) (lf 14967005335) (lf 14967005335)) (node (lf 3178761) (lf 738671709728833556) (lf 3178761) (lf 3178761))) (node (node (lf 10403094669) (lf 1144030862645379156) (lf 10403094669) (lf 10403094669)) (node (lf 17114325175) (lf 1144014369366392884) (lf 17114325175) (lf 17114325175)) (node (lf 14967070927) (lf 1103473179177041956) (lf 14967070927) (lf 14967070927)) (node (lf 3506485) (lf 891813892295540772) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 7822320290746845429784) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503843527) (lf 8043699256020504772672) (lf 15503843527) (lf 15503843527)) (node (lf 13282196222757233557544) (lf 7305649318299359805448) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1302667) (lf 900814492534374444) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 1008911876090232872) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 981896876067078220) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 7231790286609372577804) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615985504407) (lf 1116998269764829248) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642841239) (lf 8043645201829859950636) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101239497) (lf 1103486371437723656) (lf 15101239497) (lf 15101239497)) (node (lf 3326223) (lf 81370840432660) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 1035951068658057312) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744801) (lf 1026932871938015284) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214564941984) (lf 134703329247300) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195205) (lf 101166210482214) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40134926082057) (lf 83565568262155) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120682653817520134) (lf 8265123213309972791320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512009) (lf 9371927879724791709760) (lf 13490512009) (lf 13490512009)) (node (lf 17114718439) (lf 828755799051681800) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473609) (lf 109955995041803) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 1008918473160097832) (lf 16040452267) (lf 16040452267)) (node (lf 5704933395) (lf 8486511196778003169364) (lf 5704933395) (lf 5704933395)) (node (lf 1720444884563640414) (lf 747674510937079820) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 101715094462613) (lf 1117002668079775816) (lf 101715094462613) (lf 101715094462613)) (node (lf 1116998273120780440) (lf 8043735273822407524396) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122610245001371) (lf 1103490769752735756) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 828753601236353050) (lf 3244315) (lf 3244315))) (node (node (lf 14966841503) (lf 1117018061242564708) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 1035953265466703924) (lf 14161584323) (lf 14161584323)) (node (lf 1035953273856082082) (lf 5534653800828964536328) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244369) (lf 855785096081817648) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90117) (lf 3391829) (lf 891817192172601406) (lf 90117)) (node (lf 53330676293649) (lf 1117019159478976523) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235375299) (lf 1117019159478976564) (lf 15235375299) (lf 15235375299)) (node (lf 7047258181) (lf 828739306377019400) (lf 7047258181) (lf 7047258181))) (node (node (lf 79791760605869320014209030) (lf 864774700399067160) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 819750800901554310) (lf 8486511163792654336024) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50032947060803) (lf 1026926275271098432) (lf 50032947060803) (lf 50032947060803)) (node (lf 140203773452495) (lf 828759097586614280) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9731940489) (lf 116557292929076) (lf 9731940489) (lf 9731940489)) (node (lf 26941189365801) (lf 1144026463994478632) (lf 26941189365801) (lf 26941189365801)) (node (lf 1794259) (lf 1026937270387376212) (lf 1794259) (lf 1794259)) (node (lf 140204310388927) (lf 882806691430170636) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 101715094462601) (lf 981896878281670732) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819259547) (lf 9150539918246993887276) (lf 12819259547) (lf 12819259547)) (node (lf 999919527894007962) (lf 1103512759985618956) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244321) (lf 882790196339834906) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1138823) (lf 3408225) (lf 130854232637544) (lf 1138823)) (node (lf 1335331) (lf 83569997578264) (lf 1335331) (lf 1335331)) (node (lf 117111747322053) (lf 9150503894947532996662) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798918) (lf 6272568599774962565128) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 83569997447179) (lf 1155085) (lf 1155085)) (node (lf 10920940892388331929608) (lf 94565113888808) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5436448843) (lf 8412670170690432434248) (lf 5436448843) (lf 5436448843)) (node (lf 2007251) (lf 7305793433487435923464) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 139647037456436) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 1117015860944044072) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1144034160576118874) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248821441) (lf 675621314945531924) (lf 17248821441) (lf 17248821441))) (node (node (lf 10404368998033136959498) (lf 981901273039798283) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11732696719070564040734) (lf 1035922479409578028) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825364451407) (lf 1103475377529241626) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309867) (lf 891800692518862880) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3359091) (lf 8781560015069509140550) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 1035911484024455192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56629748359235) (lf 1035927976967716918) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731273498697) (lf 6493974564656153624584) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 385035) (lf 125353386082344) (lf 385035) (lf 385035)) (node (lf 3288703013) (lf 918834384642424872) (lf 3288703013) (lf 3288703013)) (node (lf 5436465227) (lf 9371981927318366765128) (lf 5436465227) (lf 5436465227)) (node (lf 8523800679) (lf 999873891047030792) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295408773) (lf 900825487650652224) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578646) (lf 981879282806980652) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568218308758) (lf 9372063008604333998182) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3326217) (lf 747678908983590932) (lf 3326217) (lf 3326217))) (node (node (lf 14832377997) (lf 1026940568519524363) (lf 14832377997) (lf 14832377997)) (node (lf 9371810785588483047582) (lf 105560230330420) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9371954918371161129118) (lf 1103490771363348516) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162431) (lf 90166933454884) (lf 3162431) (lf 3162431)))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 1026915284114751620) (lf 7822338305145354944536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 9150503900445091135552) (lf 40136939708425) (lf 40136939708425)) (node (lf 876645) (lf 6272640657369000624136) (lf 876645) (lf 876645))) (node (node (lf 1695879) (lf 1026915282369413164) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 1144019866924613672) (lf 4228243499) (lf 4228243499)) (node (lf 1071978770998051014) (lf 1026932872340865100) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 25233924214) (lf 666609717644263436) (lf 25233924214) (lf 25233924214))) (node (node (lf 12282224791) (lf 954873081494143048) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 8412616112101741101100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867118911640) (lf 134699302060040) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3162391) (lf 828753600967917590) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 1117015861950873696) (lf 6375596055) (lf 6375596055)) (node (lf 1153027620231119024) (lf 1026937269984591924) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6778806307) (lf 16443179112) (lf 6778806307) (lf 6778806307)) (node (lf 3293511) (lf 882796791798988838) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3539285) (lf 909834889216999492) (lf 155659)) (node (lf 87046201075363972919787536) (lf 136348770959466) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55530505183301) (lf 7822284278442500816950) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134550210374361710628) (lf 5534689829625983565832) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 900799099506311300) (lf 918817895927611416) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8486322024707295297670) (lf 9150611964845915668504) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 9150620994035402981440) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17181819056) (lf 855785093397463048) (lf 17181819056) (lf 17181819056))) (node (node (lf 11879456905) (lf 125353386082356) (lf 11879456905) (lf 11879456905)) (node (lf 11215841098488869093392) (lf 1035944469373550632) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569875) (lf 9371981933915436531796) (lf 14698569875) (lf 14698569875)) (node (lf 1153061708849987774) (lf 101164465848332) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 101715631349909) (lf 1026932874287022156) (lf 101715631349909) (lf 101715631349909)) (node (lf 12752142490) (lf 8486484153190006341676) (lf 12752142490) (lf 12752142490)) (node (lf 1810651) (lf 1103475377126588436) (lf 1810651) (lf 1810651)) (node (lf 3309861) (lf 738678306798600224) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3391845) (lf 891817186803892286) (lf 1204363)) (node (lf 2886000675) (lf 6715389545532692463640) (lf 2886000675) (lf 2886000675)) (node (lf 125907571875973) (lf 9150539923744552026166) (lf 125907571875973) (lf 125907571875973)) (node (lf 127008828350631) (lf 7453160220494521352200) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9887797121270329483274) (lf 1143997877296545816) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 10994466657705893576714) (lf 105557411659816) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436448837) (lf 8265123239698251857992) (lf 5436448837) (lf 5436448837)) (node (lf 2023603) (lf 882780300735184904) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 900819990360948790) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 1144039658134208552) (lf 12282388643) (lf 12282388643)) (node (lf 1827015) (lf 9150612004428334268512) (lf 1827015) (lf 1827015)) (node (lf 3227907) (lf 828750302298767380) (lf 3227907) (lf 3227907))) (node (node (lf 1269907) (lf 1035944471588290644) (lf 1269907) (lf 1269907)) (node (lf 17114341567) (lf 1144008871808679980) (lf 17114341567) (lf 17114341567)) (node (lf 12913288357382577569822) (lf 1103473178908606496) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244337) (lf 828753601907441700) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 111057654382666) (lf 4630814725)) (node (lf 55528357437477) (lf 7527091320773662916632) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736546106405347334) (lf 1144014369366818870) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 57731273269289) (lf 8191075019440519381000) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 647215) (lf 126453166161960) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 1026920777309929512) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 8043735291414593568844) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 5903624713299868942348) (lf 16712130791) (lf 16712130791))) (node (node (lf 30238650343447) (lf 1008911876090232843) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 1116987273641361452) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745049) (lf 1103464381204840456) (lf 1745049) (lf 1745049)) (node (lf 3260685) (lf 8191210134026410508308) (lf 3260685) (lf 3260685))) (node (node (lf 120957017735308) (lf 119856096428122) (lf 120957017735308) (lf 120957017735308)) (node (lf 175926223028256) (lf 1035937872303685684) (lf 175926223028256) (lf 175926223028256)) (node (lf 193520556818464) (lf 134701181108260) (lf 193520556818464) (lf 193520556818464)) (node (lf 3375425) (lf 828759099599880230) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122439) (lf 3539327) (lf 1122439) (lf 1122439)) (node (lf 30239724216359) (lf 8486421091800106762264) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874309) (lf 954868681233039424) (lf 57729796874309) (lf 57729796874309)) (node (lf 827437) (lf 7305658325498614562824) (lf 827437) (lf 827437))) (node (node (lf 7600842271574581133446) (lf 94565113888779) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 1026930672914726952) (lf 7449600047) (lf 7449600047)) (node (lf 101553310987325458780586000) (lf 9371981929517390020684) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153058410315284664) (lf 828750301761896460) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13745439023113) (lf 1026930675263766600) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 8043699245025388494892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275482) (lf 1103466580496564236) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293463) (lf 101165136936982) (lf 3293463) (lf 3293463))) (node (node (lf 12819112095) (lf 1035953265466703883) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 1035947767908483124) (lf 1597507) (lf 1597507)) (node (lf 7181459523) (lf 134703328395332) (lf 7181459523) (lf 7181459523)) (node (lf 3195211) (lf 909818391173873702) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548883) (lf 3490139) (lf 999907981276201030) (lf 548883)) (node (lf 10805780625) (lf 1144050654123114616) (lf 10805780625) (lf 10805780625)) (node (lf 97926090784102505085681668) (lf 8043681236124437119030) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099004218327990436) (lf 828743704423596040) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 106507) (lf 981868290710913048) (lf 106507) (lf 106507)) (node (lf 26940786663433) (lf 1143997876692402200) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416439491) (lf 9372062987713613070400) (lf 120410416439491) (lf 120410416439491)) (node (lf 974931) (lf 101164197216264) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 126453166161972) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 1026940568519524392) (lf 106114751783085) (lf 106114751783085)) (node (lf 186922681647124) (lf 8412724223781565628506) (lf 186922681647124) (lf 186922681647124)) (node (lf 2105599) (lf 8191264172823892541452) (lf 2105599) (lf 2105599))) (node (node (lf 12416393365) (lf 1035940073810214988) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 8412724198492798189612) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1103472078725873686) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 747685506053357600) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3309929) (lf 8191246189211708604484) (lf 1597587)) (node (lf 11476967587) (lf 774702705905336344) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 9150566945342316298294) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805189808295) (lf 6125012661583527231496) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552868493) (lf 100059182333963) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611234467) (lf 119852807651368) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 8412724213885960978504) (lf 112713566560397) (lf 112713566560397)) (node (lf 1108019663920054450) (lf 8191246156226359771144) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 46732801122323) (lf 1008906381149601846) (lf 46732801122323) (lf 46732801122323)) (node (lf 29140480991253) (lf 136347495776296) (lf 29140480991253) (lf 29140480991253)) (node (lf 1630359) (lf 1144037459111002208) (lf 1630359) (lf 1630359)) (node (lf 3318163) (lf 720657311219318804) (lf 3318163) (lf 3318163))) (node (node (lf 10805797013) (lf 1117009264881107028) (lf 10805797013) (lf 10805797013)) (node (lf 140200686117023) (lf 981884780365135924) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101321423) (lf 1103489671583268896) (lf 15101321423) (lf 15101321423)) (node (lf 3391797) (lf 8781397866791225835556) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 88253503491431971867082756) (lf 8412580072309605793816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486189767) (lf 9150485886046581620800) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500509225) (lf 6272631650169745866760) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1302673) (lf 136348770959400) (lf 1302673) (lf 1302673)) (node (lf 95119165653132) (lf 1144014369366392872) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449731143) (lf 9150539935839179931724) (lf 7449731143) (lf 7449731143)) (node (lf 2089207) (lf 6493920523659648335884) (lf 2089207) (lf 2089207))) (node (node (lf 10256632915856606773254) (lf 1035933476740448320) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107859607) (lf 8412535047308448284716) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040009) (lf 1103473177297993736) (lf 2040009) (lf 2040009)) (node (lf 3244303) (lf 8191246162823429537812) (lf 3244303) (lf 3244303))) (node (node (lf 2214846491) (lf 1144034161180262490) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 954875276826345524) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321377) (lf 134702523826218) (lf 15101321377) (lf 15101321377)) (node (lf 3522881) (lf 882806693175001126) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 123154362793995) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 8265096191712208519192) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101532530700077006856) (lf 8486484164185122619456) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 69826438291503) (lf 747672311913824264) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288473613) (lf 1144008872681259052) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 1144024264971190312) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 8412697198885266473044) (lf 1728595) (lf 1728595)) (node (lf 17181868252) (lf 738667311682322444) (lf 17181868252) (lf 17181868252))) (node (node (lf 1261021641035644936) (lf 1035937874786959432) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 136902151184537) (lf 918828889097732140) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610379350219) (lf 134702523580428) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522841) (lf 891795196571336726) (lf 3522841) (lf 3522841))) (node (node (lf 14966579355) (lf 125351439925259) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 1035951066443415604) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 16442523728) (lf 15369789603) (lf 15369789603)) (node (lf 3457357) (lf 1071947978162110502) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 111063023288394) (lf 1138821)) (node (lf 15100813457) (lf 918817891967893528) (lf 15100813457) (lf 15100813457)) (node (lf 125907571876035) (lf 9150485880549023481910) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616103) (lf 8191020976244990836744) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155211) (lf 1026904286984699928) (lf 1155211) (lf 1155211)) (node (lf 57727649128485) (lf 918828887084204072) (lf 57727649128485) (lf 57727649128485)) (node (lf 981896882577490058) (lf 918844282260521032) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 679987) (lf 7305766411889671651336) (lf 679987) (lf 679987))) (node (node (lf 5570224147) (lf 9329000500) (lf 5570224147) (lf 5570224147)) (node (lf 12953460909) (lf 1144034160575987752) (lf 12953460909) (lf 12953460909)) (node (lf 14295916693) (lf 9150612001129799385178) (lf 14295916693) (lf 14295916693)) (node (lf 17249018081) (lf 6124994653782087483412) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416393353) (lf 1117004865827602443) (lf 12416393353) (lf 12416393353)) (node (lf 69823216672815) (lf 8486529189186280128556) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690034767) (lf 1103486372377247766) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457321) (lf 999900283084193824) (lf 3457321) (lf 3457321)))) (node (node (node (lf 872488965) (lf 3285391) (lf 999906875724660804) (lf 872488965)) (node (lf 12013854883) (lf 954846689523826712) (lf 12013854883) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 9150593966940080570422) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108012517094375590) (lf 693629114774667272) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 13758734477) (lf 112159514787880) (lf 13758734477) (lf 13758734477)) (node (lf 26941055131685) (lf 7113965608) (lf 26941055131685) (lf 26941055131685)) (node (lf 120960038027404) (lf 9150611991234194735176) (lf 120960038027404) (lf 120960038027404)) (node (lf 2023543) (lf 8191264170624869285896) (lf 2023543) (lf 2023543))) (node (node (lf 10268876947) (lf 1116992772206690358) (lf 10268876947) (lf 10268876947)) (node (lf 169328347742228) (lf 864785690750517292) (lf 169328347742228) (lf 169328347742228)) (node (lf 14161600663) (lf 1144039658134257764) (lf 14161600663) (lf 14161600663)) (node (lf 3211529) (lf 6494001592850987663380) (lf 3211529) (lf 3211529))) (node (node (lf 14832328853) (lf 1008926169741606919) (lf 14832328853) (lf 14832328853)) (node (lf 17114325167) (lf 918839882200645684) (lf 17114325167) (lf 17114325167)) (node (lf 17114587355) (lf 1103475378200330276) (lf 17114587355) (lf 17114587355)) (node (lf 3522869) (lf 101166076461092) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 94569074278532) (lf 8265042148516679974936) (lf 94569074278532) (lf 94569074278532)) (node (lf 8486430125394151096454) (lf 8265060184905422045248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960523) (lf 738665111048454152) (lf 7449960523) (lf 7449960523))) (node (node (lf 1433739) (lf 900814492802809900) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 1026926274868150312) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 9371927886321861476428) (lf 16040714443) (lf 16040714443)) (node (lf 2023607) (lf 7305577262904345001996) (lf 2023607) (lf 2023607))) (node (node (lf 10671562903) (lf 1116998270033264704) (lf 10671562903) (lf 10671562903)) (node (lf 100617327796375) (lf 8412580083304722071596) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711852233) (lf 1103489669972656136) (lf 16711852233) (lf 16711852233)) (node (lf 3178773) (lf 999880488116797460) (lf 3178773) (lf 3178773))) (node (node (lf 2080595991) (lf 1035951066443415563) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 112157300195380) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859683) (lf 134703463465030) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 999900283486847014) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79790579942186610048679940) (lf 83572212170776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952419553286) (lf 8412697165899917639704) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490495625) (lf 8412724209487914467392) (lf 13490495625) (lf 13490495625)) (node (lf 16040911055) (lf 7231889363602151653384) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957257) (lf 109960491499572) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 1026932871938015272) (lf 12819226791) (lf 12819226791)) (node (lf 1745107) (lf 1008922871877861460) (lf 1745107) (lf 1745107)) (node (lf 1720444884563640382) (lf 828755799320117260) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10268893333) (lf 1144024265575612488) (lf 10268893333) (lf 10268893333)) (node (lf 136351858475160) (lf 8265096202707324796972) (lf 136351858475160) (lf 136351858475160)) (node (lf 999920078253867210) (lf 1103492968776024076) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277083) (lf 7453250302382673575962) (lf 3277083) (lf 3277083))) (node (node (lf 8191210140627843104918) (lf 1144039658134208523) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235326147) (lf 125351439925300) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 6051162634893771505672) (lf 1876069) (lf 1876069)) (node (lf 3260753) (lf 101166881767472) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 104465953325118) (lf 155653)) (node (lf 10625612834976808763408) (lf 1117019160754192486) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1613893) (lf 1144040757645852724) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 7305541231908302716936) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499205) (lf 900803497418096664) (lf 110510650499205) (lf 110510650499205)) (node (lf 1035923583015338118) (lf 1008889886529028120) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 9150611986836148224064) (lf 58829979623499) (lf 58829979623499)) (node (lf 1144045712428351662) (lf 7305703361494888349704) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10805715085) (lf 119855827861556) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622125) (lf 981901273039798312) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728707) (lf 9150611997831264501844) (lf 1728707) (lf 1728707)) (node (lf 140203773386943) (lf 891813890684928012) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10268893321) (lf 1008918475777507404) (lf 10268893321) (lf 10268893321)) (node (lf 12819194011) (lf 9371900847131911159852) (lf 12819194011) (lf 12819194011)) (node (lf 15101305051) (lf 1103469879568367636) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 84669375315994) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1204359) (lf 3440993) (lf 7305793463174249873470) (lf 1204359)) (node (lf 2617548835) (lf 1116976278524985368) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 8265096208204882935862) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 828744803935240200) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887652990688889487364) (lf 83572212711448) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 10920940892388331913224) (lf 1116987273641295912) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 44535388921869) (lf 8486457146985404858440) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007219) (lf 7453367386077380771848) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 864791193073483830) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 1035953265466703912) (lf 3691421747) (lf 3691421747)) (node (lf 1827027) (lf 9372063002007264231514) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 828747003763834900) (lf 3162371) (lf 3162371))) (node (node (lf 10671579283) (lf 1008922873824018516) (lf 10671579283) (lf 10671579283)) (node (lf 12953575607) (lf 9150620983040286703660) (lf 12953575607) (lf 12953575607)) (node (lf 69825364451359) (lf 134702523695130) (lf 69825364451359) (lf 69825364451359)) (node (lf 3391789) (lf 891800694129475616) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483134469) (lf 3391859) (lf 999907975236288582) (lf 2483134469)) (node (lf 1351717) (lf 83569997676568) (lf 1351717) (lf 1351717)) (node (lf 12027628456416746422278) (lf 9150620988537844842550) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731273498665) (lf 828750301493461000) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 385031) (lf 125351036780555) (lf 385031) (lf 385031)) (node (lf 11068262641749675245580) (lf 954863182198259752) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465223) (lf 1117002666804592712) (lf 5436465223) (lf 5436465223)) (node (lf 8523800631) (lf 1071931485487693832) (lf 8523800631) (lf 8523800631))) (node (node (lf 954846693886673028) (lf 954868679756480523) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512780695877238806) (lf 1008900880973856812) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843413) (lf 1144050653250650218) (lf 1843413) (lf 1843413)) (node (lf 3178765) (lf 909828289731313684) (lf 3178765) (lf 3178765))) (node (node (lf 14832279693) (lf 1026940571136852058) (lf 14832279693) (lf 14832279693)) (node (lf 1581121) (lf 1144019866924613684) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1103492970386636836) (lf 1843297) (lf 1843297)) (node (lf 3277119) (lf 999889284209819684) (lf 3277119) (lf 3277119)))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (node (lf 125355869642884) (lf 8043699234030272217112) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729796874311) (lf 9371864829330008408128) (lf 57729796874311) (lf 57729796874311)) (node (lf 876621) (lf 6494001586253917896712) (lf 876621) (lf 876621))) (node (node (lf 1433759) (lf 1035922479140667403) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 918844280247222312) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 9150611993433217990732) (lf 53331750412361) (lf 53331750412361)) (node (lf 25233924200) (lf 8781316788803793485836) (lf 25233924200) (lf 25233924200))) (node (node (lf 6715326495144419672198) (lf 981894678989979720) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 900814490588217388) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 1103512759717183496) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 747680006884605974) (lf 3211543) (lf 3211543))) (node (node (lf 6375858207) (lf 1117015860944044043) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620231119008) (lf 116555346772020) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181492323) (lf 134706147819630) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 7453376409769309945894) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3359067) (lf 107764488208452) (lf 286731)) (node (lf 10805829785) (lf 139646433312779) (lf 10805829785) (lf 10805829785)) (node (lf 55531042054213) (lf 8043645207327418089526) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 5903624711100845686792) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 900803497552822404) (lf 918817891967762443) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26940786663461) (lf 9371972893730832941080) (lf 26940786663461) (lf 26940786663461)) (node (lf 113813212455107) (lf 9371981922920320254016) (lf 113813212455107) (lf 113813212455107)) (node (lf 1949872) (lf 882806691161735176) (lf 1949872) (lf 1949872))) (node (node (lf 11879587985) (lf 125353654517812) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 116555346772008) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 1117009263874359380) (lf 1744981) (lf 1744981)) (node (lf 1153061708313116862) (lf 7453340366678639755276) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 10805780629) (lf 1026932871938015243) (lf 10805780629) (lf 10805780629)) (node (lf 12752076954) (lf 981879283881033772) (lf 12752076954) (lf 12752076954)) (node (lf 15101305045) (lf 134702523645972) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 6494001599448057430048) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3457381) (lf 104460584615998) (lf 1335435)) (node (lf 3422871587) (lf 8043555118842196099096) (lf 3422871587) (lf 3422871587)) (node (lf 125908377247941) (lf 9371900852629469298742) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941383) (lf 675614716265152520) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9887797121270128132100) (lf 94567328481320) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 90068884478223274941366282) (lf 109955995041832) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 8412697192288196706376) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 8781532959386884407304) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 918834388870463542) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 126450951569448) (lf 12282388627) (lf 12282388627)) (node (lf 2023647) (lf 9371972933313251541088) (lf 2023647) (lf 2023647)) (node (lf 3252619) (lf 7010483405318030360596) (lf 3252619) (lf 3252619))) (node (node (lf 14698111123) (lf 1035944469373550603) (lf 14698111123) (lf 14698111123)) (node (lf 106115691372703) (lf 9372062976718496792620) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321435) (lf 1103475377931894816) (lf 15101321435) (lf 15101321435)) (node (lf 3309873) (lf 747687703466000420) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 1071967769371410506) (lf 9463472261)) (node (lf 55528894308389) (lf 8412535036313332006936) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106338197510) (lf 8043681241621995257920) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500738633) (lf 720650714149552136) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81605370723245044590002182) (lf 9329000488) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 1035927976698888232) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 8265096220299510841420) (lf 6375989323) (lf 6375989323)) (node (lf 2040055) (lf 6051198665889813790732) (lf 2040055) (lf 2040055))) (node (node (lf 84022336846697872777953286) (lf 1026926274868150283) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 1144008871808237612) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843401) (lf 1103466580228128776) (lf 1843401) (lf 1843401)) (node (lf 3326221) (lf 855765300040679444) (lf 3326221) (lf 3326221))) (node (node (lf 120956615032972) (lf 1117012563415990362) (lf 120956615032972) (lf 120956615032972)) (node (lf 1441187619047604256) (lf 109958276907060) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 193520556703776) (lf 1103512761596231716) (lf 193520556703776) (lf 193520556703776)) (node (lf 3408193) (lf 792724799251415078) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1237127) (lf 83571943604235) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 918817893981454360) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120437257) (lf 9150539929242110165056) (lf 44535120437257) (lf 44535120437257)) (node (lf 630829) (lf 7453232278088559411208) (lf 630829) (lf 630829))) (node (node (lf 1187857) (lf 94567328989228) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 1035937872303685672) (lf 11879702699) (lf 11879702699)) (node (lf 12396576851988690042896) (lf 1117004865827848268) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105589) (lf 7453205258689818394636) (lf 2105589) (lf 2105589))) (node (node (lf 18143619768329) (lf 1026930675532202056) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719513) (lf 8265060173910305767468) (lf 106115288719513) (lf 106115288719513)) (node (lf 1558297154224209946) (lf 1103469879031496716) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326231) (lf 7305793441184017317910) (lf 3326231) (lf 3326231))) (node (node (lf 14966595743) (lf 1035953267949748324) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 119853881704500) (lf 4765294659) (lf 4765294659)) (node (lf 7181459491) (lf 134703328591940) (lf 7181459491) (lf 7181459491)) (node (lf 3244363) (lf 8781559997477323096102) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548899) (lf 3539291) (lf 108864000032838) (lf 548899)) (node (lf 12953329817) (lf 774702701744554008) (lf 12953329817) (lf 12953329817)) (node (lf 97926681079912863791333380) (lf 8412616117599299239990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134155788124324) (lf 7010429355525432049672) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 221195) (lf 981868287690473483) (lf 221195) (lf 221195)) (node (lf 57727649128487) (lf 94561490010152) (lf 57727649128487) (lf 57727649128487)) (node (lf 8043708269824413548682) (lf 8043699260418551283784) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974899) (lf 999900281473581064) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 7113965575) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 1035947767908483112) (lf 11879702701) (lf 11879702701)) (node (lf 1531270608053633044) (lf 1008926170412744794) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249067233) (lf 909804097522712588) (lf 17249067233) (lf 17249067233))) (node (node (lf 101715631349897) (lf 112157300195339) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738356211759) (lf 8486511174787770613804) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810645) (lf 1103473178237517846) (lf 1810645) (lf 1810645)) (node (lf 3309863) (lf 792721502327144480) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3342697) (lf 891820485338775620) (lf 1597603)) (node (lf 12013838499) (lf 819738698689445912) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167502018) (lf 9371927874227233570870) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846534) (lf 6272586614173472079880) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 11610988677) (lf 105562176487464) (lf 11610988677) (lf 11610988677)) (node (lf 11745452195) (lf 123151745187880) (lf 11745452195) (lf 11745452195)) (node (lf 121509793800333) (lf 9150593976835685220424) (lf 121509793800333) (lf 121509793800333)) (node (lf 2040053) (lf 891787499989942280) (lf 2040053) (lf 2040053))) (node (node (lf 46732801155093) (lf 1035927978913873974) (lf 46732801155093) (lf 46732801155093)) (node (lf 169328347856932) (lf 139646433312808) (lf 169328347856932) (lf 169328347856932)) (node (lf 2023575) (lf 9150621013826612281444) (lf 2023575) (lf 2023575)) (node (lf 3449251) (lf 6125057704176870785044) (lf 3449251) (lf 3449251))) (node (node (lf 10805797005) (lf 1117009263874179083) (lf 10805797005) (lf 10805797005)) (node (lf 12819292335) (lf 1026920777309929524) (lf 12819292335) (lf 12819292335)) (node (lf 17114603743) (lf 134700912476192) (lf 17114603743) (lf 17114603743)) (node (lf 3424565) (lf 828759099465662500) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000375941) (lf 3473785) (lf 10000375941) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 864774698452910104) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503794375) (lf 9371846814931498893376) (lf 15503794375) (lf 15503794375)) (node (lf 13282196222757368004680) (lf 6493992579054663139336) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1433745) (lf 139646432772107) (lf 1433745) (lf 1433745)) (node (lf 96768634421388) (lf 900825483422728232) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449862223) (lf 8265123241897275113548) (lf 7449862223) (lf 7449862223)) (node (lf 17114783927) (lf 828743704692031500) (lf 17114783927) (lf 17114783927))) (node (node (lf 100615582834835) (lf 105560230330379) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669479) (lf 819749697295401004) (lf 135802102669479) (lf 135802102669479)) (node (lf 1646745) (lf 1103475376321282056) (lf 1646745) (lf 1646745)) (node (lf 3260687) (lf 891794097059708948) (lf 3260687) (lf 3260687))) (node (node (lf 2214846487) (lf 1026943869403299936) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744825) (lf 981896874993221684) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101304993) (lf 134701583761450) (lf 15101304993) (lf 15101304993)) (node (lf 3547567) (lf 891813892429758502) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666164741) (lf 126452897726475) (lf 22541666164741) (lf 22541666164741)) (node (lf 88858040197222780681601030) (lf 8412670144302153367576) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512069) (lf 981890278997311552) (lf 13490512069) (lf 13490512069)) (node (lf 13503516619794991923246) (lf 8781397851398063046664) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5435957261) (lf 100064618266676) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 954875276826345512) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 981901274113589332) (lf 6107603027) (lf 6107603027)) (node (lf 2089087) (lf 828753600296828940) (lf 2089087) (lf 2089087))) (node (node (lf 1261025489527668744) (lf 109960223342664) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105565532897432) (lf 9150503889449974857772) (lf 105565532897432) (lf 105565532897432)) (node (lf 121510733373595) (lf 1103486371706159116) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162395) (lf 82470352060438) (lf 3162395) (lf 3162395))) (node (node (lf 12819095703) (lf 125353654567012) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 123152416636980) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 134706147213416) (lf 15504007363) (lf 15504007363)) (node (lf 3178833) (lf 101166479114282) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 122058139484240) (lf 1204357)) (node (lf 15101075617) (lf 954846689523728408) (lf 15101075617) (lf 15101075617)) (node (lf 117111747289283) (lf 7822338321638029361206) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 666607518621007880) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1269899) (lf 1035911486239457304) (lf 1269899) (lf 1269899)) (node (lf 57727112224777) (lf 981879282806915112) (lf 57727112224777) (lf 57727112224777)) (node (lf 981897982089117834) (lf 9371864833728054919240) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1666396739890462770) (lf 855758701360300040) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3422773267) (lf 136348502523956) (lf 3422773267) (lf 3422773267)) (node (lf 11879686289) (lf 1026943867054456872) (lf 11879686289) (lf 11879686289)) (node (lf 14832804037) (lf 9371972930014716657754) (lf 14832804037) (lf 14832804037)) (node (lf 17249018049) (lf 828744804740546580) (lf 17249018049) (lf 17249018049))) (node (node (lf 6789122479188201341064) (lf 1117004867103031372) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823216672799) (lf 1026915280154820652) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825498701915) (lf 134700241584150) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 101165808025632) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3309935) (lf 107759119499332) (lf 1409359877)) (node (lf 15235080355) (lf 981868287690702872) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 1026920777712959542) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720617126) (lf 693629116385280008) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7527046280383705464964) (lf 116557292929064) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 136347495333928) (lf 26941055131661) (lf 26941055131661)) (node (lf 990904631520952460) (lf 9371972920119112007752) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523817079) (lf 909801898499457032) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295408787) (lf 1116992771199516683) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 900814488306352172) (lf 1499191) (lf 1499191)) (node (lf 16577716423) (lf 9372063007504822370404) (lf 16577716423) (lf 16577716423)) (node (lf 3227913) (lf 828753600833699860) (lf 3227913) (lf 3227913))) (node (node (lf 14832328845) (lf 1008926172358901850) (lf 14832328845) (lf 14832328845)) (node (lf 17114325151) (lf 981890277923356724) (lf 17114325151) (lf 17114325151)) (node (lf 14967070879) (lf 134702523777060) (lf 14967070879) (lf 14967070879)) (node (lf 3359031) (lf 7305766427282834440228) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 125355869642914) (lf 8412616101106624823320) (lf 125355869642914) (lf 125355869642914)) (node (lf 1646665) (lf 8412634137495366893632) (lf 1646665) (lf 1646665)) (node (lf 7181459531) (lf 8191093033839028895752) (lf 7181459531) (lf 7181459531))) (node (node (lf 1695883) (lf 954857688062918700) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 1035933474257109032) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 8412724216084984234060) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 7453151215494289850380) (lf 2039929) (lf 2039929))) (node (node (lf 12282175639) (lf 1144019867529101376) (lf 12282175639) (lf 12282175639)) (node (lf 105015642742935) (lf 864785693569187884) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950537) (lf 1103490769484300296) (lf 16711950537) (lf 16711950537)) (node (lf 3195157) (lf 828750302432985110) (lf 3195157) (lf 3195157))) (node (node (lf 4228112411) (lf 123154362876000) (lf 4228112411) (lf 4228112411)) (node (lf 141300197695665) (lf 1117004865827602484) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913040483) (lf 134703731900490) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 101166210678822) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760533807327459983364) (lf 83571943833624) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 8486484142194890063896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514207752328) (lf 1008911876761583680) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040911023) (lf 7305676339897124077576) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288604689) (lf 112159246352436) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 1035940071326973992) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 9150593983432754987092) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563509310) (lf 7453250294686092181516) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 88520954929289) (lf 954875276826345483) (lf 88520954929289) (lf 88520954929289)) (node (lf 1116998273120780440) (lf 8412670155297269645356) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 999920078253867162) (lf 134699570298892) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326235) (lf 101165405372442) (lf 3326235) (lf 3326235))) (node (node (lf 1318945) (lf 126450951569419) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 1117018059967332404) (lf 13624729795) (lf 13624729795)) (node (lf 7047258211) (lf 6124949611188743929864) (lf 7047258211) (lf 7047258211)) (node (lf 3293521) (lf 891809488611885104) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 286725) (lf 3473749) (lf 104465953521726) (lf 286725)) (node (lf 10625756950164884619280) (lf 1144040757645852683) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 46734412128323) (lf 136347495776308) (lf 46734412128323) (lf 46734412128323)) (node (lf 57731139018789) (lf 630578719991365640) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 684626317392527492) (lf 900803493189845003) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035927981061849222) (lf 8486529178191163850776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 9371972915721065496640) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17248936113) (lf 792708306576998408) (lf 17248936113) (lf 17248936113))) (node (node (lf 11879456909) (lf 119852807651339) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605737) (lf 1008922871206674472) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728659) (lf 9371972926716181774420) (lf 1728659) (lf 1728659)) (node (lf 1153061708850118878) (lf 909828289194442764) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 12416393367) (lf 1008918473160097803) (lf 12416393367) (lf 12416393367)) (node (lf 12013887643) (lf 8265123224305089069100) (lf 12013887643) (lf 12013887643)) (node (lf 14832853205) (lf 1103472078591655956) (lf 14832853205) (lf 14832853205)) (node (lf 3326241) (lf 6125057710773940551712) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1335431) (lf 3490145) (lf 891817185193279550) (lf 1335431)) (node (lf 2885984291) (lf 1143997876691861528) (lf 2885984291) (lf 2885984291)) (node (lf 112713432342661) (lf 8412670160794827784246) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143526599) (lf 7231799291609604079624) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9887797105876965343236) (lf 1116976279532273688) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1400875) (lf 1144008871808172072) (lf 1400875) (lf 1400875)) (node (lf 5167996997) (lf 954873079279550536) (lf 5167996997) (lf 5167996997)) (node (lf 2023651) (lf 882780299124572168) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 864791193341919286) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 125351439925288) (lf 3557187603) (lf 3557187603)) (node (lf 1728711) (lf 8486529217773582450784) (lf 1728711) (lf 1728711)) (node (lf 3187075) (lf 6125039689778361270292) (lf 3187075) (lf 3187075))) (node (node (lf 1302683) (lf 1008922874092453972) (lf 1302683) (lf 1302683)) (node (lf 12953575599) (lf 9371981911925203976236) (lf 12953575599) (lf 12953575599)) (node (lf 12913153249393756454942) (lf 1103492969715548186) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178801) (lf 87967910199328) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3424627) (lf 108858631127110) (lf 4630618117)) (node (lf 29140078338083) (lf 1116976278525083672) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217785703672605851654) (lf 9371981917422762115126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 7305631303900850290696) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385055) (lf 125353654517800) (lf 385055) (lf 385055)) (node (lf 97318390292645) (lf 981884780365135912) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 1144024264971468872) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 5534689831825006821388) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 981890277923356683) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 1026915279751774252) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745097) (lf 1103458883646619656) (lf 1745097) (lf 1745097)) (node (lf 3195149) (lf 999900282278887444) (lf 3195149) (lf 3195149))) (node (node (lf 87971266199692) (lf 1035947767908483083) (lf 87971266199692) (lf 87971266199692)) (node (lf 35738356162593) (lf 981894675969933364) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 134701180911652) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309887) (lf 1071946878650482724) (lf 3309887) (lf 3309887)))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 8265060162915189489688) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 8265096213702441074752) (lf 44535120453641) (lf 44535120453641)) (node (lf 876589) (lf 828753600028393480) (lf 876589) (lf 876589))) (node (node (lf 1695903) (lf 1035922481624170540) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 954873077803057192) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 9371972922318135263308) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130745) (lf 7453160222693544607756) (lf 16712130745) (lf 16712130745))) (node (node (lf 1253401) (lf 981894675969933323) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 9150485875051465343020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 1103463281961631756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 8191102048734865047574) (lf 3227927) (lf 3227927))) (node (node (lf 10805829787) (lf 1117015862219309152) (lf 10805829787) (lf 10805829787)) (node (lf 1153027620231053472) (lf 1144030862041055284) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6913024067) (lf 134702925938750) (lf 6913024067) (lf 6913024067)) (node (lf 3457353) (lf 891803991053746214) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548875) (lf 3391835) (lf 107764488405060) (lf 548875)) (node (lf 12953329823) (lf 1144050653854679160) (lf 12953329823) (lf 12953329823)) (node (lf 55531042086981) (lf 8412580088802280210486) (lf 55531042086981) (lf 55531042086981)) (node (lf 134155788370116) (lf 6051198663690790535176) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 900803498022609030) (lf 954846692946640920) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 22542605918217) (lf 9371981900930087698456) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 1116998268758081600) (lf 120410416455883) (lf 120410416455883)) (node (lf 17181819056) (lf 891813890416492552) (lf 17181819056) (lf 17181819056))) (node (node (lf 792721505079361672) (lf 126452897726516) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11215908654132681310224) (lf 1117009263874179112) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 46734814781461) (lf 1144030862041235540) (lf 46734814781461) (lf 46734814781461)) (node (lf 1148553160883421374) (lf 891789699013197836) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 101715094446217) (lf 1026932874555457612) (lf 101715094446217) (lf 101715094446217)) (node (lf 11946770586) (lf 9150566939844758159404) (lf 11946770586) (lf 11946770586)) (node (lf 15101305037) (lf 134700107366420) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 828753601639006240) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3424615) (lf 8781650082664010203198) (lf 1597579)) (node (lf 6644097059) (lf 8412490000317058220056) (lf 6644097059) (lf 6644097059)) (node (lf 117111747289221) (lf 8412697182392592056374) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941351) (lf 8191029983444245594120) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11611021453) (lf 9060122664) (lf 11611021453) (lf 11611021453)) (node (lf 10994736874783047434250) (lf 112155286732840) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12248998395249496195084) (lf 981894677043822664) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1859763) (lf 7453376393276635529224) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 954863185621057590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466531) (lf 1117019159478976552) (lf 1466531) (lf 1466531)) (node (lf 1826967) (lf 1035951066711900256) (lf 1826967) (lf 1826967)) (node (lf 3260675) (lf 7305631310497920057364) (lf 3260675) (lf 3260675))) (node (node (lf 1794203) (lf 116555346771979) (lf 1794203) (lf 1794203)) (node (lf 140200686117047) (lf 864791188308672564) (lf 140200686117047) (lf 140200686117047)) (node (lf 123710025195727) (lf 134702523744288) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326257) (lf 8191102056431446442020) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 122052770775120) (lf 10000343173)) (node (lf 55528894341157) (lf 819738702179123224) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007083520195) (lf 8412616123096857378880) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500738601) (lf 8781370829800298774536) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1187979) (lf 136348502523944) (lf 1187979) (lf 1187979)) (node (lf 96768634470564) (lf 100062672109608) (lf 96768634470564) (lf 96768634470564)) (node (lf 7449731147) (lf 8412670172889455689804) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 6124985642184786214924) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256524826167014998022) (lf 1035933476472012864) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015777091735) (lf 7527091331768779194412) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040033) (lf 1103469878763061256) (lf 2040033) (lf 2040033)) (node (lf 3162383) (lf 7305793440084505690132) (lf 3162383) (lf 3162383))) (node (node (lf 120957017686156) (lf 1117012562409111563) (lf 120957017686156) (lf 120957017686156)) (node (lf 175926222913568) (lf 1117002666804314164) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321437) (lf 134702523793446) (lf 15101321437) (lf 15101321437)) (node (lf 3440961) (lf 792724800862027814) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1368199) (lf 109960223064075) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 9150503878454858579992) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729259970569) (lf 9371900858127027437632) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 747672310303211528) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 1116987273641295883) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 109958276907048) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632502292496) (lf 1144026463994724428) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2105565) (lf 6125057699778824273932) (lf 2105565) (lf 2105565))) (node (node (lf 18143619751945) (lf 1035937874518523976) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184567) (lf 8412634126500250615852) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558295504352788506) (lf 1103472078054785036) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408153) (lf 891795194960723990) (lf 3408153) (lf 3408153))) (node (node (lf 10671579287) (lf 125351439925255) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 1144034160575987764) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 134703462613062) (lf 15504023779) (lf 15504023779)) (node (lf 3342667) (lf 91266445082662) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162463) (lf 1071965575314260038) (lf 77978150488493595035746308)) (node (lf 15100813465) (lf 83566373699608) (lf 15100813465) (lf 15100813465)) (node (lf 97926681115943860034904068) (lf 8486403093894271664182) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892455) (lf 7305577260705321746440) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 1008889888475185176) (lf 352267) (lf 352267)) (node (lf 57727112241161) (lf 819749693805658152) (lf 57727112241161) (lf 57727112241161)) (node (lf 927853687049044106) (lf 8412634141893413404744) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 101164197412872) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 9060565044) (lf 1812127763) (lf 1812127763)) (node (lf 12953460911) (lf 119853881704488) (lf 12953460911) (lf 12953460911)) (node (lf 186922681532436) (lf 8486529214475047567450) (lf 186922681532436) (lf 186922681532436)) (node (lf 17249067201) (lf 76972793921548) (lf 17249067201) (lf 17249067201))) (node (node (lf 10805780617) (lf 112159515033676) (lf 10805780617) (lf 10805780617)) (node (lf 69823350956087) (lf 1008900881645305900) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810637) (lf 1103475377260806166) (lf 1810637) (lf 1810637)) (node (lf 3326247) (lf 909828290536620064) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 909834882237677636) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 900803493190074392) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 8412724203990356328502) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846502) (lf 7231817306008113594376) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 13758472325) (lf 109960223064104) (lf 13758472325) (lf 13758472325)) (node (lf 783720904639398026) (lf 125351036878888) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 120960038027460) (lf 8486529204579442917448) (lf 120960038027460) (lf 120960038027460)) (node (lf 2007269) (lf 8781541966586139164680) (lf 2007269) (lf 2007269))) (node (node (lf 46732801122309) (lf 1035927979182309430) (lf 46732801122309) (lf 46732801122309)) (node (lf 169328347856916) (lf 1144050653250650152) (lf 169328347856916) (lf 169328347856916)) (node (lf 14967005383) (lf 9371981942711529554020) (lf 14967005383) (lf 14967005383)) (node (lf 3514795) (lf 7010501419716539875348) (lf 3514795) (lf 3514795))) (node (node (lf 14832378011) (lf 1117009265149542484) (lf 14832378011) (lf 14832378011)) (node (lf 12819292319) (lf 100062672109620) (lf 12819292319) (lf 12819292319)) (node (lf 140202833862863) (lf 134700912672800) (lf 140202833862863) (lf 140202833862863)) (node (lf 3473717) (lf 792723701350400036) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 7527172385566955733016) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503777987) (lf 7822338327135587500096) (lf 15503777987) (lf 15503777987)) (node (lf 13282128667113555558440) (lf 828752500516749320) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1695889) (lf 94567060111404) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 981890277923356712) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 8412697194487219961932) (lf 13893198023) (lf 13893198023)) (node (lf 2023655) (lf 7010429357724455305228) (lf 2023655) (lf 2023655))) (node (node (lf 10268893331) (lf 105562445267008) (lf 10268893331) (lf 10268893331)) (node (lf 105015642841255) (lf 7527136367765052981292) (lf 105015642841255) (lf 105015642841255)) (node (lf 2039961) (lf 134702523547656) (lf 2039961) (lf 2039961)) (node (lf 3293455) (lf 909808493958610964) (lf 3293455) (lf 3293455))) (node (node (lf 4228128799) (lf 1026943867054456843) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 1008918473160097844) (lf 106115691323553) (lf 106115691323553)) (node (lf 17248821409) (lf 134702926594110) (lf 17248821409) (lf 17248821409)) (node (lf 3178821) (lf 909828290939273254) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541666230281) (lf 83571943735320) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811084653856798556166) (lf 954846691000483864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514274869385) (lf 9150566950839874437184) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503584176538181550126) (lf 6494019600652427411464) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 2214731785) (lf 109960223064116) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 981896874993221672) (lf 12819226795) (lf 12819226795)) (node (lf 5704933443) (lf 8412724220483030745172) (lf 5704933443) (lf 5704933443)) (node (lf 69826438225983) (lf 747674509326467084) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84122774184073) (lf 1117002667811340360) (lf 84122774184073) (lf 84122774184073)) (node (lf 136352328261814) (lf 9371864818334892130348) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066955) (lf 1103489670241091596) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 999881587628425238) (lf 3195163) (lf 3195163))) (node (node (lf 14966579351) (lf 1117018059967332363) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 1144037459110920244) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 5460866824533992112136) (lf 15504007331) (lf 15504007331)) (node (lf 3211601) (lf 909820590197129258) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 12348883024) (lf 1335429)) (node (lf 106113677861009) (lf 1026904284635398168) (lf 106113677861009) (lf 106113677861009)) (node (lf 125907840311491) (lf 8412634131997808754742) (lf 125907840311491) (lf 125907840311491)) (node (lf 56631493189671) (lf 5682272789415183171592) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1400971) (lf 1035911484024225803) (lf 1400971) (lf 1400971)) (node (lf 57727649128457) (lf 1008900880973791272) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 8043735289215570313288) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 8191210127429340741640) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 136347495333899) (lf 10134659219) (lf 10134659219)) (node (lf 12953460881) (lf 1035951066443415592) (lf 12953460881) (lf 12953460881)) (node (lf 14832803989) (lf 9371981937213971415130) (lf 14832803989) (lf 14832803989)) (node (lf 2105569) (lf 7305586274501646270484) (lf 2105569) (lf 2105569))) (node (node (lf 1269787) (lf 1144026463994478603) (lf 1269787) (lf 1269787)) (node (lf 11732417495893667069982) (lf 9150611975841031946284) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 69825498701903) (lf 1103472078994309146) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195179) (lf 7305793446681575456800) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3342703) (lf 999906876395864132) (lf 2483101701)) (node (lf 12013887651) (lf 1008889885857579032) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167501956) (lf 9150611981338590085174) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9076870067985174806694) (lf 6051252706886319079432) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253969) (lf 123154362794024) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 139646432870440) (lf 24741897609229) (lf 24741897609229)) (node (lf 120960037978252) (lf 1035937872572366920) (lf 120960037978252) (lf 120960037978252)) (node (lf 8121147495) (lf 999873890375827464) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268876933) (lf 1116992772475125814) (lf 10268876933) (lf 10268876933)) (node (lf 34638307581975) (lf 918828887084269612) (lf 34638307581975) (lf 34638307581975)) (node (lf 14966907031) (lf 1117019159479009382) (lf 14966907031) (lf 14966907031)) (node (lf 3260681) (lf 7010510426915794632724) (lf 3260681) (lf 3260681))) (node (node (lf 10805747853) (lf 1008926169741606923) (lf 10805747853) (lf 10805747853)) (node (lf 140200551833775) (lf 1026926274868150324) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114587343) (lf 1103486373316771876) (lf 17114587343) (lf 17114587343)) (node (lf 3408183) (lf 8191237164420267802660) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284114751620) (lf 900803495471939608) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 8486421113790339317824) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 738665112659066888) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302663) (lf 1008900883591462956) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 105560230330408) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 1008918473831350348) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161192) (lf 666609716033650700) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 100615985488019) (lf 918844284206678088) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322647) (lf 9371810775139363586092) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101141145) (lf 134699301863432) (lf 15101141145) (lf 15101141145)) (node (lf 3227925) (lf 7305631311597431685142) (lf 3227925) (lf 3227925))) (node (node (lf 6375596059) (lf 123152416636939) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695649) (lf 1144026463994478644) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181475939) (lf 16443179088) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 1071957877524906022) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79791760605864921497911300) (lf 83572212269080) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875298467) (lf 981868288764755992) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 9150593972437638709312) (lf 1663051) (lf 1663051)) (node (lf 17114718415) (lf 7453250292487068925960) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436088337) (lf 112155286732811) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 112157300195368) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 9371954912317672259668) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884026638398) (lf 7453277316283856453644) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 101715631349911) (lf 981896878013235276) (lf 101715631349911) (lf 101715631349911)) (node (lf 136352328261784) (lf 8486457131592242069548) (lf 136352328261784) (lf 136352328261784)) (node (lf 999920078253801626) (lf 1103503963892465676) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178785) (lf 7305793443383040573466) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293663) (lf 126453166194790) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161600707) (lf 1144039658134208564) (lf 14161600707) (lf 14161600707)) (node (lf 6778806341) (lf 6272523563778688778248) (lf 6778806341) (lf 6778806341)) (node (lf 3342673) (lf 891809490222497840) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p37225 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dd28acc09301e60b0402280a48f2b005c8ac8794a39f044c0b4814ca39b00cc21e51cb83d203aa8e4c0350879471e11882608eab055409740cd819a1d5441d881b0b4d471617c8684a38701ac028808aa3371d54066507380a241ca0bbc1150341021e0bb80868ecf171c2d3476190761d823a9c063019a018c3a9884b0ece466c0a651c189be150a8d2d10f0e711d3e06691a50e9d46fe3bb87dca1eb0b8487a51bd8fba1fae42e87eaa377027c17680ea8933028424c51b980c603343a7885b0e7201fc0038264a36f0c74075449d814212723edc7db10b61fd427851b580de0bbc07551b388da13aa8d8c1dd012a46c287fc33f21fd46c608b833f224546be24f84eca35b00ec0544757819a1d5c40e883d0ced46a6261806307e646a28d5c0632353119c22351a7815e0b528d0d1a10199469642d87f509d9468e0318467089546863a9913d00fd1d663ac80cca33f1bdc1d1519d8a4205ec2b1414f80c605b40a7519b867a0a0a8ccc5c720d1465e89e87f88e5b018c39651958e9e0332132c26504ed211642f88450d39464e031828f007e01ea8c8d13d0f55463e031804108de01f28c6c3c7061d462e2e384f0a3131bdc33b518781760b4a87fc063225620743ca82750022001c87f512b80c61d043b5912aa30b018c0b681508f8b20ec3e25183a2521de2883c017019a441c39447a3903a1e8a8c0c2f30d0945fe12e826122fb08cc16847e58f921f928bdc057059645e6119825a8ea31d440665109819a44240d0517787b60dfa834c0cd09e241a43a7517585e61a228b9c1070641081689f8204a2e30c6c168511b8462446a8b3c16d22cd062e0c5837ea2df018c07780a500fa45b689e8748a2d7045c0a650ed80de43b2155c097055545a618383cea2cf018c07b81d5040a05348b2d1290f05458e18d825aa2c31ffc3e4874ca2bf041c1668320a2bb21443e7515b80ae07328acc81d0e61455e17782828f3721043cd5155809a073a86ec4f521b943b617790eca2a7426c2e546e18d7a1b828a8c865101f217c407514f8cde1a2a428c85310a145363ab80cca29715241bf480390be200a430c86310c2434a8a4c10902fa021a8a3c4e10b854516118825aa28701b40fa834f02c91e7642d879ca28303e4891479190961e4289fc783227b212c39e513780ce0a4c89b513b80ca053a89cc16d0409448e0329122a1a30cd43d4d0d10dc11e7e3cf87a9061542160279084a26f00f403d474790ba1d1a879d0f3061544d63c7913190ba1e7a890c21d07d11e3603391308e67074c06680a70e9e216c3a247278f1a1e5439387330e721f8c89047df8ea60332396c0cd0e9e1d4c393872d0e721f7c890d12100fd44ce42587dea26308ac13b512f87e61132896c117224944ae03d800502991ea642e87a8a24f449c0665125a24a0332894c84b0ecd449e3b3884b0ea544963aa90810299448e06687530e5a1d9c0a947ad8e661eb2890c009088d1d8e42d8762a2070194881511f82ce021a88ec065007e03dc0b690f180f603348788738a2370bec88cc06f069a0a0a3bdc83b0ef543ee87d878ca22f076c0a6511585f60d9a889c85b0f19444603580868eef21743bb510f90b61f6a886c0cd0ea61cb43ef8444a2170334884c777220f21743a8510581a60c82881c117220303343a9872d0ece053a3b4c76910761e4a87fc14d00f643f63b190fb90b61ce287cc7810ebb21743ae507b814241ea87bc7330f2920de42f883684cb1e5406687330ead097612e801f04c943d61158274a1e703343d390f190b61d3a877c06f05f643b61188282811b01ac04650eb8a42051239ac73510a24162874c6bd0df6439e82f86dea1cb0084871c03504b5438638986790e11437e11d823d0d6542962cb90a4a1bb144c39bc8090dc61cdc42b50db8d721bca86cc15d06cd435e05884bea1ab1afc32386dea1a71af437e50d1909e1ece42f87b2a19f214439a87cf0791433683e803684bf08cc02b825ea1971b1437e50c984020f2a863c3cb068643163e587bd90c61ef2861c5c91006217c41150c190c2218c3d850bf8b2a1bca85ec5890de5211e423869c900b214c40250bb8d921c222dbc5b721551dc639b8770a1732004406c863101942de4068863109942d60868320a1671cd43e08342a1631a744088853108d42be1c5838d065e0ada3dac8530f6942b61f390ab863e0c5c07550a98b2e02c410d81caa14f090417c82b6a14b086405881caa1471a8483250a185ea0ada84fc593085a12da84ec5c92137214442988248c1f1adc30750998e221baa84bc6c5072e0d0284ac01d006610da849c23504660e3a848c38b071e423e04f823305ee0ada846c53f0a6e04ba845c06b0216021a833c3fd20cd422605084d707fa12723e1c85b0f85421e03886d708b54216035810903120222841c7e1210320ec3b4507f81ba038c01b507d846a08dc359507b89b2127283cc6890d220bcc83bc4e101d541d62c784baa0e704240358195010d41c6084806b032e11ec044506f831a158a40bc85b102d41b62c784bea0d701ac085808aa0d3216c3fa50678142135c24a50658b2e1bca415c85f1055418e2c786f2a0c318c4828505f909a41764318860a0b71ab4354863b0c6a0bf414150598ca61b9282bc6c10dc5415627f8501006d414e37186950669414611c82f50515) (ReplayFast.packedGroup 6 0x20444028512a5a3162c2e381fd2546281c35e81af0396015437181312546281c35e88750122213c426880320ba144c28b86fd09e60e4c2c0838b02460cbc01b849109562642967d2a3140e172c2cc859d138e4b3628192cb8b164ac2964d2a3140e4b1e35e86e2a58b213c37152c38e421bca960c823104a200c42885130d261b8a951c71325454afe0a18522a57b17cc2f88036a577144420284bea57306bc95bc5030af946de18a91b6a56b1a7c37952b38d461bca958c1af0af94abe340867f25561762956c68101d545768ae83caa557086c10880eaa54f025404c85850b1a4a9a951d2a30b2e2644954c66513f94a9e4e3929113594a961c983caa5474a74950c9eb253f198c4fe529d8d6e1bca94dc2f9253308cc15b529790224a5642886e2a5271c8c379529189ea15ba947c6d30e1d4a3603387e3226643dc3ef800d04ed4a2e04d810501d54a2600e825aa50f16242c0506d893212741fb906ca50b1d1c3ee528387e611a4940c447234b469403f484380ca210c8418152a4ff010c03280f1014a20fc93ec7630e8949ee35b8260a4f3010407c829f08de01fa93bc591039d49d60208463088e49ce8d2807ca3b7049c8ed52718b7249be281857a8f0302943c0820684c71acc83e80370be2098a936c1e1067e0532935c0f5008e12b4054479f85761e7a934c1c12419499e0f483d7044118b6313862d0d6549960e1920ca4c71c6c379516b8fca1112884c09705c6442287dd0fb04ed1da619f916b0ed209d2930c3fb086d497e1f086f2a4bb05142ca81caa4b719fc3835259844a464c87d8274a4af11e404452558e420f92929c73924a3131c3f4524f80da07d4075524d8da61c542da870aa49700ec23684ad00fa49268b680a6a48f1a1c37952458216063e027818ea48748ec1e15241a252054291fc2f30641472e03691caa47b15940d1523b86520e3a91cc3a901d548de0fc9076a46b0fb42225233840e029c3c0c7470f0148c61fd843aa45f09dc00a8446a45b0b6c30d8674a0ef0bfc83b522b8eba04e2914d1f300f5489e25680a6a44b11ec0465223866a1ecc3e683c8a44344ec840872e87ab0f541bf51f3a3e61ce290fc3f5086d487601a8438a4371cfc3c28206a43300242225165a2ca44ea90bd09304b5063e0c79110a30744ec8c181a2a42b070c37952138f5a0c3a908d0fb21e9483e89e807ea41b175c379520b80a24442904c3ed088d481e1e98374a40b047c0b2520383b6045c89d520185fe47fe26f80eaa3fb109430751fb8f221fe28fcc70505fe0f0a851c4252146183a8fbd0f50ed2445a8fac763222d47ce3b1814ea3e30fd421d51ef831e071a8f6c74923d744a489d479f85b2089c3cf82ac87f70fec1fc86b2a3d3077c3f451e780f643f488b470185fe1c041e151cf8e2a1b4c2da8706a36701ec8d8c7390ec644ea8d6c7bd0f6146ae0e086f2a32b04240c4918d809e44428c5c8270b9146263a380a4a2df1e4c8408152a25f05b488b511d8db60daa1b4c6db06c50d861b086ab06d1218e01d80a490bf045c0a9475380de1d4a42ec4d52311099603382648e6703c4399472780d21c9a42dc1d52239214e07d91b29097131c8c5484985ba4632423c2e72361210e266912e9083024c8b7483f83aa473a0a7c1d5029d20f626291aa9077024c8d6407f80c601fa03dc06300f50206031808080fb018c03e408380c6020a0d0c095034109d603382748153024c05440ad812602b2156c0970559068e04a81a2889301a4224444780d2111a052c0930149122604c8488888b01a4222444d80d21132225c069089509e6033827884fb019c13e427780ce09da13dc06704f5054e032815282a301940a8414d80ca0532243c099090d029e04980a68157024c05542af812e0aba245c0990915021e0368086905f214c423482990a620ba3e0c8530f811fc642f87f08f4b217c3d2472b90961caa3afc84b0ebd1fa642d91948e4b216c39247d590b61fa23e9c7d50fa51eee3ea87ba8ee71f543b948279052209a409c8291025202641488089063210441847f390821fca3f3c8410fcd20b6420882c8e63218c39847c98f9220fa41ac7c91069207e3e4881e8fff1f243ff481d903a20f2419c81d10651e2e40e878a903720ec40d478590761e12394c85d0e511f6642e87d88f1321743c4469d90921a72398c8430d39005e39880168e5f1cbc00b472b8e56005a394c729002d1c963928016840b03dc0318204a1eb019c87a5117822e019488b51e583a605da8f1c103009a44428abc06f22ad429e04f90a6a143027c85050998d6a426224ac0a1092902f604d80bc8c231adc308506180de4182141c06f0505125e05084968937028424d428b80de0a2a143c06f050d0a160378284851301bc14442b7813e0ada22dc07108b505960368164811301ac044408f80d6023a30ac6b70c29184e35b86128a471ae4291408b80d6022a375c6b50dd541ae028906aa0e3014c838505180de41428f0c7150de54526036804d229105fe03681e902fe0592102c20500f5477e15c825a82ef02540bb473d8e7a212c3d5830ea26f03e489b51dd87be1bca8edc06d03d205f40b251d9851a0c2a88fc04d020601ac88f516b83ba019c19f916aa3af170c8eac5030b01474e89587c7903a1f1a3f7c7c90fdd4746028908a810f013c043477590b6)) (q (ReplayFast.packedGroup 6 0x3ee6038806b1d1e0a3c7dc53df80de01b41d78360a7bb444400f8282a7b71cfc3f08467088a002403e53d9a1fa05429ebc2db04c91c9e3938276a18f076c0ee90c6a7ab0ca41c553d385d209da907c4eb241e1fe29e8c04d02060222912c05324494f3e83f845aa79b137c22d53cb9f2a0a4c7c9525b8e26496a9e4c0e701ae060411053c789664f161fb8494a78704540d153c18daa1c229dfd0df05054ef683280bca777159c0d1519f83ca0bac8cf485f83b6217a9dcc06503c645329dbc50508061aca9dac2e104f94ece0f08152a76316242479270a307076c08b816923054ebe081808aa75b457437253ab89b6100c24b52aba5564e7a461d3ab1186092448553ab849e092c45753a98cf21b4438353a78d7e1b7a9d2c4fb27471b6c35953a1809e02329b0c6930d2a4d829cfc5910bb14d4e36a83af26a54e760f592faa73717bc30749718c22183c02f8970a73316742b4539781760b429cac41b085600da8e6c01d23994e4e1cb83caa723399c7e984631fa94e3e7e48fd70cbe3f7a9c6c26f1fb94e2e2f784550c754e2636593878e3a1baa87dd0fb00fd438636890e0a70b1c749c1c6cd0dd54e062c5857ea6ff00b4141537d8b1e4d9a9bdc69d101214429bcc59709754dde2078510a6eb12b42508f06a6e704d49b753718d724b0a9b7c3370f762164371536d8136006c04f802d04c20b4a9b5c09b013e0b429b2c82d0f6d441e19283368907026c04e9364890312042419106a6d34da4463864111954da6324864f13d94d9e050809b09754d962c8821d03954d8e2428568a6b713d42894f2d8d6a42fa794c0a1013a161c9ad4f199e4e383478c833f05263cb41e88f28a6c3144c9afc33726bb1eec405525d813600ac00d809d24ba071a9adc4fd0b014d6610a837aa6af026c04f82d2a6ab00b412d53538e2e1c2a9a8d27b05a54a0e2659282a69f17bc359534d85a64d2e00d802d04c145c604d809f22e14d26050809d0a0616ec2c150b3a166219a9a3c59d0ad54d16050809d23a94d0e01d807d22da20ea9a0c09b013a164410b81caa67f0c6c1f4533d85ea08e4142533b88de0a743038aeaa673463c99bd0fd02994cd61779328a667016405e4af596122bd42058ae6a66308fc12086b2a65f1acc120838ea65b203c41185caa657025c16c914ca65308c4142472580ce08943925327821a0f6c1905325892e12742c492b6a6470a7c7ee532185ce07943ef531f821a4c760f580eaa637043498cc1ed01d5482e084920aa62f3c2c0218f48a62b0f2c3e687cf0f662144829531380a20222430c86110994c4697d80eb013a0e3a4c5d31112be10344c55311881e10244b5530f894a128476c5273a4e61112986c4df0e0d4c2e0828edea613131423391a5a34a112a3cfc65f0f3d4c1e01d84a5014d4c162b38486a607016c0a2530185e20c8297fd19709d94bf63e98814a5f7027c17b80eaa5f30bec14152f78226045c7645189a3121cea880c06522014bd63bb81a0a3d7076c8f5877903414bce02f8036a5e3089c15f82aaa5df17d436c86b2a5db02cc1684f2189a6186422349fd89ae27f278fcf210a563c7a893c1d5224e0542975c5c91046209440188510a2e144c23086930dbd4ba61538388a5cf1ed43e751aba3560f92972c3a525c70ca41c452e18b2e02ec0e752d190ca179442252c9a0ba1be2954c5cb104e21a2950c64f0dbd280e38e86f2938f1b3c4d6c7190dd5244630784050a21227e356860e8a374a844e3851b140626b428d8a0325a6155c44f8135122126b62a489aca54f0bdc1e152a18b16146c50189db8d6a276a4fec3fd08b510fe05d82d4886b10d4010843e93b71c64379499180b212cc4b8c3f7086d23962ce85ca8a374a8428d89db0e3e4b24427880f0a36276c953929c8fe302ec25f451b81324b24427880f012a146c3f88971135a4a444e392a9132227f433388e50b1202ec951c1af0399281e33786f892e34a8c50380950132024c96892d5138e161c2918405085210b44b8899109ce12ba96fc42d0a454b760ae92db8db6150a96bc6db06c90d0e192839706854a7e35686110c1e017c1fc843693d71664869451b8262146c4ed929f138e24442c889eb135a1ae44a849eba546281c35e809501324a4427a88110f6a2144402833b0dbe14541228605080a18544f552cf8db605741b2529f8a36276c2c2929f13d61adc4a8c71f0de521d61c9838a8a3721d44d68131258204c428d8875135a254496989c70b924ac62cc92ca92a34b4c28189c690eb13ec28d92a3140e1af42ca86e310ae209c2e485990b3a4ac44e3451b82624a8c50386bd012a026428d86df109e21343d9880f20ba21d42b686fd138e0e4c48881af07160c8c19b4875a59e26b440792d12546281c2cc859d138e161c958451ba59e26b496b89c712a2166429088750122165428d857d0af604842a3897109ce19344c889eb097e1244307805525b317cc01b4951a59e26b49518a070d7a1b8c426885720ba209c37c85cb0cde0504344889f0e4208044a852d7a546281c35e80950132167494b856ca5ab16742b652d1812a026427984fd0ade271a967c1310132025c96989c7259e208c40188370a26145c34b8405095626442c489fd0cc2199c331866f11ca27ac30a868d059a12fa967c13125a6271c96892cea5a7025404c929109ea) (q (ReplayFast.packedGroup 6 0xb9c4238e39036a06cc7028e170126044c89153ed88ba262c0388f1b00d6158c0368e2909ce3ad42358ea327e6385c0b488a711161934216889a9e37117c233846509ca139c22e898b01c6037c035802900323c6c74b8d631d564fe421b856302ce4fb49ffc5c327fb1c4c83253f988ca119c035898b08ba117c75593f31c3a3c6c93a80e301be03442a593f90e421c4c11085c3231605a49f653f980d61194233845f1d5614746b186f2a7db1194233806b1316117422f8eab27e6387493a8d631e36037c06893ed231606642b191dd844216548ee53f3832614842b153ed83aa15940899183227638f43b285790fd64e0c75e5385833208829c1c3f3090d440e0ed9102a2c7213c744c7b30669383606f80d102ce088474f498b9d12262c8b185530a923832942c07100d63a3c2328e96a44701c403592849c1b037c0688167044201c40358025003205147069223231649d40b492859c3a119470b4e0d804a059c00c814501be0344110940312c223dc70688b6a503005400392809c1b04d4706527580e201b40358e3108ca38a2911c07100da11c42338f7302da3e928c5c07100d639342328e46a2c7155c8b786e91316458c74480df01a2225c11084e70d22222c2a480e101a20c840128019028a4b828b7c7192705458e2ab916e9d133a249c2837322c645be2a98884a2c74e141b98e89112e1c744c586b509ce419444550bd893e10f27c8c4150fb21cea74fc06d00d63a7a7adc46708da40227a6c739221e111279dd285014d3a2678c85531d113c66367836f270d3a260b3871d131601ac01280191e324e0c79d846708ca3a244578549028a4fb445e4e8980da3cec233806b08ca38c422f8eab00de39cc37380290032009c7a693e304c210ec72f8521051a3874744816907b639327a6c06b1e76119403784671ce6059c38e802500323d6c7a6826f0a9205149f6892e9e9b01b40358e3100de39cc49a833f0d220f447504f3b82ce01c4037806b1e7639ac75a8f4d05220a5472c91631d093d36035807102ce009400c88af0a92051445e81351c2d3cee0b3807100de01b423880791fd23d347b94f1b80e201ac78d904908e23aca78dc46708ca3b0a78cc9291e32059c037806d004a0064366854912c223dc0a281351f223c6a78cc16700de01b4035802500321b342a4938712c222dc47b8145026a3e447a18e11053e05b479d83db1e313e4647b88b700d60064013826f12de4f8c4b58261049a383c14b8f389eef04d428b48b1867e22c27b8d1930e7209cc3f44f67864a488a7b2c3ed24e93d6e47a826f121d3d2e0b68f2a9e6324cc4ec826f117d3cae43b93fd11013a7e70d8e9f1c2601b40358e2582d2389274fc06d1c3601ac7224e1b9c3605b40b78f1c9c373cac0b58f5c9317462c7b285531316386a743d16f04f9392e01280190289262e07180df0b86152429686b51d0e26b43748e4b217a059c038806f0052006421b8e9f1e623e9c7d18fa11f22500430e896112de4f8c4c54f3182ce01c4036816d27fe500a74fc07100d639247608eb11d4e1184a014e8781c6037c2e181670d6a0344110871d1e4d392e0b3836f1d0e4fcc9fc88b69c37152436689ad0aa6462c366807100da150c356806f0c763a7c7b38167004a00640a28e1b1ee205ac0b68f309c3701b40358e2f1c36392a74fcf6702ce037c068807100d6009400c822107a60dbc0a28f4b1d663b0c74f8f769e9701c47b8816b1e963d6c7a9833f1eef187449a4f7180e201b47bb8f7108d20a5c45b4e1b82d2386a74fc06d00d638bc19f8e9e9ecf059c037806d00d6009400c8e711ece05ac0a28f40a317155c8c552c9a59220828c5d409281e4e1444088971eca22ac44183972316432aa07c06f00da1b3c1948366a813225c7b288ab0032009c37486e7281e5044440826128124f8c44e86c323161bf2a08c8ab28221b142e4882120ba453c37c5411867a458aa07cfad10ed5026037806d281150361e4886b8fa621aaa05c28d1d1150261c993eea317462c43454078b1606bc0e454058f660cdaa01c969110a08044a154019f4211bc7d34f658aae1b242a98f65116e4fcc2a493f8a7ff3dbc7bac4691ee94fe6457887700e2009400c88bd028a04d47a88f5988d23d629f9c8b700e201bc035802900323ac47608e6f08c21874753854911924f8c21d53ed826a38727e6c8030a2d3d361b788b110ee009400c816d02d60cfc2a481451e660f4c7a64f65a132155c2a993f306de1b249fc8e8780de01ac00c80271f5a098412d93e31eca3b04737829506363a1a7b2c06f00da01e4494896f04de3fbc7b2829f02da3f341ed93eca7f31b240378019004e22144408fad27f209849fd93e31fde4ff6137889ca7f701c40378469052e3f9a9fcc07100de01ac7588ec11cde1874328889d27c6226a9fbc2951ca94fd62348fa6a7e71b249f883749c87390414a8e4291c30a5c14f8f8c91af0eac1f348c39186235c124824d11c13c9e2c586f29c1b01bc0358f331e4e0a5c70653f180de01b41dc93ef86520daa9f6c06f00d639247c882971f4d458e00c802722c60dd27d6c06f00d64fb49f78e5b9f5a0a5c72d53ef80de01ac148829d1cdd4fb6037806b1d823fbc1478fc2a1331b2484c53eb85260a3c7da53e984ca4f9e00a844ca7cb0a3c76053e380e201bc9f0c5ef0c75) (ReplayFast.packedGroup 6 0x1f1c1d086f502023d3c8918847012638e40da8e049e9f01ac0388d5d01c6037c26384c31d663abc2e185731e9d3d4601480190b1a3d427d0c06b00e2175c2ea8fa0a0671ab42914e178b2613ec29145cf9c2e173c804c07100d63f047518eb108d63ad27e0cf7f1f813f86038806f1f3f1b5c31d4f7f88ca50627acc5970a45173e2e7846f08da3d648194f6d82da43fa7a7c95128213cbe36988aa9e3f0b0405445cf9eb2385c2e7807120123d3c6f4903108e23c7c79792691f3d3cbe03890092062131c7a7819300da3db40b68f2e9e3f01c481884c701f6064c0368f6d1e3e3dfc2e3816d112d3c7e038806f1fc201b47b680df01a208841e981b31e3d3d6670b846308ce11a481e4f2f83c617142a78545114e223c372884f1006145427c84f52276169c40f876c9c2f3c3c01280191e5e385a78dc06f00d639bc07f8e409c331f4c1e44e179e36385c7ac8e1887bb0f743794e1980d6386278dce1700d6119c2328e1c9c2f01c40358f1b1c2d509628e86f2a50b1d643ff84ee9e373c6c7874f5f80e201b435686a70a853c3e0358f0f250a3d7c74952859e1e119c9424f0f80e2404403580711e1e3a3aa11c6b10d56150aa10c0f905260b6c978c7e922021ce4002807aa5d708ac132525985c24bc287fd21b00f51e36170878ca1d70a3c92c502583c243fa7d0cd5d0de53d6e43086e09ea3163c21b4e4b8952121a31ec28d27ad174601480190d721adc21d45cf9f423d4403590250b9e3afc74a845f03263d6c75445cf9ea218f47d0902525d601ac2e785d11c96117c87581931aae1bca875c025003243ac0358eaaa83f009400c86b90289392e7d0806b1ea218f47258e92a7e306bc9ea52eb80d611942308ea71e363a4a911c6d527e140967d0863d1ea201ac0388e8f1c97064c7254fa19ea201c47d081931e1e3d7c8084f0f80e2119c7874fa19ea218f4725c5451c953dfe7cf84671f413d6e2908e4a9e37148478d4f2f8a42064c0a24f1b8326392a31ecf511efe262c4f18f1b0c7a276432386bf0dbe213c3d988031eb6118c79790250a96269428a869b066e24227adcf7f1e3618f44ec898b13c6191c7a8806b1eb63f0231ecf1b1efe3d4431e898b13c601ac7ad92eb1f833aac22f8ec09eb7278c22e806b27e64bac74b463d88ba01c4014801908ce18f47e08521281210ea797c193283d3c6e7a88f2f2446262c22e807100d6158c0c98e8f1eb63c6a911d2231efe152ca0f53ef92664e9e36d93eea4473d4428f86b9131601c40358e8f03264e9a797cf512446262c22e807100d64fcc797522393163d4422e93f31e353d5619f90269ea3488c038806b1c2f385c7a884711ea93f367e6884ea5d7191c9755223a446119c7ac541f912e01e445f541da3e6464a975c64d13b250244ea522380d6488c70c422f845e08b43984f7f80d617142748f7f25d63862a0dc7e1226642043ef800b22754bae2e2898b1efe1174038806b25d6357474781930ac6147c9d3d2c306fd4bae7bf84e925d611744c5806b27e64e9aa0cc4611d4d505e899844ca5d73dfc0358e9708ba01ac7bf84e900de399c4c580290032118430e8e8d0a4210eca048a0125d626aaa0ac87720b2229aa09c5ef0c21502ea058e72a74f3a9c2308ec08e670254399538585ce43fa7bfd3851efe13a49d3863d8c7a11744c593f320664ffe231903ca06701c4823463d80e211744c5806d08de11a4a0a93f3032640cc7b6852d02da4f8c31e53a7a70a3dfc274845d27fe4e9c2379413282b262c03893f3032637a47cf85630a3e5042a09c46f08ba262c038806d27e6064c7b6816d114e191c44e53a788ba01c46f8806d1ee6262c0c985630a3e50447d2816d113a229c84e93a6a7ff13a4231846927fe40f2a08d2c323b94ffe9c28f7f08ba262c9f9538589d23d649c253f98f660cea9c2c4e900e23d4231ec8a70c9a226a31cc63d0d4e18e28eec0df01a24e1286dc1d51d8d409622e898b00e2158c2908fc19f8211bc23190149f834024234900e9eff13a478d8f5f88d2407a78dc071202113a6038806b1e3613a4797ce8f1e1f11c480a48718ec60532274c87108da3c6c22e898b00e201b427481671e1e3cbc9f98f6d02da3e7a797c98b01be034411081c107be436c2b14f1fa04a211c7bf4f0f9e3621c4274806d1e3e3cbc0b3845d13163c3c2b14f1f82de05b478f4f2f80e201b47af816b1e5d3c3e35c80df01a24772274c8711e36139c27493f927fe11c4038806f00da00640138fe91ee63d540cc81131f4a053c3b290810e8e1cfc8c991371f823ffc12d82b9059a20ec78753ff88da11c478d84e708ba262c038888b27fe504444d52df89f6164c96f5411a06a10b42b154098dae4f8aa00c6bd0df14ffe33188a0a7f321c423684711e36139427384e91316064c453888b0dca213c42688571006417441385cb10da04c4038806f00da018428b888f0d72164c2908f6d1fc2460c86988ab27db1c4c3795183867e0b9c893487189ce3c6c03580711d6621c427284e927da059c0c981991c2e391c035807100da38a40ea811300de39ac07180df22020ba417082e71d6e39f474d87050b8615941c291831c7121c603580711aba038c06f8099012a21c47578e390af24ffa9f6c0711e3601ac0378e6b00da38a427284e901be03449f68e4704420f4c74d81e1067e)))) (q (q (ReplayFast.packedGroup 6 0x16642a184f30a22200c41185cc845f09c4436887307ba117420285cf022617540148019114e3c5c21d8563111e37a4371884f10aa213440187e70c7a22ac78d93e3113a110c3238473007a08bc0f181e11eb508be030913b0eca1ca4038806f00da3fbc7d3822f0ba613cc2a14f1b84e2229c22e8f170ba2158c7a8887307ba1b5c44e86470de6175c7d34f1784e221cc1ee8545112e505442b88270b9921ce1388f0f08ba21cc2e28f170ac614749b8837e9e2f11742e88f0f0052006437485491ff921ce2e7816904e2225c2a785cf02d209c444b845d03aa101408985d50052006445385450876223c89d876d103e37a443986e309a2169c703c84f09ea3f8a6f4c6bb0d7e4f8c44e487384e2173c0b488a70a8a223c43681d507ba101408985d500e201bc371884f10aa213440187e720ba18f445586fd0df219bc26982eb0c72440444e80f70c3211ca31ec07100da1b4c2da854309e61442274c6f9096b417c37143dd8b9e0f740b484e901fe075425a43df844a18f21eec5d508ce117478783dd23161744014801907be21cca12843690e7174483243dd87ba1754232846708ba1744787806b10e6382410e8de887bb17541388f0f07ba151428e845d0ba25044439c467231512c6390837e87bf0f7c8ee43dd88ba1744233802901460f7400c8437096221cc8c585d720c521ce22e85630dd21bca1eec45d0052006421b85970052006425d843684e317542e78f0f04e20f74703819900de01ac4398f1b1c8213a4035806f033239040ea8167096921ce2a885d50b9e3c3c13883dd1c0e1194262819902ce044c03085572316075407f84e9227621cc4f19129230644043c182db0416433c3724e078332059c089806f00d63ae47378e4909960fcc0ea913b0eda1f94226861d1d810f761ee845d00520064703854b086d381e1ee82711e1e06640b385cf022601ac24f84b31c0e3e8472481d51e2d3e862e7804304e23c3c0cc816701ea462c0ea84e92465381e13885d500d6381c2328e089e2f47b487f4ef78d461a7c2a14ef183aa3fa23b0c25b0c251c962cb84bc896b081c0ea811322c90f7680482718baa11a423385cf1e1e06640b3806f04e21c9425a8fef07ba03dc233803d02263eb491443dd8ec2117423184671ffe11a480082cd07b912d62338469096a3c5c07b803d0032009ca1387650e8e477c05244b588d2119c01e811300de3bc47f784b51f853bc607b846700de3bdca0e8ef08e4b119c9fa44b5844a0a3c04980ef23261ce43b191130e4a44ec22180c704ed09c62ea8f0f08d2119c0cc81671f4e175423484670b9e044c22e82710a3a12d40a78029003210dc24f803d0eca1d1c7d08f1684e3165c1384fe390061442138c5d508c6119c0378fe303aa03dc2e7803d0226038c03080290b16125481b809909960fcc0a791010eca1db439487e504e211327ffc5d11bd53ff683284369fd303f48804fe7904e1f427dec6b106d53ee624f84369ee71e0c1034f6f8f16095225ac029003212d4a174f5583aa38a6089913a8ebf0764103475b83c644ea2eace2900e2175480a8471202117562e78e290eb606642ea807100de1d7c0b5811310da3d541e991dd0ba63dbc2388fe71ffa411489b81e323613dbe0b5807100de01847f490471ffe412416d80fb226e078c9294f558ebe01c40378f551fd2411c7ff902b05b603ec14990249eab01c4037847127f63f9c7fe902705b603e4812475f80e201b47aa45d58ebe17527b6cf6d08da11bc8234f6da06211c481a45d587b647742ea83db241a47726f4d26523b91d7e22e80710ba237a23adce2900e21d6c7d2807108e23e8a3adce2900e201b43ad875f03aa3d567b784711ee51d7e71485cf02de01c4037806d0ebe3f9c7b78ffd0ec3044c8f9475f9c52173c0b780f700e201bc23884e9040e1e0c89e875f226e3fa23afc0711ffd1d6e71480f70b9e00f4038813101c201bc0368f5509d21d6c6ed8fd51ed250ac0ea8f6d0b2249dc7dc929322bd1d6e7aa84e91c5211c423685cf02de03dc01e813108ba0384068807100520064a18811303aa1d6c1e882070f060c843af92e10272143421b903489d31714274475b9c523d5423894330b9e50c4089816f01ee00f409880e100e248ac1e294350a1a165409c81cf0eb61d848af87630e7e49b48c98fbca86b11742e78e291eaa11b423894332862044c91583c50262038406880710052006481a843725c20c82a19c07100de3fa2a18c07100da3dca915c07122ce0cfc8154f559c52173c038806f00da40447f38f6f022648ac1e283d11eaa459a915c13100da01c47b7811302de03dc01e845d01c20344014801906424b84823846f27f640c403d84370e76143491551f3a3e644daa17c51d086d50b62c484baa85738a42e7816f026201c4036806b202206742748896a8531bc40e74de99bd211bc6f854278226053aa0cc59112a13d3e0388019004e49ec6e143dd81c203441ee83209c5301c403585cf1d1e3d3c72394191d621714035807100da38a40ea811302d244ec894878301fe081aa0cc06b00e201b471485cf1d1e3d3c72381d5022605a489d91290f063ac407f820709d3171c27450ff80863e8607880a69e9f01c4035806d1c52044c7d08eb123ba0f14035807100da38a41e98e9b03c201bc73583db1d0a0b6c19f81530ed6) (ReplayFast.packedGroup 6 0x51d4a4994a7295252aca5d94bf0cc65304a308cf6a9831af405d859708fe1674371884f10ae203c41392d50b96067c0fe81caa97f1af405d847f0b2e525627a9494a97b04d486e54bba976198c68354bb8176422427a8663296552e609a936121b952ce95d86e320ae1aec35f9361188234dc09a8635151a1ab496e54ab8b2e276ca5694ab0cc63412a55d4930cc6165c4ed847f2956518469554ab89ea52aaa56c6631a7952a6a5b82b3285652b4a5994a90cc633caa54c6bd0176198c63894a30dc60914427885925760b543d987d30d360c0419b94a9079d52dea498f50a967198c68e54ad8b2e276c3318d1aa94f4b34a498597017651d4159942b13b6242c23f94a7295a343c6868d030b2e52cca308cfaa9671674a5992d52732067c34d81cd039604c40fe83370f7252d641385caa967204442886e12963193c58654ada92650aca3084f50b2e02ec23f94ad295e1af4a4a54af817634ec95d86e50c9e2cd2a56c4f50b2e276c23f8d311a8a52ae2ce93991022203c40288230b96144ca54c1fd02624b82a53c597017651d4159942b13b6242c67a8d191a46348435e94a1294552961bf8dbca9471b8c42792bb0f661a6c19a54a1849a2c5aa4fc6c5072e1beaa4ec6c10dbd083610680eaa8eb513495a9455070a1274a3a81cd039600cc010949984260512485c2b32856242aa4ac6e3109e200c4078513252204c40cf81cca857165c35b86f301764b0c38f93b5083e50aca48c0e309391fc63f88be4a577165c95d542b8b2e028420f8431093a00dc06b80e7035607340e5813b04414aee42788032575242e05d859708fe50aca4894950cc6242c5ff89db17fa1af4a4c949b28c22fc2a4dc4f50b2e51ac40888052575526623f866f09b641b45f8946b0b3a204c43486f8a92b242ca49847f0fe2518638f86888fe3165ca3084050fe1242e48580a129265252a4bc69f0e0d52562cb8713256a51548db868ea927136c24e83f7276952465f6948f8cc62fa2a46c6d70c7d50de2f286bf108a50daa45c40307ee183aa44c24104661842a43c6bd290b4a5ca355483884a4e6a5dbc397176d42c62f290b0a84b1b8c42787b310065092a40c24528ff1014309547da2c61b92a3dc8510dc951e626d9477a76e1272a3ac49d00524beaa39c28d0c4951c61db8364a8df100401986b50d9a150c9db832902c94bf668d84f5079e4bf49cc546da7f2213aa35c4f5273142de27a93990d7a42daa34c6d324b5519e01b833128cb141c35954638a86055c2b150b989ea42e4948546197da2fd4604945f89ea4e6485cd0b90a2151763568542a56b496c38992b4a8b7141c0b092daa8b3141c09754578b3a3d6aa2ac3bd2899514e82e93ae9913323c6448c11271a2b7aa28c02104c1513e38f85d8a16f42dc36f544d8e264ad438552ab85ee4aaaa25c31905a9280e35a8a02a8930394110486190c21b8aa23c5e50ce21982a22c2330c25510e40587bb220d45768ae9056a883109423e543f83ce03aa7a8c31b1ea150f621884bea24f0194893543b86da0d82a1cc22f11ed50de42786dea86b0be4346543388f60672a18c51726ba0ceaa17c22f12c150ae5f1866317c9242e4858663122d509e364870aa84b144ca0ec69b066d2ee682b8bb8a41f03ec907478181e21e02884c1dd22114f6e26d9324a79703ec9ed48e191c24f2a9c6c64927195056080830ea643019c990530981f64c22421c1e31085504617183a28ed30b9c3b44fe981363fa2933c10d24cd3c7e0228f1ea7bb0bbc9ee4f7f88d23dfa9ddc1df27754e9635c93a4a44f03d4913531f85e24c7a8f5c11723d54fee38f8690a49703d492553f585c60aaa425c0ff1095212607e8848908300ec420526f8b1649ba9e9c587245138b60f98e2ca76b165c3f8533f8e424cfa9d7c397219547e60fc91f8907f019441f483b81de20ea8efc71723bd4ea638993a8809b01349d750bb8e2242ea940d265250202f29b8c499092e13f41fb8522a503007c01082b701d2125a93bc6210e4d49d60d7857d0d620e3a932c0d501ae0adc01a8496a4a71aac1c4523382620cea915c21d273d48a60d78faca3e708c414151ed86520d8a8efc3af278147761778288a36300c400e8260a31708c414351658fd244de007844484f34a0413c50e78d5e18ea850c3350d36144283bc6b106cd41a687e807ca0c70f6c4874727a5021c9a824c4e103f21c142e1504584564ed2812cccb0cda2de2804c4671ed9400636c85ef0c693ffe1c782c721213ff6207840d15c93c5e01d8f169fd301ac08190769f83089417382749f5b13f42be4fa18bee00da7bac6bd21ce1be27a8c7210d1d3c6e11c90a09e2f03bc8c4807a9e1f012c2358607082938b626c85790b8537a60939142921f0434a0c822090e71b5c31a486d83ea0f0a3f3c2150e2e0f92373c2ef050918f616e810120d1175689984448b9f18849e944738b2e073a117c22f08e601b403592751c5911ce2ea822f00da119c7ba422f8baa11cc231846708d208bc81e44738baa08bc0358fc087bb1654291427189ea1442117c3dd08ba3c3c2ea85cf00d621cc117816b04e2392428e845d0ba21514a0842718052006421d940900de01ac13884730c3a39ba239c9ab026a243a138c06b1d8108be11785491e1e08bc373887307ba1014138807100da223c2a788971316)) (q (ReplayFast.packedGroup 6 0x127426d950901d211fc3778721175a028c27a87a51a62545469f946b0b3a1b0c4088813100a21a49d786fd18920e4c19483890a220adc2028b178be651123d2c6bd0f4a31f434683010dc6028423f884f10b2203c3e992910792067ca8247a588fe521a162cc010c922aea051cb8d17da2c5c69086bd18ea1b8c42c87d3109e1ecc3d28249060e524c19a83c901460c8c1c992e905892eb6050847f1a4630246a28d4119221afc9b086e30262213c42c880f0fa64a440cf81c9254a42ba503c47f175a205470c8a07277b2ea43358d38940f281c7dfd3151a51281e35e8a069c332e343358d18902b205469d4bad975a205470c8fbf262b19ac5cb4fbf8cd6521c5d44e198cd62e3240ac66b17551fc696688150fe250aca4747f1902a4b34153948f25fa0c6c9da87f12629205696694b31029242ea45849a902b1c8496682a708fe2eb49de8fbf276a1fc696683f708fe0a9c3f880bb28ea028497e890b06020b4c12291b100be00dc19790930712067c1c9949329764a4470c8814a927348435e94a2a77b4b34153847f175a3efc98acd231a8a13d4a574fbf88fe126c01a802107ee4aac7df90b78cd2337a7dfd2330b3a42dc13086058c0618147df50b7a16e4b8e3348ceca55719a466c52338cd233ba5d6c6ef1a3234eca8c94871a510a9e1538b95a59a2e525d2d4fd093a2e6626d950a972b1c6435a9065171d2e46141863a971f1c64a474b8b8d6e50625acc5910de5198638f8b8f0cc10a9e5ac82a70e3e4b345c58b8f8b1e513c5c780e901ae539c10e8320971f51d4050849d20da008408293bd036a1a941c792ab07152e2e153871f259a523a5acc2a70e3e4b3433080bb2a5a41b241bd4930d11198638f948e854f4b3491986b72a8a53f424d82a70667165c96142a7a11253f424e84db2a120ccc23f82a70cc220dc3338b98906f51ac2ce881310d2550c3338ba48cc3199c5c742a788fe0a9c33086670d7a2e5441b884f0dc2192454f48378bca13d44078837108a4a44a9594468cc3199c5c342a7a90e199c35e8b591716179433886e3109e213441b905d0cc2527c37d82a716a20e4c9714333a9fa1274a7f86ef2112136ca8480e92a8e0ccc5afc66717590cce5c884f5014211fc3338ba716be179435f93610dc604c4427880f108a4a44199819f215e07241c981fd26292e463338b90aa8f199c5a65545aa8248caaa1c6710d861be2a59d475285652caaa0d42b259a51d4a59c49b006a00cc20194eb12e150ae966942b121602ec12b82d2a58b0c9442292c4940f51ac2ce881310d2281c344548faa5a1262919d233259a11fca4794b32a72521c331953f8cce2e4aa9cc6632a6552ce33194ad8cce2e22a47c663290b199c5d05233a59a48cc390831b29ce52dc24c52fd92164e5a919d2cd295a523ca4294b32466198c6955233a59a11fc48580bb272e0b4c18082450cc6321468d92fd28d607f440892e10f6a48caa59c6bd121602ec16982452945521623f94f729f21af4a4286632937199466b548fa95a4b34a5992cd08fe02eca47949b2a7152ce23f94b30cc62ff2a59d4b32a73198c5f854b38d7a52cca42866917a952ce35e948517d152b6a9c953b295a4b3484480bb2926198c68e84f5296554ee331953aaa7b04d49b0553b8cca339aa9cc66317fd54de01a82b6aa570a9ca955535a9fa53fc24e55338cce2e7aa98c66716b554be1378fb2aa5b136c344552b833e0c8c1c755298d561abc31a53dd82164f72a93d35f0a2d549641987e2954f09345535523803e455a952c1fd254954863318667168d4b6630a861108624b628bad1750d2146068c08690aa3f1abc848551d8bb60914308551b8d5e183a9a7c6db269d54664ed8d38aa2f093c8b1d16320ad4ace0d792b2a93302c40e59499039954563908719191d544e0fe83ceaa231b24383550f86021a32a86c325066949d62c59274aa171c643445509a82618e4346900121d9541e3319500a9fb00d401094fca9ff03a406b94fe967f199c3328b3ea5674acc2be5505872642baa81c329074a0e2a5b9d5030cd619a45b95503973a19b467155018cce19945b754ff8642539aa7ec40307ee1d82a12c06d0a854d869b09424a9f719943318bd8a9f319943318cdca9ef19943318ce4a9eb091416954f38cde1a22a78c66517bd53be20185f8a9db0e4c1e454eb81424e5430786150806096401b54e98bde1844307825907ee41fc24b54e789b61a3aa72c3b90daa1c2aa0ed41d0a29538e19492ee976f2edc60454e187fa135c24b5253a4a61c2aa6fcc3520ae3492a6ec4f5286d458e1929162a5db46dc97680eaa9af194c3238b24a45348a4a6b54dba8da1b8aa6cc13d006d535e05d82b328ea534c2c993b529ab02841fb8521006e06ac0e654d38b2610bc05c84bea9a3039c1e154cf8d261bf2a66c5cb21361b7aa65c6d30d6548a62c99228a57f164c21792bea84f1c44a1354c9845e25eaa63c22f12ed250e1178942a2bb0e5c8ae54c5845e25d292dc2b128ea496c385849d07020ef4200840307ee1acc98886f1016612faa61c0e909393f9e7f383cea97f4aec37254bb9922526c63e54b982620cda19cc325067152ae05d859725c2072c098819f066e1a6c2b754a9884a4ed2a53d4b91525524609a8336a8eb00a4a4852638d6a498a485d2cd12160acc05d85972856) (q (ReplayFast.packedGroup 6 0x346225ac0a30b261ae437987132052028c21693b509f612d25cad3f910c908de5ca8236a5db1c64914c6b920c92a7e127824d153d1466177868a846f028c35c858d205208dc28c849b07ee100c30794f697e70dec1f245198146146435c93fc8a33028c5f992290a324ed2914cbf3205208dc33180a325fa02eca69859328ea1ae423f8d1b1a7a34ac2ce922905a64ed4a6a832f20fa424c1c486bb033e0e4c37e915125a92fce0518237205213ec5f94e19986631dc1cb8d2497e712d4a9c4bc58b3a4eba25ac4b5065e2f125f5c6d90bee1aca5e2c593085a4bb429184bf03720e3a211c24f049a2a9211bd029046e1264a349029046e108c5e28e1929f52f1605186b90b1a198c5e24bc18d7a2f045f98beb14861674670c20125292f166708423205208dc24d83f70806100401980350932039c06b947501461654291814104422f143078be9177e2fc452093778b3a080496fc5cb2137426c9634bf780f205d25e2cbc517be2fdc5ff8a4929d608045e884e706fe3e62670c423167e08de05186b927fa028c5cc902919c200d4197849d01d2039c96f82b307120f0c05d82d3046e4e9296fd02919c2028c21192dea5d33c6c1c452dfa5be548231fc6ad0d5218fa96fc32f0b2610b497684bf071e06e496f4ce1814640a42c9947519c2534c05d94d5097d33860518423205212d4a904ba78372148a5acc38f07160bde17b82b6896b2e642c99475085a53f497684b5097e127419480b716b112d62c9842d29fa4bb425f849d071e02dc0d5907e884740a405184b508452e96390922a896b2e6424c84db1c3212d25ccc6b916ff164c9614423a052108c24c946901461ae45bf858d8b1a25425bfc6632052108c051849b07ee10042ca8523026200d4201803308fe19945bf8ba5174e1af45cc94e919cd2e9e33286e329b6213c12287b3101e184c19b953b19ae1a6c9cc4ba58cca3384a7c86bd174a184a5bfd4fd2a01108e3318422953b193456a489f849e2a72211c0a3113e1ae49fe8422913f1ae439ac71f20c9108e051902908fe2e9c44f94d3245202ec97e82d318e231ec64393b504c22b6c211832f189e1cd4929489f8f4a164c2168b7f25da12fc97486bd113d4ba69748c8c974f028c5d394d3245202ec97e939705a60c541309093046e0cbc0d38389274a0f0a5d3d0290146164ca3a847f174e4ddca22842f09665354197944d2a7d51162c9847f2a7e5114358944da58e214492994aca88b1af4291866702822e243718a2f0b3a215ca15c20129694dde35e8593085a4bb444f84be974f52142c9842d16fe4bb425f889f0d7e199c5d352fd885a4ed2976d4fd29862c5a974c6bf113f227c974463f84fe18fa974c523026206e4371838f109e0c8ca0252b58d7a536a94ad1530dc540be19493a4a0534f4c0514ac38c9e2b0a675c131220d2e96371824528d92e6635e86bf19d52a661248b1c8f4b198ca9845a381fa0f7a153c05f00b6148a051d2cd01460a9c3d28a990b462e9468645a3a59a1e9454c94fd093a136c2d180a3054e4b345cc87a516fe342435f8a9929fa127426d80e701d233d4844847f18d654d438f871319f6343c2ce929518520f0c1cb8f5b2052186481752958652496e94a92538b3a204443392d52283434c0cf8874953355043d2cb9921ae028c1538d030f4a19ac5c047a581460a9c68680a3054e2e643d28d0f0d7a2a64a5886de953321643e9884f101e1ecc05182a717ca4b345cc94b718d633d423f8a9897334b3405182a719a2126c1fb84030cd2183c68142a797320a9c86bc6b50e3241925ccd2cd09322e6415350cf8d6a0ca436786b2962f2c5c15b4e198932126c26d8f5129f9350635292c2991f1aac31d45a38e421a2225acf512a0d0a9e25a92cd0b460a9a41bd0cf0dbd12d641b8b8b259a028c41b890b16fe12d4a158b838cce2e0a5bfd0890bde542430784db083e127225acc8f01464b34a1586670d7a2dec5bf8b790b3a12d4aa14c8f814650ac3338b84906f198c41b4b418cde0c04347483796824b3438f80a30cca199c667883716f92d063318b40989342743704bad86520e425acc0a101d2039c246803707860cc41c44b41a59a028c3f88cf31a0e341467b866729822df254cd2fd2956281e18095128fe3198c3328cce8e1b199c5a045a58d6e2d621ccc24f049a2a62051d2cd01460e642d1c7a50e1a168ca3a849d006a0fdc2d28681056e1c4c832859724a61a94a2a866126211e9638992cd28ea02842cb86f3256a5134a2a869f0776496c976470d8e260eac386925309b61a04a9b849c8cc3165c86b45a58e261c1c34f90648b471c4ca7f439981464b34153d4690931046640e87e281474b3405187190d6a422437985970932126c073855728dd028e0518b8b01464b3408c866082e304d42894119a59a0a9c051871f0f4a1fc427a871f08fe281c6038a09273e48ac0fe8217191e2a4409a85131002202c40687d30ee61eec2b483cf079605c40ba83370b4a168c1cc839702324502503c47f0d7a281ca5e8bad0b1e02eca4a4bad8e3e4e7c10b8a890cd229b2503c4f517f616443719495109e02ec401937717b51fc638f87a517da346469086bd273e085c53f81350dc6213c3d994a106751e966918c091a8a4e7c10b94a681470a9c96687f1140e1adca7e849b20ca422450394fd0936) (ReplayFast.packedGroup 6 0x2ecc84886109a171adc9a744a38ec20ca41318b771a1640942ce86bd0dc6213442b885120ba209c92986f90b92196c2518cd0a52f067c5bb86bd16da3f8c94b8ca49fc751bc332866716d5329627a934696db2db466f866d172d2ee66528bb89a1733343328cfa994b191c3248ae6988f16ec966426384c630162cb93ec97bf144440588090f76215c8294bb9994a194c5854b838b2e02dca1e470d865e0e2225ec3250d820d02131c2630b2e1adc96142638b2e1d84131841f084a10c425e8b831766184484886b10d562e14218841f0e192ece35785f316b12e1628185811322073483781ca97070e2c1c69455065e2ee2386c5970d6e1acc84f8331070241fc24e84bb0136529c06f80e1248512f6131841f013a06ac2cb8431035e069c5d98b83097a1d8462384250d6e0ddc1bf83290db62f7c1c48393076a096c83e8027170a19bc3864b8583324fcc293948908e52e0e96c8b5f9ebe1842386c4050d6e0914306825b20fa13cc293863b16be1c345a58667180d1c363868fe30d7a1afc602470d8e1a2f925afcb8517061444400880b20ba1eec19a8b5f0d2a1bea5c1cb831a192e165c28fe30d2a1af435f8cc31662194ca3e4b85970a1af435f8d0a970b1b8c426885920ba1f4c37d8c6f16222e14a12c30707913f8e3718fe3109d2ece04e8e2d0b86038c07484e125b212ec8af868c897b4bf4131841f0862027462381a7084a50945d984bd0d561b6c1c483c30e020bc43464c03979e300c3258abca84b1d840518263084a165c3b085630a5212ec0dc81b5009a06725efc34d17bd12f60d5809d213e4f3ca1294ae84c751142cb876104c638b425b4263835602742cb86b7014612f405b860f0c2a1ab435786a71ebe098a5afcb5f1a894e6606c9398a98708bc44254898162264427180eaa8ab027401194b4988f52245dc4bdf80de3c6c5eed4a707112f060138243056a03aa5dcd4c3295d2e9e04e80d901b60f0ca5a4b3d813a00b45ac48258d7a1b0435f8c468ec316544ed8761167a16549f68824967b165427e93d3035e160426c93bc904b2e9c3b084330852108421685950d6e4b0ca2a84fb0a9652c45d98bd717ba209459e4bb38d6e504ca0486d720fa52ba412cbdd09ce33b45d985c9104a21445dc90d517812ece5ef94f10b3a2ecc51e94d317792f7e604859d17d92f765ee8bdf14722ec45dd94d384024572a2ac5950d6e4b0c3b0843308420ca427d854b0db640bca58909f16b252bc0d380e329a52cf63368b3c8ec316549f6859528aa13f49e981af0ec151562ca854b0d6e4b0ca58860f0b2a13ec2918143027a17cc2f8945520fe535606f94d38b863d7a5ebcbd70cca2fd2a61c0e1056d53065ac81c9039a007c10c80bca977524c1c581eb039152e63368bdaa96f16549f654b587160e3404f94a6a967027404f838ca963033c06c822124b952bea538037295706ac5ac54a7865e0cc401b54a3813a026c0e654a18be6090a5d3c59527da2e9aa45c38d0716027c355948aa92b0eac1f25493839207340828220a91f0bb415b548b8e2e0eac857838d05f21c22a42c32907721b54974836aa1f304e487c8206a89b1c5c1d5870aa7db1adc9f64ba78b2a2e9c27e93d3035e160426c93bd0ec3148c2968143213e2d643578760a77b10b4971c3f7092d427e35b832f0be61aca5d3d3bd213e2ddc2168ba696ef4b8c332866716ed4b8e5d5866d19dd427e84f859525c610b4214944d13b633b2a26c5950d6e1af4a4286650cce2dac2ce92c316ae1b8c426905d2a864ebc5b8944d169d521635e8595258651a43718857104e51bc2ce85c90b960804a42866d09ce2d92a42c54b14d944b6032912ca5c74ef4971859513b62e9c676cced0cca199c5ba4ced975219b467652e3a13e4ef4971547584320f9a971c595174e51d4332866725c62daaa3ad2e328df2e343368cd8a8d32d743368c60a5c7167435e86e3109e21343d9880f20ba1bf41c992e30ad6067ca8d838aa5c713cc34d92e2974f165425e860f0c2a1ab43578ba721215036a0686faa8ab165435685f30be25364291545384920cd2a22c60f2a3e185284fd3bd213e51145b6c6670cca2db2a26c5ef205d51164ee8b9713c251143368cdea88b10b4a8d85950d6e10b425e80b70c1e185435686a7212206ac13153bd814208dc26c8e2d0b864e6607281f9215d4bf635b9064a5c752e429150d1848a43422b7c19f0add4aae19483b9071140a6124950c989717bc309490b87ee126a2c9c7112a2112d635e86c1189508de05186b90b1a12d411b80a31216164c2a48605a5c634e22c9c90b205212d424c8593046e4bf4a3482372052181492dd2ab1a31181611b860519de19a469d4605a052126426d849b07ee08dc23f8f51004200d43028c610cd2320a302c59d1ea209849cc860524b54e662ce86e11eb621441cb9253065230f43348c20a5fb42dc694490ba05212d448552eda8da1b922c9c4b5046e40a424d94fd16e512d605185930d724fb425a4fbf872620da25ac4b50176028c81494d31732164ca3a86b909f64ed41fb94d5093a0cbc15980e901ce0b4c1c4907d0db60f0a25ac4b5046e028c814881525da4ef45cc847f1f7e1af492d866b16ba2e342ce86e3109a214482e9253275e0ca45aa525b8d7a3464641925b0b3a0ca43718c3d28a6213292dc6bd24b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2e8a5e0cb9b17462ece23981af0a064b342c5838b16b216042de85b9076a007c0138035092e52649884b9b97361bd45a38ba38cd6552a5a3c1af168e4b325cdc263105e1ae45cd8fe327fa20525cdd3d3035e16ec5a3c5bd254d090659e8240905f091c13188148b37547413195452a9d0ea619286c5105d09060d7838f21222d6478d81af071e090401a838b0752162c96685030b7216045e090a5092d0fc60d7838f1e362d64848858b167a0fc45d9821503964a048ea43f1835e0e3c120838b0752162c8528bc1091e16043518332872b162c0d782470d620ca419892cb0b024d142dc85bd2a02038406a90c32982125c0109347017a06340e542479746098ca9695511746098c123948b075606bc1ca859b07e243845ce8b8916a62d1c5cd89f189ea1794962459baa7e091a1f8d48b034e02741d58717219e199c9fe89f10d3e1c2433f9530872b098c5d19552848f55445d182632aa6091c5ce8b4726c204d45178c47171213d41ca9057258a213c2f2865d101e2e6ca448568872b53a45a94247aaa2098c5d195532aaa311c3338bfb13de27cc68c9361026a2a2412394e91879091e27a9361026604dc3609057064a4b144278859219e1ecc401880f0fa6165ca8682710586091c1f883cf07925414395820303fe0e540cf87df0b364d3aaaac66719052dce3898b72aaa72df43338d02aaa32e8ca8e82632a9f2e7c3338d38aa9b0c1c5945549a2c213aa5d1cc472a6a5514335954d2a924d8409a954b09ea198c8708a33174653a42ee92c516a955361dc95492a9613d433185fd96aa0c9496286010bfa51f2aa5c663171955263318b48aa8f04042765545aa3a2ea63358663175154de38995368fab1f543a255418e261c22a9fc6d3289a16fc1d587170e12522c0d3809d244654c2a9dc71327812b163278ac4aa7319043278b1ea58b1b0496255378cf21a22a9ac66b0cc62e02a98c681215651d4075552d9726199c69453158cc64c52a55c7191e594ba619492e923d911ce01894aa816f02dc23954c18b1606bc24894c1294d430e11090c2a9230c94a4848158cc62052553c24f154d227e126889e96e741945b9552b833e0722954d2a90df92a9e5538b4caa3f1774422551d84c6435c867551b86e21baaa49d32d269d4b2696485caa1834304a8650af8392524c07281eb215d4cbe9978b58a98304fc05b81cc942f092c50b52e7a1924b9c19b543d84de18928ffc07123fd50c61248b26a42f06bca5d50cfaa0e2dca5d9c01f00622eca861c1c9039642c602a8144a15b04d4a18502585fa4efa251c325242d098e251858b13b6098a59fc6e320be1bea58bc50529951d8626c849889471d8425149118a0a1aca3b0d0d7167e1d8413190250e3a4bf448881af0b164b348568b59162e530400f80310ac20512856c58b035e1ac435583310b024e1c26c8373092e00845d9c145268d244613190250e3a1adc856891096ef10242738b6da18609c2488c9110ec2098c8128b6d2162154c38e92fd16ee067c5d94b7796d23f8c3368b7716ca32942048811100a09c2858c66512231d8413190250e3a2db435b8911215b1b24a4583ab289a16642df898b013a42b437949118e3a4bf478c90b11766067c48850b18e3a4bf45d9819f219e3c645bb8fe316d250f43338ca509ea1b1419290b116e124466778cd919a2308465284f5064a1b14408882f100a176c48855198d36514aa8ac56106e94d7e02c81cca42f04d49af935aa04b409413186b7242e4264a42c55706e94096131902528d3162c4ed52d1a72a183a812c2630ec2276c2cb9025219f1b2c9cd94130aa6017c94f909f04b5409613189db0b2e40945b68761219e2ddc7f18b69287a1994333859d09ea0c943628b5716e24b449d750e380be438c21b502596da40941315445869a0e22812c76113b6165ca2283290d9e40948678b3d03564f8ca8a8d0aa88b2ddc7f18b6928d250f427a859d064a1b149d788650f662114a8e950ca19f276c2cb87612a16154c4e386cf06524a7c86785f1214e4f341c49049069e150a953c38f254e0e2a90bc71106520ee4a4292ab29ca42ec853853929952ece5d994450c22017c90b502586524092a7ec66f2a152db6a7e8b6caa2b17bc9cd8611253e4e5422a82310c7553f686b826384c61d84a7e84a2a9170eaca455501878642baa7ec1af0b1654049668b170d621604a7e951189b2125a58bcb17071d5416371936f10b204c43e99513039154065d9860f204a10ac20d86b1065e0cc483f84970b0153fe2cc92cca9b317bca6c54fb826a4d6aa78c67f0d1153ae17e8282a9d30574a4254e78466523aa6cc45510e552e62cc870aa95f08041e744a384c6128c59f54818b3251be369944c8947128c131946ea15b069c0db90ac8fe71fcc403546fa90233b47f1943d0d8251ba39bc6c10e6d52262cc93a8a9031d845b4543da87a19b43328b54a8df13d419286e3109e1ecc4018845066a09c42ed9480a87b30843338b4e8e6f1cdc13853f383421dec397509da13a1b8a5b4cb690cda19945c04b6999a2199c5b44b3f967e52e45a444a384c6128c676534f89ea15aa58bcb59003e00d415a8437162d4d1e0e481cd020a02f288ec15d22394a5e00f8035086d128e35b84a3290a4aac36a83b906521c4ca7293c1214e14e435944a384c6128c1949297204b) (ReplayFast.packedGroup 6 0x170a9bbc32b26ed0d2e1a586b2a85714d429486b2a843152c1bf53f38226459a829c0d501ae1a12741d0531d054dde1968036a03b1a143464e079d2e40547fd9021203e3f74703846705260e4c57890e915e5404e11788b69e8f0bf41424e079d2e406c7fa8ffb200e3f7403180f90132133416c81e51c0d3a567ed9013203a408474a8f47052e4dda59fc6bd167d4f4e27091d701ca1a12274c6bd09d14e7e0339420a73317cc308537184024dc29bbc61d007a4c229b8c4e70b994d3e324896ea1b310dc82cc5f10c21414e14c828d1ccd3f362a589909c0f0a4c8794d439d2e347e7fd82931fb931fe36d8507065a1aca564cac70b3a2b22631cc6318fd324e55c8c6f8c8e2ab23ddc7bb166e33243258d428f772ee43dd82711636192468f47bb901620243dd885720a62f4482c8abe98cb1b8c7e68bb898ab3154632840918dd2e3636d90d895471b945518e071719323605d937898ef4b742b14c6398ee318a63ccc93191a31546378c791c0e4352741cfcb27d63a0a9a3c05d02894cbe0b192da98ef31dc2ce8c7e985730cc6118c2b18362ddc61d50b38d8a527c1cb90b2a62b1f0443352a182460494359526faa2a1baa926c0d701ce088291cc199039d084e045821301190836109820c97672ecc7e582971d0548ae0e5818d0399430e2c5857aa183405474b901f1e16119c42048bf917e19244ec50af92b242a645a8649129d3f8e860949e9267278c45f8933271a2762636c26f212d1a4e349856898c7318c63b8c6d16ee314a69cc0af039530e6285857c97670a5414f8e668c3f187c3984701871e0e240d38700971b51f45f34aa3a8fa2fba40ac1a7037a03ac17982d08bc70e9c91c448da0ea41b4246907a8b6f1b5c31b45af835e160210bc2170b371ae4123447381aa034c1e143f186fe0d9a10bc21707e20ca423943f1842e16dc1f8866304821c8c2f18591187248ac2cc8d41096a166c27a90c310290fc612087230b2216bc1f845b784821c8c2c885b70b5f1a94379447388e609042418723043a164497283a507ce0f9418b831f06da0adc00f8027028a073c2d780bc8b6f09042418723043a0e541d5838907ce0c5c15b922b004e16da10bc2170d4a091ea0c8240842f091c2f186632a6a2a8c120871f102a1af43358b49171a52f427a86e31466424410b8599273d17f617883c2848f178c1238bb32a6a198c2cd84f50cd617f45a4459b8b362fb261ccbe51702545c6144bb3972e09025d5c3b921c12e6e3698262972f0ee49264b7d872e0f225b9c5b527512cf61ba86ea91d3219ca4f482f875649322d6c5ad2599178e5d485e18a9e09022d7c2410e46164410e944f082202c483c4411834e4e621ddcb3d048206bc5ac90a9004e03ac24785af24dd0e561de81a707150cbe1dd86810e11098e38a8591255e1c1a123c2410e2a16442d892b284830e54131952d04c60e541978247048234642ca86b92a3a34e42a58a89082234ec35e859d0dc64b0c42b942b190510461978263048e1ae45b9424184c654741ca832f1a722fec20882411735091e131951d072a0cbc69c82471a0634ec35e85e1187a0ca42f18d1909ea20ba2f1c32917651786131951d072a0cbc69c8b9d17f650c48b1432f84c60cbc2f086a50bc51e9639083e68bc30cbc5e08247065e17841ca826304821e941d295030db64ba40cf836d11d21af4371884f0f66203ca56859d194a15ac5be8be32a322c22474cbff1a0e54f454647a5865e090412385e1072a098c47445e38666541a197c5e1072a098c2f187a506520cbc474854b172d23a6333952116fa2d4c5d08b8909ea521c32e92c48f4b178c2f0839504c623a45cd854b0f4a199c5d08b8926ee28ba5cbc7a50cce2d4c5d094d3145d23a62f185e1072a098c551866716fa2e845c484f50d7a20be2ce90c28bc7098c12386b927fa541a2f0c263072a5474a994395aa3a20bc19483950cc62fd46988b972a2e30e22cdcc312a2e2e321cac82f0cc60e547f195450822165419486a504c6166c96184b50dc62054335884d171a2d745aa905d1789166e41786630d4a098c5b944118b2a0ca419186b1035e4b2c2c084d9254204c49b78c4709690e5641783290b36198c12384b51fc60e543358b8d175623ac4748b8116aa13d42ce92c50dc617842f1884f109a200c407905d04e2144c65290d3082204cc8574395905e0e543528ba38b164b0a1cacfe3105e0ca42cd8663048e12d419183950dc6213c3d988032a6a0cd45d1860904e142be0ee93f297e716745f944918e4242ac1f4432f872a152ca58859506520cc419786b127a606bc2c08c470b7a42bca80814301c2035401b8221092202f40e552a18b2a148c0e684b326e1475636b86b31f4317d47d04b9ba7a616ec5cd482f905e4c525cdc6b909fa06bc99786db168d2a8e5d98b46905f3f8c5cd954504c6198c41786bd0b3a47543358aa3146652f48678b992a692a8e35e854b170213d484892a1154547562ce86bd0cd62d7437188572122209c27a85cb2a6a08042a58a32905f198c131882f0d7219ac5b98baaa2831ffc3c350c3a1221b8a852c4f52123213c426880f20ba45042b54bf38e42213442b905d104e434c2e5839303fa2fca7f1c6630cd62d22430c6bd10c12f0635c859525852e6e5cd824117452e6e5cd86db17821ae427d932f035e)) (q (ReplayFast.packedGroup 6 0x48ac265809901e60e141c3900724c214d42968f6b2042078c19f924126413a2e122816705720c0483593352182552c5dc87bb104a4b1c632884f109a2164098880320ba1f4c0e7827103fa3a2a82cd4bb04ae096435b95170e020ddc19486db24c2062c0d78f0105a24cf478bc38522393c06a9f86b728323ffc30781ab0be2508262ac3450d6e52eca0c81670572545c38082d305aa4cf418086110c2a1abc2f88405086e04fc02981cd039e06bc1c281fd223a0ddc412955117721b8c427884d10b2200c82e87d304e23a2c1e78c549d170ddc1e78ad8961732248034345a9760d14585825904ae183c2c8858b0d5e17c4579953f284130e6117951d29aa5312616d4a7006e06ac7ff4be7806e06aca5a4b0b868a1852579c6af0d5a06ac09d8aa382ae04ba1a2c34507ea1014a5d94992a2e16442c586ef02ce0ae43808af3048a1a4483593352a962094371884f10062c2c5f38c2d0f760c945514b0b904a1b8c426905d109e200c5858e8b21812c2e8608bb904e22b62579d059068b1014a4c95170b16059ca5d82b90e0210dc12c813f00a60b4c16a933d06023c0462a954b104a2c2c37187cf109e21343d988030f7a30b45f38325079e0cd40fe819d028e0d145799551052230e2780d4bb0e0210dc12c82d3267a014c2c584052932545c2c886ef02ce0ae4963884f109a200c82e954b2aa22ee41388ad91d1753cc5634c899e023f4474582971e2d2b666448c7315b2550aaa8cfdd1f763a5c785828f1e2d552e1948b8ca933545c1bb83290d6e552ca4c86152976095c12c951706ee0ca4a9f86b7253e057436d83290b22162c3599421032606ac097554b8be2244636d89108eab04ec3aa5499aa2e0ddca5d87010d6e552c1bb83292931552e21b8259027e0b4c99e9091865244740cc8385038d38962ce90909c37386c7228e251c25322e6298c8b0c962b82aa2c42109fe148aa32c6d728c954fe04e809f071d330e0508cc2aa6b170c716953383f20e2a0c5c1cb03160732a96c0cf01b60c82a8cc363223a0dfa61cc647166106b60d68c38a747140c9d1457fa3ae15fa871c0e92a31304e9cd90e32825084e0298212958f4b1c5dc884f109a200c82e8271293e304c3298ac6aa3b53244a194c7045e43a41cb8928a20b0394882523fa0a648fa56ccc4d0ca62b62a8cc0d70641545e35b941929d1489e0239226aa2b540c1bd550583de049c0b25501a53e1a24342939b0dae017c21b83f50a854a260189288a9d3090470cc31b1c31537e02f860e99870fdc01b4c79960e09bc67c4c35a2762cce00587e895e7330c1378af28e031c0435b92c303862ccc99f94ba985b30d41388c2c96671c0435b92c3037a0ccc0e18b3318f2424e1e88e198e421a42688cd450cca33c263cc72107160f9c357831b020e4ccc3094b338e021adc96181bd0e42015c8498c7895ab2b545994c7984b6318e18d86909877100424a47018e02185461d82cd04ae015c68885950e024e6c04d860f0d5a17c4291813d203930ee02b8c789857318c70c83971876167461554d58ce225baa5dc6b7048d518e1b1818706d54f4e17d8284a33b0bfc34250b389ba116a0d2c1a5039207a40974d11a33a015c6888c798e02096c2f9860e86871b141a14c5598aa31e2688c6b7283242cc2f98d11016a02ec04d93d31d2a00dca62822f0cca257a80ed07f006e038480e53d3817642cc68885f3016a1c049cd809b233a0b3434886ef27d6126c35386ad2842518c9e9868ca84341fca6a8036a7d74f34346519d8e02185274ac58b1d2942ce380860e9d2b142c0d68e952a22160274ac58b218615f424b81ad20fd344638085f10c1d06a60d4857c95ab1994580470181361adc02c941915aa165421086f31a22381c1209413015e0b2c166868d0cfa19ec1c783890e02069c98886d927c5381e35593e3294d344635b941904821adc56a85950de6108402c809b1a22095c16582cd0d1a381c1c783890e0206ac1da907f0d09381e19893eb294d344605786b715aa1084a0c80590136184435686af0d4e17cc6478d11059e0e3c1c48315034e493c1e1828528420d9a688c2c905624072647c59520fe060609e81ab025e07240c094ba963708bc74188b695ab1adca0c8ad528262c6c1658240963717bca0986b72832016412080bb04ae0b3421b929f0d1a1a441fa94e30cfa1c041418c8e9617214440286e329be09c46884ad58d6e50641208059017610dc35b94190be2184416686910dde0b2ca6e8245006a0ae4346866f1e8e2b541fd86db0e012b5602c843707f226442d783230d560ca402c843707f20fd44c88405009a158c56a87bb176653a458581b9033a051c2978e95159242cc56c4ad59d2e407c7ee90151ff6381c14984670b322c6c578919d15a953761bb832907f60d441c4519d9eb63dd41cb8acd0ce22b3a585c40529d20724098919d0a861664a6e92c709d2213c4018517161619c458654e98ac607f40c085430b322cd4a6ecaf1161e2c8c58c8b7716012cd696384e910ae209c2e58b1f0ce22c8256ccad90b3a2b5a58dcb3716622c4458d94dd16692e565ca86faa9a71b64a56d3770d654fae83f80e10d092fbe01e807c97cf2f9c1388bee9d073a0c72b93eb1f55526636d83faa91711942388e8ea9131494296907ca90f1b6ca3253d3a7a613840f99431835a) (q (ReplayFast.packedGroup 6 0x531c2aa88a7028a187c96689cc8c3f04d42ce94fb09ea3d047a9861f100125fe29686d30d761aac44b897f1206248c37192cd120a1674852497f8db608bc4bf8929125e1554a9e888092ff1aec44b86e3109e08bc36686d30dae1b6c1928985134a25fc4d5855512c2028c27a951f12d526ae427880317e626e4a7d88aa92ff1aec371884f100608bc353869f134225942aa8893026a145c202860f06662704207897e934b1a7c5d149858dc6213c3d9822f135625bc2aa9491113925a6369807100da140c2dd85429293527c98a9096926705ac0b48e4c921301bc03688df8d5e1a9c1b34897912e278c117855312d122fe036806b1e460a5c7054897912e1c4c4848c63112e1c4c1178969219622fc071807100de01ac01488df0cd6275435b9441130a488c79886f30b1626f424a8feb090a2772484d0cb117e276435f86df10aa20c444b89090cde27742f2862524463cc2484d0cb117e276435f86dd0dbe21643e989490e2601bc345830112120ddc4994909a9da4f0244bd0cb13b21afc45f806f00da27a436f884d20ba43644ea866b11be225c2cc8f751eb619bc1c98f5112924ebc9f74897a19627642ee88bf0d7e1b7c42a8831045e25a436e806f0aaa225c798893306fa1894390831b229d225e11789690a8e269403680710aaa225c96d8503137a52f448450d9845e25a4038806b2882261433289dca197277436b93e30cc62752819d0330c25431e34382d4a1874b0c8fc50c18c623d1a3cac2250f2a3f02848c4c52795416616f9414a03b0774a084f5582d23d527fcc71729290cbe389832e8e4b02ec39245af8b1616ba7f4c1f91fd13c7e0798f1e835b162c0d64f7180ce3dc2240c09909013e7e38992ae90bb0bac42e4f9980ce460a78bc06522493c060e990c69dd70194a0d4e8b88da010403e414f82da4f2c2339081029e004c00292729c5b02548814e0780a243322d8c7150b0a16c2688c04f0111323e33f92ac99170bcc98d43b187660ec407545b18b621762644d1810d1131962ce90ca98ab02bca254c4580a6023261cc05900ba071a616c16106cd30ae9bb948698071ac496b4ba788b22e1633d8872966b19f43464b0b813a027c06c80db24865152551d4a7006e04ec0d5850715452b662f884210c1d10b62c5842c958f436430a49718d5e1a9c1b248158eee1cea380c58b15b1124e31786b2885b430c2c0927103e603aa0c0c6d90c750506a53818081471c0405181410b2a10b425f418b8db24154a564141a976062ca09825701464e6c21984210bde545c35b94190282381c7f0818082831654a5181412961062ea8b86b72832028c2ca94bb03160ca4a9f87bb09261854307824504b21ab42f881810a465324a1c94c702624ad2249d4bb0f76062c194953f0d6e50640519517084210cc2498181004a40720c0c59520aa060401b4493814610cc21094bb0f76062c35b94192a2e1c0418e83150926152c06f80e3045e500c1bf8221277a257c7cb8eeb094a3e623ddc5f304ae1842249c3292a7e2f9c82a83b7191e4c420c5d4bb01461654a8b87010316124c30a8ac70c1e096412b82d10be22e9c5f382b112e1124ea8b94bb03161adca0c80a30b2a1c0421084330a9652c43dd82d10562124a3ddc31509260b4c12b8c2c89270acc4b88be683175324a63822f20264d3c61c40a3a976124c35b818b01464e6a249c18b29761c04249939b2826096421b83f50bde4a7c12b86b70de6538c3dd86872a11124e0c585ef273652eca098259086e0fd494f82570e021adc014802f29c6124c3ddc2d105620a0c7cf4493863a0b1c876863b0c721aac33d88151ffd0d1606a94488317062c35b94190ac5084e0e781cb02424c0a0c5c34529761c043dd82d105621adca0c8b0b05aa0964119933d013e084ca6395170316552c4b88be70a0a2cd40d785af092608340e54b359a2230ac56a8ff91fa20a548034b0b8f762bce377869095b34d1474a8036958f095c12c8ad88f7752ec563825704b21eec10994c715b3183c35785f12a7e30b2563c6150f77084ca6394bb2a2e1c0435b90950f76091412c8257058e41ac99a843719864a7ca0c8ac707ea0c040b382b929ba16bc8608d111806552c6458c2b1ece311460d864b15a12b1e10994bb0d6e1eec99a906b04b25064a8b8437058e0c5415c87010dde162c35b94dd1a22059caa58c2b16160f0c43680e703f254023ddd4bb04260ae4a8b87010d6e0b4c99e87bb2832184435786a724c204fc02981cd035e0e146888167031644746158b0a8f77545ca5d870105a60c5410982b90d6e344430886af0d4e498409f80530b22162c99e8167158e5544aa58c2b0f763222563d33d21220dda3ddc385078607ac0e3421384260d163808597097e52ec35b80a3883e028a0c5c37703160ca478b40a3a832165c64680a320f638b45c24213868a1c0410981af2455084ea5d87012a2e0d1435b8c5504b2095c82c82130f760b4404f94190c1e17c4579942092e30e141e181eb03951eee99a860f2a961abc5a38f0084270d1462a90592976096412286b728320ae4a8b8701080a183421b929f12e20fd42d78e8b05a24cf4aa58825080a059c371884f109a200c82e9241177231941388131039a073c1c281fd042632245d987bb15b22b1c37b8b34a48310dc1fa8167202a406c7ee8f0b1ff6) (ReplayFast.packedGroup 6 0x16742a889e69c5f02841a78e90972352cc4db8b911c3f0364050802b013e027470f838f02ca155c358858313a1387e050809d0db20d3c1ae81810d5a160c4d689d097230fcc265861701b6027c016809d0dae11343f190f71c3e0e3c3578b909c3f0cf41ae90451c66159c738448b936e122c717455b8a4210ea245c0a11c560fcc04e8e1f09a2159c04d8df90c2e3a142458487093e12a42ad8e391c4d3a1626894170fd9156e0508e2b013637e4017801b093e12a471384390ab610f273ed133088d39de06e80d90a9e170a735c6cb1359396604e809f175938168708e052132282c050809f1cf23a4433c865f1d31394e8df93ba9c0b19e406d802d223218e26ffcdff1ca60b0473b49b7a89638144db86791cb126de4db8a0a9cb3027c73e80a11d5e3adc32f8a0a936f028475789f9136e4df42ac899d1c7225e42058ea29c0b026c00d809f005a39ac78c82611cb20b4c04d8e05013e39f415f952d115a0a6c7424e6b8c2e036c01682831cd6006ca24809f1cfa0a4492c91350f19496604f8e7d01364964702544ba8aa521ca2586450c86154c45c544b81b6006c016944b118d521e4fc8eb38c8a234a71cc02f0036267421e84851e5227422acc02f00364df42ac847c936f27e406e80d9014200bc00d809d1c72475c2e185891e52267421e89b7081e3a8a71cc09d1c720284759938113a151b675b861b1cd5515646580db003600b4a25c2851cd60a44a24c2611cb15106327824d28da1b82a1ec2c905e20e3c0f880eaa877478438a94969d131adca1d4b459ac62d146f94b938de2475c04e80ea968b119c6f84ab590563a2434c860a845b089411683348f531b043d4950c953f2ad45f8824b16892a6654f8a99172550ee166825ca843182c34c8334a83712cc21e4f3b81ea26142528f3aa82b0784714541181f63a2aa05c23317e54fbe35b86b923e14f2e07386ed20f14ef6352953ea7271bc410680eb020e073a9bfc67d0d154dbe36c836aa69f1b1ca1e531596ea477434553119fba3dac19f9006a17f1ae485f4577880215dc24e52b5a6620ada90ec01f24394ac61ab82828da319e436884550c6930ae6158036991713846454fcf8da617043854fb783e654ca61dc50318753ec62c4857a9cbf3ec4a058e5e9f633ec4149828f1f6d3ec67d882991f9d156621e85590871498e931837e87ab1ba41ea4e7385360a347394fad81f20a7c7d642098b8e0822957c529277d0c268a2829906114ab62ce9400a1f3044c0ea90f8824b0484092857ca4ef1bc40e45003a00618747e8527385ce09ea826c61d1e81410e26992769f2301041f784a91f2241025b0c2bf09522d82820c0ef00fd3fb60eb80ff0eb13fae7da8fbb1ff60a347ee4fb59f6a0a6c1488fca9f6b3ed414a8faa90d721ac9c94fe59fca3fac820862120993f968218fe50c323fb2821c61d0c36410a552cb29157a093c5524bfd8492092c5fe4b3996722ed41248b52967309341258b38a48327e4478824f124148ae9bf80eaa28b00fc8a25217853e020a8d6c03f00f94686144828506aa437a8c8c1170345460e26c857927893ace75985671d5d46062b284d927890c268c88308a28b0a6403d512587e6132c2235103807601f286cc01d006610e2865c1691da93eb616c830e9f37014430782609ebb08e417a82829ea7013c0a24f41a51a111c798c00f002a0992797c6670ce939161fb95108233186422681190ce9304e26a84c90b912dd617e828896c32d8454d4b71898613b25b0cc1316ea1924327865316e22dbc5b084550dae17bc9cd8e452825304e54d94ab0aa6304a722c42b228a18ea609cb610c9619445b88c1316dd382e8d6950c9a3f17d422b863a88071ab42be858108065442670c4d90929318e18d87a497e7017c6614ba380e62ecc68f4b7f80da52d409380369403188430d90148c0b53dc30249e9856209024f1c3ef00961cba4eec0632341205601e811501ee068c40a807c93b3128478749c183c638a24d5c09f05ea03aa4c2c4cb07e6111246cc3d90de522c60f1815291370db49ef45878b0e3eb235dc3932971187e07c807e8c27184c44d437986f21aec4c5852d0c3d1aee1bc85990d9a187e35d86db0dae1b4ca638a010a8e187a441c6cd12b10de646c802500321b7445889851106250c36d854706f20514706498591b22764458c985112e08bc4ee88b113c627042aa89aa93c7224c2ce8f2e91631b6c35d88970dc621643e986dd11b2037c068806f00da01ac0b38201219208841e783791c8a3e3c7ae8293116127764ee898493831b4c4e049dd8d524ac24eac49f092d26164c288d913aa27662aa894293ab1b6c4c286d30d761b8c426905d045e27542aa892893ab4ebc4e0c55512f5261636d88d9130a08bc06880df04421b74012801906f23a7c0a289c10a8e500a4e0c52d1f3526164c288d9110621841cb86db1101261636986bb112e23644c249bd8b16485a4d2c1af071526164ae8ce1115525fe037806d2875046e08d81130a2523664bf88d90d9a151ca6348d98db625fc4c2822f0d76151c4948325134a236470b813126dd23664bf822f0a8e257c3368e1911b126ae2ce8964934b1b4c2a386cd0d3e2dfc0148019014610e24c2c547287125fe36986d70db61b3435d852d12fe280430fc91d12760c9444b8a0f136601c403780250032)))) (q (q (ReplayFast.packedGroup 6 0x22c047804f009a1bc40cb81ce8ba311742e8846b08da358c2c28de28ba311742e8804d13f227fc6f684711ab527fe02c93ee93f32d1423284711ab91746376868908ba1bc435b86a50d720c744ff843513f212ec16985d109b628148dd4aab8d4a01c426f80eb140b3edc11b49ff88ba37b42388d5b0b0a37624fcc6f10d6e1ae421a805f097627d61fb843a93db440477589b7802611124c9c9831f763f741478e969307260c14b82911cad260e7d5829d1ccd25ce1c781f10711254e5d98d4291c323847218e4c926f0a4414b8e609227232c478cf87052e38fa465c29d052239022bfc5c30afe03aa0bcce5f119623c40bc48cd95560e6456d48cb9cbe0a6c14e82911cc9231e367951a917308047f385ca915b119c22f8eaa8b0b042c0cd808e8ab3042c016c0530115008e016801b019e036c01186dd1172161445682b90642156446582850916096c1bb8fb48ab322b42ac82b9003600b44db48ad9172161445688c7005e006c4a995371615231e04d809f29ea036c06c848b29664dac1c983c3060254dc4898f67126d22b600d802d04b622b245dc9730232264a2c2d1710b0a156245cc0230c92156446686471172046433288ba8ab315649b686630cd623b22acc559118e45c44c148c78916008c463801b005a098436e80db019e0a0c1bb8feb26ae0c824c1d341048125b6334866513e9238e4c18665139515662ac925c91b716448f0455981b2033c2ac88db044122b601188ad0c9e1924471941311cd15665c580230ab225b4329864d118d25b6011896d0c9e22e22accb8b003627b4067911108aa15624f6d369004526de12d941290d721ac9d741198142026c21284b88047008c08c457f81ba0364050809d0afd046650581190cca267208cc59726cd008e08c802f0056006c01680230aa64f3a011c9b7019e006c06c80230aae088404d809d038e00ac2a4814493cf0b8c78b4023805e008c00d809d0aae4e244f694b4936f26dc2418b73005e006c58549b7823200bc00d802d005615349e7495b8076196482088350e8524862348f6c82330464245916f1242026c04e895a9243027c04e94b3071e1aac4fc48f1852e0a7c14e8fa88233046424188dba2e2090208cc11911b623c401180d901ba033c06d922b013e02741c78979124123c601180d901ba033c06d922b11a60c841bb8ba291b7027c04e8bad01b6036404f809d0fde490a243c7492266261208cc48b11b604640169157136d046608c84870b0b006c04f802d013a0e3c12d86af0c21121e46d88f1013e02742c294b307560e3c1e884870d564e1c502458592421c642c2809b013a1bac4adc375032606640e348f191e2033c00d808b22221584490c09b013e24fc50288d312421b1c137832529660e4c1698341048a382a478c0db019e006c0459111064223c4a5948dba966279c46d936b01b600b414580cf0036022c888825b11e2158446983771fd523c6016801b04b6036c14580dd075615848ce893f141624844788a13140a234c12486712a5d236ea5989e726d627fc1d5801b005a096c4ad88f111ce22b438886c924de192c46d49ff93ce52cc06d80d9013e02741e1838f090e1aac50289f9a70e0dcc4f6c3d324b926de04f809d136d256e04d809f1bfe256c6fd82bb1c01256e15e82bf1ca923ee3bd81a2890f036c06e8685005a0a2ca36861d090d046608c88fb12b627e47598a0513cf037406d80d90046033c04f809d245626de1c789798d56439a4b1cecd0c0e3b6247dc11911f6256e067801b0116158488848fb823223ec04e8e5912c6540c4ad496381b6036404f809d078a490a47dc8fb290e54dc502492b8e261a2247dc0cf00364264444c19b22211fbe04f809d07722eb208cc1190917027c04e923a82f34fdc7284119891626dc0bc84870c3a281408c857181b60374342448781b6037434280db005a0a2c0508e6d013e15c20bcc0db005a0a2c050809f02f2121c73685718ae239d430c89fe890f187450281198c3a0284017801b013e154c2a489730876118473d8ea51d5a0b8426583f30cbe04620bcc1790c3a27b450285530fdd05e606d802d051605e42438a048fdf25cc32888ca890f00bc00d85530a9225cc21d84611cd105e606d802d0516027471980d900561fbc7108165090e045470881791ccd121e06d802d0516027471980a11cda52cc3828e710ace077c24347ef81b600b4145809d1c66076c08b80a11cda121c3f7845d130a4bd43ee47ef805e006c3f7864308c227e4734854908751fbe4bc892b0aae152444488fb0946258a243c0a11cda0fcc265809d1c6600bc00d81a30ef21df489987ef088a121c22e8461093e10e473445858d5654fa2b8ce630cbe39d2245c09f013a122c355838e891715c44f3848b028e5174a5980db005a18ec958953e8ae3028404e93811c0a52cc2c280dd01b6036401180cf014202748eb8b930ae21b5c04f809d17221abc1c74b9181b600b431d92b10d651616050809d0b0a1604358953e8917185c4db848b0a5e279c7948565014238ac1f984cb013637e4017801b013a140c22692870fba10f43f58e4b1c4d279e70289b701ba0364017801b0b8639dc2a2854d08763dfc4bc448ba966028404f809d091638d473f8e231d02159c70f448b89163814a598e1f01b202840158b911d7638bc0b285571426) (q (ReplayFast.packedGroup 6 0xae42c08841032635ca2c0c9f90de20ae491c88411ae5098e4fc8d5b01f623ec2c082c7140a1adc9a58263062a0c6c64e8d9f02ce35e46b48d771d161d0c3ff84ed0982131c2628d7f1e9e4c6a6b4cc9d0dda1a2447d85810d6e017c13082311ae2356c37886b9058e281421e84bb004e0c6c6cf816701f64d2c131831d062a136c6c091cb02ae4c7c14b8d6903a24e146ba4d798d6e1ae424f8d791b07017c21e4d79893e059c07d8d7709423a2c6bd87391af235f626d84969af3443c6c194e1099248d46bc4c9d9ab623ec2c082c7140a1adc9a5826302aa0c7418a831b057236cc6be84ad193a35be35a8d6e9afb03ec35a86b9268620ec0b3874d06fe4c0c6be4db381f61adc35a86b900be10f424f93431076059c3a6837f268e35f66a187ff02d613b46cc84c12395356e4fc88fb1ab635f26cfc6b506fe35ca6adc31b0572356a6b7c37f1bb135b635a837f1bb9356e35a884102ce0dfc6ef458191f60c6c15c8d6f13f2160264ec1671081278e35a94a491f7098c40ac2c90d4a06d41c7477d8dda1a222afc0590d6e1ae42af45d3846e138a131c3150636098c07b80ef1b52457c6b6426393f220540aa86b70d720c5418d82b904c6371c6f58db522be0b1c02f8c9d1afa281485e934284c720540aa831b0572098c2e9877d1b66356c6bb477d858e281435b86b50d720c6c15c805f087a127c3be8d6d11f64d0a3bec6b700be09841188027058e055418d8c9d0d6e1ae4502843d093e1bc415c81cb108235c43be87f9227a020c14b8d808efb212c2768d7f098207cc0ab45d39ade16066fc884084c7205435b86b9059a370402c82630abf0fdca0d4263902a0b346e08059059236ec04b831b1b5237e403181550de21adc35c86a3062a371426189e300fa001401e8d87268e06e405d8d9f0b02442421a8263087a074c6df855f07ea174c3be875903460b942b38dcd209237222e9cdc30fca1ffc8d4884b0c2e372414290490ba5278e26187390e86443c3ff884b09da372424f852b04c6370c8d48dcb0c2e18741428db8902b0c5418d82b9080a01044f18dff059a371c2368df900fa44f43a187f9102a2dc46e2481586360b346fc8dc702aa1ffc4258dc909b220549da8498902b15942bc88151b3d37e635a8df8902b074c35c807d102a1ce46c3877500aa05140d1811702f6364a6ffc2b906360c544f18041080a055437884bf1bfe35f46b7846d058e3274502807d0e861ffc4258d7f1c0213845b88d7b092a15e40e54b7189422dc2700cd830992544427684a11af537fe0aa831b057227e402086b51ab6371c9358749227a01f46fcc1672949356e4208c9d8d72059c0b793031a85278e02086b51b5236d48af846d1ada49ac3a4913d00fa23ee0b3837f1b5d1da637b8c9c8ba7372c6e68dc31b720ba414b904284c71adc35c801f2391069617482972371055e35b831d236e46ec04d934c82ab1ad418d815702aa04ec1bf415582ae05540d280f701de36bc0df8d72834b009401581a5236e055c09081550d6e46c46de803f0de21a9418e831b0572098c0e582c9071d098e019801d0276130435b86b9037e08846b985c5014a377c3a687ff09e21174236843b1bb106960aa86b7236236f401f8157023e3664012802b00621a7c35283150572039c0d2816d1b5e4c7c0df83651bae35cc14180ef014a373c3a4828f067e1e447e041a581ce055c08f8d99024236940ed86b7236236f40aa8063022200cc00e8025005600c437886a3062a06940fc931f1bc215f46d280950de21adc35c81cb059202ec6e9843d092a089c6ec8ddd13c6159c47d41a59b321a7c35283651bae0a0c6e7828f044a1da20abc02500561bc435286a3063a0c540ab81a501d5055e131815506361ad40ab837f0d6e46c46de8ddf01f600cc00e86b91ab610ec6ec933b1bc5098e0aa831b0d6a055c1bf8d431bbe03ec0318111004a00ac378869f063a0c540b5816f1b3236bc09391cb03d23694260924d0ba6098c0e682c91ba6490c8848dd697474304344415782ae1a9435186f10349055e0ab86a3004a00ac8db869f0dda0c745d191c10d11356e0aa803f098201cc019801d0d6e1bb435c845d1ab601f43a187ff09da127c21e847c9ab7137c3444d438d6a0dfc6c64bb38d6a0ddc6ed861d1b9d055618d831d003a2eb40aa801d0ba3155404541559abe1ae435b8d43239a127c00e85d117660c6c18e8bad1bde05546a5833d02ce0444012802b0dda1a246458d61098e078c0a6876d0ffe13b407a80bb1a8d350e5d9831b063a00745d68def02aa352c032833d0d6e46c46a881670222009401580310dda0ae46ad804b1ac61a243038c8b1ac2078c0a687650e8e1e249358d470592355404b82270e5209541f682911aba43046a94bb38ba20c6c18e8d43176537be35a83771aad350e00e813b17592ece18d831d1746353c07f801d175a059c6b0884b0b8e1fec3afc7850ebd2eb68888b449747009401586a50dda1a8c83c81f703e604ba555d16109d927e618e845d0ba227e45558df31bd637bc234802d1abd2e4699e933505a52aae5c8802313f2174422e86f10d6e1bb435c831d062a1a246f5843513fe2aac25d4b9386fe4b5a5c8c5d11be527e62e889f908de37ca4fcc5d113f2357a5a2c6b506fe355a585c6b506ee378a502c03500424d424fcc45d063a) (ReplayFast.packedGroup 6 0x3b1c566c53f1dc128162bc8ee103c607647638ecb01aa008c1068de91da927fe001800d21f527e604c84c3237118f60bf8ed4861b0b7c08084c500d211944fc89ff20b20a7c14a829b1bee3b547678ecd20e6446c7658ed703ae0c3479083eb001e0fcc31e874f1dba171c24f95111dc10c364fc89ff20b20a6c766829f1bee3b548398ecb052a3b3c88d8ed703ae040416f830d0572131403491330fbe025c78d8ed093ff27fc14f8295053637dc76a8ecf1d9a41cc88d8ecb078e3b5a4ffc2df020227e4185861908ca131422587e3103a3cba4fcc61908ca13143d589e7a266112a40ac1871da905fe40a8ecb02fe23ee0938ec903be20fe2978ee0902b074c76481872a091e26047855f83063b52155c2bb055505560aa863105fa137c2af83c10d0916f60c786848b6714c429386b28a7b14dc29e90de8abf18c45ba41a98b7a06a225bc0f72271098e2aa837e84a74ddc96b41a98b1606a20c7c7131f9d06262cb84b682fb05f47ab84a91dbd05f625684a11db9055631882fd09be0554389868482ab0bf431884df1f9e1a1208ec31b023a021c0aa8b451a9e066408e8d5702ab021c37886b70d6a0c6c0aa83771b5e065c83893dd2416478c4f18d9f1ade2c2c6e78ddf097e181c14884ad15f5055618d855f02aa021c37886b70d720c6c6d78d8d02fa36f40cb907123c6367c6b78de31bbe12fc30384ad199e29a409a8bd882fb1a7c35291d100a216040be836682ab021c0aa86b9063a063c7a981891b5d021e08e81550d720c6c043833d04c637ba0abc74922523d52043c1fd023a0c6c15c8253010e16cc5a28def1a96055c0ce8d49069a49fc41f8d591a8e1d9416482cd226235543c48d5082af0c6c08e85b3168a059c0438d4b1abe37bc129806f0d3e1a94376831d062a064c1b2815711f62e441428815006a13042aa845a91f709fc5d141578d3e1a94043831b023a16cc6f78b4503260d940b38d4b1abe094c037831d1aba131440a8253063604742d98def172201bc37681570d1120560ea80ff01360b240dc8d551a9a025c08b91171e2e44a417287831aca081c91b85c71ac116ce0aa86b904c7098c18d81fd023a1bc418e91550b65055e33d83b702ad16ce2e88bac810f047418e831b010e16ca3d0c45317091e2611393f48b031adc8e34253823a0c6c1298d530abe373a129c2530b020c6c08e85b3968a05746f7458184a60c74043c08703fa1bc40c291e3039d157e35a858084a7094c08e86b506360ae42af837f0b66352c6a3927f032635222d9c31b0d6a094c2af858183360dfa2afc11d02aa1a7c35286b906360ae41b38def1ae6366493f8d8d04c706447a9425383fa047434f86a50636094c2af836704c637ba2afc6a50d3e1bb435a831b06ee0dac344811d059a157c35a831b06fe059c03882c909be055c0f885811a9635546b18d4d052247da2c0d24524ed157e6a8826388f20132129c9f9059a0b2408e86b50636098c1bf816704a6157c148819b1aa1157e0cd8d4b1aaa357c6ae81d505c203fc262904c84a7358c6ea8d9d1be637c4922809705c2075407f84c504a6363a131c69f0d4218ec352836716162ecc6de82911599094e0898f16823b094c07b811d06361ad41bb855f069e0d3419e837f02ce1604164826313f246b439c8763222616cc87580c7051e43d40a88d968b67365441f912f1b1206e46d04253823a0c6c35a83770abe0d34129833d06fe059c2c082c904c600fc6d68dab051e43d488987391409157e129831b0d6a04741bb833d06fe059c131803f030e064c2af8db11b0a36440f08113029a420439f89f91b6e0a74040455f8b66047435a831b06fe061c3c48d9b01ee098c113855e8f1303dc131831b0d6a04741bb837f067a059c0ea89f927b246b22d9c31b0d6a04741bb837f030e064c129833d02ce16041648263007e365c6c58dad107e03dc2d9455f82ce00fc15c93f50f4244f42af45b3a1021cfc2afc9f900f90ab604b89e684a7047435a831b03320dfa08ec581102a1604131811d0b8a157c0b38daf055a03dc6ef8d9903aa02ec103913f04a50ab6036811d0de2157c0b385810592098c03186ed1ba636bc11380f71bbe17640fb81570982138426e8de51bb60ab423387392359157e35c81550b0242c418d8daf1a86098c93b811d0b8a1bc437685d903e614bc6cc81d50abe08bc2d981568abf05bc07b921b235904762c0826302aa1ad435c831b1b5e03dc08e90b11a8605bc2b1845d1bbe46b42af87430ec61ffc3c4884b1bc11e262978f551b31157e01f87f50e7203dc35a86b90ac6117403e884b02da37842978d98823b098c47d811c855b0b9404b82b90f3a1fa415681d103b2197c0ab8de109b23772129c6b70d7246b4745845d086a376208ec1671b5e03dc13185810592374c113809b007e0c7418082b900f61ce439d87430f3a1dd43c487ff04aa094c2af89ff026206e46d293f503a608141e487cd0f660cdc08e81a093ff00fc0b38daf01ee01ec3a187ff00e60674036927703de27fc64e8dd893ff1adc37686b9086a11746ef884b20f237822afc49f193a37642af8ddd1bbe130c276845d08ce27fc6ed4c9d8c0e378a502c9f9010123ee14e8de28b0327e4131803f0d6a0c6c15c858102ce0dfc6cf80ef1bc60a748c490408b0327e418d82b90b0221046cf458193f2))) (q (ReplayFast.packedGroup 6 0x366c76c918f26722ccc39c485b9dc2135446a833d21da3b3442d8e1f9eba025c76848d59dae3b8437b84d50cde03dc0e8912b103a217430b928f266a235442d8ecc9c2303dc1e3829f23a60e823a9c0e50c624ca229ec0f709a2053c76f41fb818207446fb809503f63b6c30c84d308d21cb43a9829d04623b320fdc1fd028e067c0fd8d670a7a03046fb8ba30ea7045c04a81d101ca1d4a060c0e701a6039406f8df701820b9417582df1da23b5c7698239273a07d40f88ecb1d8e3b240b68e011d9a00fc14e91e7067a0a0a700c3b721d90326038802301d64bec17d82f11da23b3c76980970456380407c93d7019211c476f4de585d20a5c26084dd09ae19dc7708edf1dba11c407d89f90b4213c26bbc0fb13b935361728ee505b23b4c6a68de4855b0cf40398069098a03ec1568739227a443c8898e11030e3b1c13c8ecf069a4cf476b8d771da109e623482970c3a09e2156c46701f6059c90b8083235a3b4c14b8ecd1d9e08c48768353055a3b1a708c4c51bee185c8d14e0b9eba3b42156c0fb05de1194011806f02ce131419e834d06aa0d241428ed70c2e07847b28ed9055a3b348d68739221e1d8c41e801302990ab60f08d671b36017c12d8111058e0ab47684d7783c236923b3cec700963b2c6ff810b05de0cf414286170ece4444045816708ba35dca1984791db23b7c76d83ed098a111c6cac7e1210205426bbc10b11111d9e0258ecb1bfe3b8c010803900a2014c4b18ed503363b647718edf08d6012c765810b011e11e476d84c507da36543ee87e10fb2206c20a849f02fa544424d8ee10aca1d9a6aecd79053a3b3476a835321d9195608691ca832b012c1868ed302160654029802d286644420caced907da3572025c04b1daa065476d8ee320e63b3432a8ede832b042476a819508f2023a6b8cecf1ae23b4c771829500973b8c0848197011e482c76f84791d9a012c76d4d719dc604240cb808f1dbe11e46bb8eda8097012c6b84e0588ba11bc22d83f51db13806011861d0c363b6c9008ee485eb3b9426481010c2e0b5c2998ec700ca078413e8ecf05ea3b44995881d0cee1bdc5c8427d83c2019419f8e010fbe448c3c8801104f93806005800d1d0d37fe0ea81d71bdf3b1c1ae8ed69a9b025c3188edb00d23b8c07680d701a603540678def1bee04246d58edf1d963b4c26282d905760a6c87981d91a9a3b826f7c6311db63b8c076803f08d20a7403f87390e8237bc3d68ed305b20aec1854def9dbe37bc26284c91db618c47724def9dbe00fc30b8def26123b6a6f7c10d1d9603b403180970c623b94172885b0fd23b1c0ec8acc9bd73b7c26284c7159a3b6a6f2c10b1bee04347658edf01da03546f28ecf1bde37ac1424df9a1fa46126f7c0ed021637dc76f810d1d96379476780d51bf23b6c6f782849bf30434765810b1bee3b7c076814e9bdf03b40858df71dbe04347658de50cae3b3a6f5cd67098a131c76d853d1dc1379604b816d03aa0b8414790eb10b64e1419e84c709923b5476b8ee11dca37861e891f89b9b059c0b68dc582ca3b1a155c2d9055535860f181df03b23b1c7648ecb23b635846fb4dbba21e355483090511db6185c22584691dc536d618081fd08f2043a6d9c4c7233136c676a911b1d9936b630d8ee2986b1fe43fa9129186936ae035810b01d5369604b82e30fbd368676a83531d9d366e1fd92f29b2f3b541a98ec69b2b111c79086170c3a3b947678f47003e44426c6c10108be36326a6c1d51a9936363fc8b709b17161476a4d8988be3b64029845d193a02326c2c4471aff18747714d619ae63b4c0808299007e01fc39c910f1ac23b3c5d98d849ac335cc7698101053200fc03f87410f5a1ce48878d610c2e35fc6c2cee509b6261476e4d7f9da60a6408082df267a0c2c15d8ed09ac346a476e84db1ac23b924ecc109261637dc6b98299007e35e2419c23904620b4a32bcd67047a08ec2d9457583d6243a025c3ed1ae61314222860700960fb43ee87d913b23c3c76e849f0ae9195614e829b1bee35dc76945758fca1d0c3f188331ae635e46fb86551aee136c76985750cad35e607d807e8aeb1864772861d1d9e0bf403787e50e8644cc01184c500d2040493c85751bee042407581d103d61f7c16e8ed69ab7356c2234d77a0e23b640cb91d11d9a1954035802319160fb46b984c5088a1f743ec89d9046e3b7232ad0711db20fb40cb8d731dca0c3430c8f211da61f8c8e8883312c6195436e91771da935d608084f09ae7119c22f8df71ae341c476c45758c2e025476480991dba025c7688d67061a3b9417c84db0d0a126438985750de535a615d91d89acb0d4c76a4d6188ce357e269844a9abb186476c896308c23c846add5250cad3566a91808a9aab0d3476a4d53812e4baa6a6c52f1d8d351e14a8ee29a870c3477149e793ce1fe264ec19b1da92ece08082e90526119c8214bad80463b8a064c61b052a1e343cb87c9175a197c0648edc975b48b45d1c4d309aa3b6c5c8c52b1dc1281630d829504ca275604b809505ef3b441c28ec884cb0b6c033826521e6088c11582b905ee3b420d2c61b13fe0692064c2950c3603240e88edf061a3b6c03884d707fa42245c88ed7140a4bec768878d0f2e1ffc4ea9546972307940ee8ee10af23b22502cedf061a3b6c26b8071140a3b240ed81df170b) (q (ReplayFast.packedGroup 6 0x15da33bc45f2469174676f85371d8e07bc764809503a20304767806703d23b2c07f81f51dae0b9c0fb8ee108ba36ca2bbc0d3011d14de76f85771d9603fc26280c11d9e019c0e880d3029e37dc2e88ed703e23b2404a86770ea638b43ef91330896117429b47538cee3b7c2bb8ecb0ba23b5c0fc8ee10b8e131407f80c11d9e0b6c769875308ba1f6c22547539dbe15dc76584c501fe053c6c58df68cef03046bf8ece8ba33b7c2bb8ecb098a03fc0608ecf05ce35fc13e45779dbe13140608ecf1ae2079c0f58df71d923b5c07d88468a6f059c047419585ce3b5c1848195074343f4041430983d607d4765816d1d8d069614b82e903490b8e91e849c81f303f407c81fb9d96012c6fb419583a207d40f887531d8d05560f581f503e23b2c1848ec6818305540608df71aca0b8a060c15501ca359c06086771dca3b541a982890c5e4aba060c19502aa07a476580f700c607dc77081f51dae03040e8807b227a07ec7ae8ed11b4a131c76f41fb9aca05520cac15501ca037c06c8d67007e01047668ed904620a1414186d906b6057c6cd415583f6055477280c101a63b8c1d08edb0c3217440ca43a185c605540728657050a1d9c36c862b1da63b5477282df00963b2c19e80c103a2359c1a683491dae1acc1e388490f4e1f0c1d086f70a6e3b820cacee305c60cf40258ecb02aa3b9476381950ece3b4c07e85770893355476b419582aa3b9406080d3003e08c4888819b032a3b7a0fdc1551dca3b1c6fb867703f61daa0aacec70182034c0728155050a0a0c22490c10c2e0cf476d85d11bee05b47658ed503ce07b40f592f71dc23b5c3e388b08ba33b8c0b39111011e0144029845d1db2258c1f68edf098a356a0aac0d3003e055464e911082ab17446fb8ec702da05523e3c7650eda44c43f287c7044608c411c8ecd1da24fd415c82bb264e3b4a3e3c2852182185c76d8ee309a211a4225476b9d9607ac76b81ed1dc2079c76480c101ca174414282830892185c19e8ee5222e1dac40e885c8ba33b2c0f581e7047608e41c841fb9bee030407b816d0ba23b9422482311d9a00fc03d87390ec607ec0e888888ea74bdc89d45d19bee05b407b81d117461d4c2e88003000a00fc78b8ecd05be07ec7008ed28ba305b4060875301ee07442e8807b00164cda2e8c67700c603040e880f70ea6479c8788ec905d607c476b42e381ca0a0c069801f0ba24442060c0d301ca0b8c76387c70182216c141801f0abf157c888485b85c6365a3e3c2e31d8e034c07281670f8e37dc888801f1aca0a0a3e3c2e31d8e039476a8b3306a647ca171c0e505c60cf43e38df7018219dc0b680791dca3b2c59981e703da08c499492f71dc2430430b8edb1162134442d42e381a60394141801f04620b8c0b39111166637da171c0e5050608ec11e8d670b660394141801f01a60304045845d00963b2c7ae8ed1012e0a2430b81d11db63b7c07f84c5089627b43f082e321023b5c444d13b03e24bda3e3c7c701a609fc0a38ee30ece3b4c14d8ed51d9a014444447c781a60394994828505123b3400f91111dc60a6c76a8ed306da20cc19040c19dc637dc0e880e51ace384414e8ee11d9a3b548f98353069a0d2419e83551d8e3b5c0608ecb03ce3b2497b91170eca1dac3bb87c72776068c8cf8edd0aca51e4772444981ca0a1477190c11db60a0c19e861703a2034c2248c4b1bee11a47088ee109a235947638d95089538460fb81f903da3b1c0608eca98973b8c888922500a2312c4b18a1e8893039414181591d8e3b8c19e82850c2e07440a8876d21021f9439f8c9d1bee11a40408009089105566fb81d104623b3401f8b3302aa3b5c0f581f503e23b2c76392f701ee46ca0aac23904760e4c0aa8ecb03ce0e420aac2391da20b8c1c98df704622ccc04b8ecd007e018c0e880f721e205547708ee303ee0304763415589a2055476d4b339d9a0a74771485b8eda1f9422546779dc63b545d1866f01ca216c76786771d8e0d4c1418289047a14cc439485b8c360a5c17481d110b63b1c0f48ecb01ee069423488d58a663b6a42dc2e902da3b2c0f681eb1dc23b5c19f827b0f2e1f2442e467782da3b2c032867701f63b7a33bc1eb1dae0bac0f68ee10dee13540f38ec9012a0744072919b0eb21f143e486770c2e0a2499e833d203a3b423a9c33d01ca0a0c11e82890cde195c439457783a20bac2698eeb224e025c0078ed1089a14f630b933c83f73b8c060cdf701ee03940608ee503f615dc14e8ecd23e64cd43a9833d0c2e3b6c234853d1dc207cc764912f0eda42043f2873f00fa002441e8ede8aef07ec0608ee51bee03dc76b81d101ce03940318d6710b60cf48768ecd007e2dd41418f5d00f6185c31786311da244f486f8edb1b4a4a0c2688edd0aee3b8242dcdf701ee074442d8ecd007e37e403d485b81823b946fb80f70ea63b6c234853d01063b8439c81f30ec60c268978ec883f737dc07b8ed703a2039476982dd078e0a7c0fd833d242644aa0fdcdf71dae0f1c16e80f723e63b3418482b905763b4411c82b6818337dc07b8ed703a2039406081fb1d9207cc77086f710b63b4c14f8e1110920cf43d591f3227a4514766485b9bee03dc0fd8ec903e63b8426a80c103a2039406f80d900c6359c42d829d1d9a3b5411891f30a7a4cd419e835506923b6c31586b3025a) (ReplayFast.packedGroup 6 0x49e477140c38186044401981271d9202540bf88fb02563b9417982fd1da63b3c07c806704ca3b6c29f8ee127b63b749dd84cd221509960bf812b1dca0bf4767826505f23b4411580c3003a03541798ed304f635fc13b427b8526157c6fb426582fe04ac77282fd1d9e019c0938ec905e63b4c07c88fb01d20254061811100661e3c3c887770fb61f7a095c17f02563b4c09382f105da04a41c8412b825604a40188d6704ca3b3c13d8edb0c7a0584143427b84ca3b3c07c827b1bee0b8c76a81271d9204a409580c300620d4c249828685c70a7c771427b82fe035400e855e84cb351c07c852f1dc2135447d8067024e3b2404a80c30fbe44cc8a690f70a663b6c31093e70b9d05fe0938ec90afa3b6c0bf81df159905fe0158025018205fc07582e31d964c2c13d8ee50caa3b4c264885d01da1db476b84491d9e049c76480950b560992171c27b1dca1cb40938ec903a615cc76e802b004a03040bf80eb01da11247678067012a030c088803323361dec17145ab84f63b942248dad1d9d15f613d8ee510ba00ac01280c102fe03ac07684491d9e049c764809501861884269857d1d96074c94693e88afb03b4025930b1ae6410c6fb457384f63b94267802b004a03040bf80eb01da11247678067024e3b2404a8129018604444588edb211a2224770427b8b5621740158025018205fc07580ed0eda3b5c2248ecf025604a409380c30066359c8ce86170c5a3b6c77188b11dba15f424e84970ae6127c8618edf067a131423284ed23f609ea458c02b004a03040bf80eb01da112476781271d92030c08884cb107e019c04a888983be466c3bd93ba8b5700ac01280c102fe03ac076876d1dae11247678067024e3b2404a812b018600cc37a87051dc2077c2be8edd099a159c8cd881b0b552176015817f0892216e76788478f8e3b8a40ec34f1da905fe3c4876d1dae207476a834f02fd207640e884389b208da40ec1271d92025406184c108923b3c033919b0ef6044476e93bb107d1f6e0d184cb0aca127476e47c781820a5414b8ed31b5637da2bec49d092e16242be4789834a3b7a3b6c127072604a41c5472d8252049c26a84d31dc2423476d44499aca112231ec62b0c661aca249cd67018a3b942698617012a3b8c234863d0e59112601882828187030c16b80310506030c2498ee505d611220a9c153210626123b5c4671b1237da283c8431d8d124e01582d7004a030c019801d0062359ca538507050a0316314849281870b5c012802b0062030476782db05c23b4c76880c3236e0ada061cecf05d23b9426d8edd09be3b6c1f984e11dc2009476f82e11da20b6c76982e71dae032c06280c3022200cc00e802b294e0e1476493bb0ef244cc7ff8ecd044a1cac01f8df71b1236122c9c5991bd2450c76481110a663b6c23385931dba394c4c24593a28600cc1a78de905ae1dac76983d110da4f6c2c9837c8ed70b7c9ed8ee48ecf07940bf834f1dad1d4e3ff8d748c7f07646d9461f8c360ba414b82770f2e1ffc3e48de48ba30cac31f8bea8b7b078489e8065034a36947688739221e051c00580130fd20b9c16e8ecf1da616f46fb933d0c2e18c441e8eda8b7b08e43b38f5c8b0707840b6814d1bf215de0d2827300f905360f08065034a000c0048005007e0534766876d22524cd43f28617107a3b6c3188ee50a6f132417587de87ff0a4c30f43df888e0e8689987f910950c26275849f03e2419a13ec4df01820bcc5d68daa83ef0b6c07e81d5044a09dc3c990f7103614ac77084c72772171c04c8edd211207c62b285a682ab3bac22240c183ee0c246fb815508ba3b7c06980c102ce02240298ed908d63b8a060c3091bee055422e80d301821e2476340c19dbe131c1848df700963b2c0aa845d034a14dc76d80c11d9e0e840f88ed705ce0cfc13e861713fa3b7404c912687430c246fb815508ba030476783a105b6362c76943a19d923b7c26381a51c590c260aa8edf04e711c477141559dbe055426381f79dc214dc0cac52b1db5055676f81a503a205541398ecb032a37dc0fb8ed703ea07c40fc8ec725ee3b84184913b0eda1ffc425430986123b7c0d285371db6030476781d101a6059c86584792626161476683df1da507de76f81a502aa0c241398ecb01823b3c03381d105ce09f476381f71b663b8213ec0c11d9e3b7c0d282e704f90c2676f81a501823b3c04a80c31d9207bc0f88ec704fa3b5a0cac2731d963b7c0d280c11d9e065404a800300163b240f781f11d8e3b5c0b6906924d9065676f81a502aa030476781d11dc60a5c0ca91b884e73b7c0d2815501823b3c0e88d7103ce07ac6fb8ec91dae025417391b903f70a5c77141a581f603fc0fd41558c2e14dc76d81551bee11e40d2426d84660b1c15b41a580963b2c29b8edb1dbe030476780e701a6116c4fe802107ea0ffc76e84b901120264987816702b63b1c7cc8ed703e207e476485831dc2159c64a41558c2e14dc76d8edf01823b3c03381d101ce05540d2845b13fa0fd476e8099261e1d3a0aac0c11d9e0b9c139826d1dae0c241d08154834b185c29b8edb01823b3c0e880e701ca11d47718ed9052e06940208ee513ba025476481f10b7914de0608ecf0a6e3b1c0fa8ed705ce07440f78ec9012a3b7c0f48ecb01fe07dc77080670aee37dc2338db28aef14dc76385d1030a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd5488d84c106921e246cd8ed908de05f476d8f6502ce160c8318eca82fb3b6476b8ee509ba135c2298ee10e1e12e40be8768834b060c772802301820aec0d28ecf0c7209f48dd80eb1da21e2417880970f1a3b5c3c8852b17464c8477041a58576060c01180c1236a116476d95291dbe012c6fb84690046030c6b381a505c63b3487682310db2366c76c876b00821f943a18d788577008c0258df705763b3c2d582ef266a3b343c482e30b9e3b6a187d0df05090b8e0258df708d200fc26091a48577060c772804b1bee0304174827d23763b443c4878d22261ce415d8edb09a609e215dc04b1bee38140258df700fe010476c83f508ea116a13ec2e9009637dc260878904f23b6c26e84d71dbe3b8476e847113f2187c0ef81e504563b241c88ed684f311a439341838046012c6fb80c105e63b7c07581a50982137c26d84e11db63b7477091a901321f8c89990f7030607dc941803f1d9a4cd476793210f1a3b5c768838507023ffa0fbc04b1bee0a5c14e8ecf266a3b320c1c0c100463b7c0258df709b63b7426f8edb23521f943a187e321ee44cc04c84e11dc2130423881a505e6359c34181831d9e18bc0fb8d5d00fa3b1c0b38ed504cb418c17141f7809637dc0618d67000a010401f8ed91d9a43b41188d9b067a0d6c2834183809637dc06180c1052e4c8413c80831dae0cf46e683c307ae3b2a025c0c100d63b8c01188fb1dca07dc02581831da60bcc33d80ea83073b7c02581f70c2e060c76d88fb1dca3b8c011806b01821314232826505fa03ac26d85351dba1fe41f98e7c809707dc30b81831db623ec7728ee3004601ac0618d6701aa042c7698edf098a119413e8ecf0c5e012c14d8ecd1daa01448f98231069200dc0628d9b07d6100476c84471dba44cc6c6404b83ee3b8c0858ed31dbe060c76d8465098a185c0258ec70fb60aea025cee302163b4c76f81831db6119426281f70c2e012c15dc9e71ae9012e0fb88fb1dca09f476786291dbe042c76980ed0c2e060c76d8ee300963b2c6b385c50b8e3b8415d82d905ba3b4476b8f5d20920d5c9d142bb83aa119426280690576443c3f4800f088d0aee0ea8465098a1e9c18782011dd6112a13ec1831db63b8c76f8465098a042c76980ed01ae03540fb86170046012c76587c705b60aec44441f783063b6c771802300963b2c0fb8ecf0c3a09f406a80d701da042c3e38ed31dbe222416d84c508ca0aee3ed90db1e8109f60c18edb1dc607dc767861d11f63b94011804b1d9601ac06082651da60bcc42e8edf01d63b74262846509c20fcc1ef8ee084cb3b3c0c18ee3004601ac060829504fa03ac1328ede84fb3b8c14a81831db6187447d8ee500963b2c17c82ff1da23b5c566878c8417014c88841f791f63b94771802300963b2c03580c105fa2dd499e8f47265237fc768801f1d9a07dc07591110116059c22e883300963b2c47d8ee51dbe138477085c7034a130404b81831db601a42788db30ff60b643c28ed304160f1487141f7812e060c76d80691dc603b40858ed31dbe0b6415d829b098a43ca0c1c8fb1dca07dc0c18ecf0cae3d1a0c1cee311f63b9413e8ed312c6060c766829b00963b2c3d587fd0f5a212476b87f90f2207dc07c84df1ace0b6c1128d69061e0c2c13a8ed1078a0ae419e8db5214e11cc22d8381162d060e0fb8ee311f63b9413e8ed312c63b7c06a80f900963b2c02893291d9e019c16d82950f561ff43d681831d8e075423c89fd011a3b740b384c318691eae0fb8ee311f63b9413e8ed31dbe03e426f844908f2116a0fbcee311f63b9413e8ed31dbe03e4011806b0186185c3188ecf05b60a540fb87ab0f5e1e443ff8277044608947668051006e11261fa83fd1db23b742358b7083ef112476888fb1dca09f47698ee30c623b3c14a82db0c2e3b7c07c804b1d96060c1858ec705722eb40fb8ecc975b01448bc444991f63b9413e8ed31dc618c4767829505b6185c07c804b1d961e343c887ab03063b1c0ea84491aa5258e47d8ee509be3b8c011806b0182258c0754acd8f221eac424496380963b2c47d8ee505fe3b5c0eb82f91da2025c13e8ed31dc60bf4767829500ce0b5c07c8edf10921eac3d387910fd243d4263833f170923ee025866f0d1222c637781ce8307012c76580c310923b5c76a81832285222616d84c508ca18746ba87f922661e44917485d89b60bcc6d547db80963b2c2e3883e8ed7131422f92088a6b012c76584c509c23b846c485c71ae9099676d8ecf05b601a40d284c11a863b9426d84e11dba3b8404c83f30ed6443406180c103b2078c7658ec7009637dc4c287e30fca43dc3a1808304ca059c29a479f83b23b2a3c7c3011dca136c76e84e11dc21dac1f9809900d20694260823104723b3476882d9221a1cb46b0476d9da603e426f84d71dca3b74142823104723b34768829b0f3d1cb60f181e51bdd173e6b3852723423b522d5c0c10afa46d22c1c16d1b2d15f68ee810d1d963b7c2b9ced5067a0d4c1a68ec70b063b5a29ac33d02c90d2e0c381650a5214d41a5449385de124a2afd10f1309030e06181ab1d9114fe6bf928d1e621132061c02b004a030c0cf8033003a529ca2c44939aaa0a0a224c52b07ff3b7c2638ee087230e1476842e382da3b2a095c12b1db10996132807e84f70a4c1ff8265800e09d20bfcdf70257) (ReplayFast.packedGroup 6 0x211a005c0f91d8e0324076804b1bee3b5c0f0800d1da60434765816d001607ec767400b801a3b4c0058ed70023012c6fb90ed1d9a00fc06480f91d8e0434765816d1dbe078407680631eba3b446d2913d0aed0036005804b1bee003414c829302fe3b341188ece801b0324076804b1bee018c07c8ec71dae078400687df0f2244a40608ecf067e07dc00893b28183002c0258df7018200fc766815384620324095c0d50505030600580f91d8e3b5c0f0804b1bee018c06480ed001a1fa439c80d5018603048788dcd1d964c2c8f9827b1d9900360058ed701f23b1c06480d501a2030c04b8099000600347688edd02563b341198bf31db205fc0a98739222607dc8f98ece83ef0cfc13a417f819203540258df705260a0c7674153819203b40258df701860304188807b261607da095c00b01f23b1c76b804b1bee0a640958ecf067e22ca095ce1f00173b5c0a98ecf025605fc76c8edf0186025c768823901323b7406480d117e63b340058003067a03e4763822b1da609ec39c8763276509ee0258df705320324076827300fd05fe095800b00060cf407c8ec703c20324076804b1bee05fc769810d1dbe3b2c236816d266e01f20bfc12b01323b7404b8ed100160cf407c8ec70192012c6fb817f26163b2c1e3916682ff0324076804b1bee11b40bf87410e861eb43ff8ee3053e13b4185849f057249920bfc04b02fd04ae07c8ec703c20324076804b1bee018c3f487391dbe08ac13d812b1da509ee07c8ec703c2012c6fb80c901da034406780c31ace08ac7698ed506920d541328ecd007e0a6413989dc84cb08c46cd422b8192012c6fb810d04c907ee0fd938482a703e413393a681f30324076804b1bee018c06180c101f2043476f8ecb04f6443c6f581531b9a160c76a8ecf069e14cc76b8edb03ae0b9c233916482a7054c767804b1bee07ec0a98ecf04fa057419e827b22261f0c06480f9021a3b2c76f80ed009637dc031822b10f244f440e8ed703ae49cc17385370746185c77286f520a50ab62e385a884fb03e4064804b1bee0ab4767857d0dae09f2156c8d504f6443c76f804b1bee119c2628d7f089509f613d910f019203e476f80d5009637dc6b3857d0c2e4efc29d8edb1bd6468a13dc0c901f2012c6fb8d6704f63b3c2be86d70a52437c8ab8da104f71ce40258df703f608ae06480f9021a3b2c76f80ed009637dc299852f1db63b8423384c503b2020c0be816705ce3b542c98ed681f3235411587391da6054c76782db1afe14bc07c8ee08457030c060822b102a0592115ced302a63b3c19e883f05b6012c6fb8293019213440be81d91d964c2c6b9825504f600248b5879682fb0324076853e82a7030c06088151aca059207cc4d1221e0324076804b1bee018c225844d08ce003c985879f0fd103261568edb01f2032426e827d1dc103261158ed701f20bf41568edb00e2012c6fb817d02a63b3c14980c105c63b1c0ed81e31d923b8404e923701923b92115c0f9055a0c3476d40f99dbe0bf41568edb00e205f40a98ecf05b6012c6fb829301f2030c060822b1da20abc76c804108da0c444ee89ff0e720264006861722263b744fe827509ae0cf497d8ed7067e3b1c2aa8164855f08ac768809f1dbe0bf41568edb00e205f40a98ecf05b6012c6fb80f900c603041fa82af0fbe026476e84d725f603ac76b82f91dca0bd40a98ecf1b5a146a157c22b1da2027c76f82ad1db601c40be80c106ae0abc22d92fb01d63b5c17c82f4855f05f40a98ecf05b603e40258df700c60bf41568edb09ae3b7404c829321e60ae4074822b1da2359c2938531256908ae76f82fd055a3b6c0be81531d9e0b6c0258df7052603e403180970456354c99587df0c2e1e8c89e83111db20fd41ab89fd279a3b74772865f055d0d5e0258df702fa054c76782931dbe44f41888ed9055a11d476d4311808211b46bc430d83c207945c240c981923b8a17ec3ff055a0652171c2ad11a90aee19e80c30182059c0a58dc4855b3b7c0be81531d9e0b6c0258df7052603e423384c51afe1c9a0a9c15305fa543c0be428b8572091a0a9c1531dbd09f613e8ed482a701bc0be8301009637dc0608ee300460a7c23880eb055a1db476d830d1dca1e3c27084db05163b8476e833d0e5a365c0a98985000a1f943a18254855b3b8c0be8301055a3b6c318868c855b185c260804b1bee11c40be829f01f203041868ee509c2136c7708edd23521f8c89987e50f5a1fe43a18d751096485c2e28ecb02ce08841e28fad06223b4415c8f1a82fb3b4c0be8ee284fb1d9c0f18ec684f33d7487682d284cb15cc765425588ce35e20fbcdcd1d9506961478225007e35e412a878b0e8105f60258df7004605f430b81f7034a3b3c2d593350f123b3401f82651db618642348ee500fe136c39c855f1db9099617785ce834b05f401180c10c3618747728edb05e647fa0bec04b1bee05f40378ecf052e23240258df702fa01c40378ecf052e01b44bc81a50db20d9c13c806d1d8e012c6fb80c11ace099443b42798db201c4037897900da0d9c76d804b1bee0ab476f41a59daa05f40d2807100de18e407080c11bc20f449d483c2834b012c6fb806f1d9e0a5c0388edb0f123b5c17382790307131476f417d8046012c6fb80c30182359c0c181a5052e0a740fb8ecf1d9a3b548da90ed0462)) (q (ReplayFast.packedGroup 6 0x208482e94fd0df1141e5e1821117ea080494a8c0689db4cf41c4449d8402172a121c27f0485124e27a935b0ad604c4a95421ba75a2f0a108c4930422245c48d8b9a842308445ed854d0a9e1272108c71f0a9e301c10890bf09d9084624984b70b1e245c48d821b0422323ca1d44ed98122f942a68bcd0dba028c5fd864d081a1b84427880304e216b45f644e5a58e3022260c201148912e635c858c896f1c7c2c785d8893b19a40518bfa89271c7c344854f180e166433785b509d230220a6c72102990da61b48164890717943388624889b07640eb8f5a889301742ad430f821a088217dc36506ce0bec18744479f1e3d8c0b68e66885f43141a0441d874a0ca496743ff87560c2e185944c85431e6415043a390524d3a1c8c4c509d90d5e85587a483f352141bb412189c207e41c881cb013a0e8c0e7812107fe0d5c20e86b92156124408781931ea510761c892c307450ffe0fc87050722072c1ff81af228d0ffe1c881cf07fe0e4494983a2880308bca6390e912f50ffe2a8941e829f13140a743df83aa081a1d1c391039606bc82484e1039e0e140d594190a9a41b435c86b70aa212ec981843505a6278c9318d9f1ada35bc6f18b611ba50e462c5859120910d5e38281f905fe138491b92fb013a490c0e584830b16451a1aac6af065a0cac968434789ca167c624433f8762063c647430d884a1852185c71707ca0f8c645870885fb0bf457d8af505fa102457542fd9ffa2bd217cc4bf0b12127425c42f782124e7217ac4cd26090b8e0e5805503910aee02d915a855f47148ce8388855719a43328d3a84fb1b4caa0427b8b3a4b2213bc66d0cd22e22139c59d265a15aa136c4db278d0656126819506750996028808c847319a4115c66319b108961128ff31f8e0a3c7624225926e39d414e8fb283f707ec11288f10456171c72d422b9f5e0a5c72e422591960a741488e710b8e39ba0fdc1fb1f163f142e38fc283f707ec112828f1f26171c7f842259c9a171c76141fba7ca3fba0acc159065251c20fbc42f1eb106569b2860a830717d422b863482ff14cc1b3417d89760fdc24e41538142136498c414d86360f8a07cc06f04c9032e62380a281930e4c59f40c3883a0f72060c6af0d4e0d8a03dc4c703ca1fa2027c2ff2639012e0838057017a165c961915e8023013c92b400b81fe4942003c05919850016005833d01823b3c07c8ec7000a032400390ed1d9a353470540078096030c003400b81f23b1c0258df701863b2c0b68005019203b40088ed305b20b740058ed11dae3b6c7718469242e0e1439c91f51d9100460608ecf000a03e476380c900f63b5c0088ed11a9a3b341188492802301ec76b80c11d9e004407c8ec7009637dc0618ecb02da03240768239070a3b248f38039007e3b34163825a80f7032476f80c11d9e004407c8ec7009637dc0618ecb02da001406580c701da0bac0a68ee500f61ce42de887081833b5407c8ec7009637dc0618ecb02da032407680c11d9a464c3a187ff000a0b8476882e71dae0ba47728edf05b63b4c0658d67063a3b8c8538471109613c477085c51bc241241a393a28183001416d8ed305c23b4406480d504d9004606480d701aa033c42d80c31d960014065804b1bee030476b82dd1da63b7c2b9801081870014064810d1da60b7476b82d91da20b7c77282db1d9e032c0258df7018636ec39c40c381920434769800b1db6001416e8ed705b63b3c4ec8db08017001416e8ed705b23b4416f8ee505b63b3c6aa9060800f043c0644005800a3b7c0c18edb098e2e42002c00b000e3b3c00280c19aaa012c6fb90ef166500160038ecf001603e4763804b1bee00140b3816d1daa3b2c1a69206800b00140ca87390f3a03e476381db1d92002c0038ecf13aa030476983851da236c411382aa800b002c0038ecf13aa03e476380c901da012c6fb806321e2001401f8f171d9a0cf40a9400d83aa12da003c04b1bee001c7668225019203b4005800d01861ce4889827502fa1e740bf8ed305563b4413b80f91d8e27541c28f7103b63b220bec0071d9a089400680c30e72444c13a800b019203b40258df700c60aec4ea87e88187001c766804b1bee00fc00680f91d8e0324076807b00fe05b476582732615001e00680f91d8e0324068804b1bee030c0fb816d1d964c2c0fd873906223b64003879721ee1f940be809701323b44a058edc82fb012c6fb80c901f23b1c0b68ecb261603b49dc8ee10a563b6c233921904a9001e00680c901f23b1c0258df703ee05b4765930b03f61ce41888ed900be001c3fa810d1da6002c076827704ea185c15d817d1dc63b6c502844908ea4f347724007809637dc1888ed90192034406780c30446001c01b825507ea3b6a0fdc00b009637dc07c8ec703ee003406480ed00c6444c4ea87e90576076c87a82f683ef003406480ed02fe3b4c0fd83c50e7a003406480ed009637dc03d8195000607da0fdc17f1da6003400580f91d8e03240258df713aa07dc0ed81e303aa3b247708ecb2616065439c911303f63b6c5d98ee523f20cf487a839083f703e476381e31721065606480f91d8e0754765930b03c63b84076804b1bee020c6b9819483ef05fc76980f91d8e012c9cf8df682ff003400589d5018303e476380c9021a3b2c0ea80ed009637dc03192f0801b032406b80d5019e) (q (ReplayFast.packedGroup 6 0x3d7c44084f30a061b04192916320ae224c122884f0e6e211420285ff0c252356037806d10c24ebc1c983611101232e0b383cf004a006446481450a9a3832464c547079d22b6038806f00da130496d43cf915a22cc0988889298e50e41e79361285d0f3e44194391112531c11785450a96500c46483cf125122b644494c7110607f411788c9115a24a2464c06f00da0d844848393045e01c403783cb0f9e21440c086e30d7e25ba456d439079f415c42c87d322c60f3c1228301115922d62909346916701b4035819d1c36530a444d40f111122b6037806b163522262a980e101be42641e18883213201c4037822f125225ec1cb8719115a1bac365900312dd220e441894f11120064013940904c12226444806f00d6264c45a48838c2e220c36e90af111222cc038806f0f8d22ce036888900de23241c98361124a22cc44148c98cde2224038806f00da232449283610982232c46a870525b5235644190e912b9232e30b90a911052326441888900de22ce9c688b4915b01bc03693109107256438c888911061baa444c9430aa6098a43cc2191a7121c602e935e90c70e1c35943ff875652cc1ff483f907e218c69a86511981218e3258645197520fe5788b290c862cba341c6831d824ffc82348338d5e1aac358863b204a54a2341d0090d063ad232bd33d23d918ce35b909f28cd0ec62f982310c210cfe1e0818e84fb0cfc1d8827c8337129441d4159833618cc318868d0cae01ac085845905de022c00d815901d5207654c8a9e8b030274a1f418b8cca325a0aacd1b0b3a34aa095c06b00a208c42c08833011604ac06780d526520554315883f07ea30aa0aac06b00a208c42c088330256022c06780d5265205543148261107e062c36c881d0652498240ec06b00a208c42c088330256022c06780d5265205543148261107e107c615418b8842062a0aac0511066022c06a932904622074095400f93da003c0aa485d81260264774485b812a44b2424c4c3094a13ac8b080a8908f2444615483388f608c441f82311065142e35985098a16142401b483f80a209842f78f9a90671b9c410cf470d192076118900104c1205626484f08ffb015c13047e3812a47a23edd05720be527a095c12b01151f265538abf049609345a6413b8276071a3e3d02314023f723e1d4a7254d1ebe0fa81e924aa44123d6c09705b21f7a3d5c675237a26123d3c71711ad1e263c487bb27291e9635586af0c6d1e8e5d4954e885f10bc1e5479fa6ba4d6a354c6d307ea1aa422d46958d2a50123c6c78d1796194c55c479da7823d1c88e47998bb651fa3c8c6bf0c921b7a35dc8230f9a080486486bb0b951e3e2f2934e8f1b192463747898f12183a3c5c78b0c9e194c627478b953a2b6a3c4d2bd04b218523b6c7bb25a11dae36e837684a7036c9bb86db222a094a267c4cf22451da61c983648ecf155c59e47579e6624cc7b047418d5e0bea39eccf70e5b198c67d47278b322182387c37f05f51aa62df930c81e3074c07844838d86120a341c46511590a6614c8e728cef1324aa345938062164a10bc5fb042d0a4e14993228ceb132c9c1450788e2141a17bc06b05ed197e262867683071b5c0c1425f8596097a32bc10b1ab100460c880108c5f03bc881461f807641022ecc6d71a3d173e03789aa8b931c84a9845bd80d6381a2d6c5911f3d16ae26c9534885b140c21645a9814253022c9c01d1d2916366238b468b071c4ca78457d86562faa2b9c58b256514f632694d68a6b016c86640f181e2081a166cfcd27a1012e166804a8a630af44314507807e0a746bc44e58af241ea260c6a920ed0b160f286f70ead084633d84532a11032e0a1813d1f41021e04380cb0982301ca9b82c4810f08445fa8c09010e16745f6858b04222fd42608c070a0e3024043859d25722fb2043cc09010e08445fa85cb0982426c603421b846e3232065c4c1180e032c1c980870a62086a065c0cb18121b4c38980870982301c1088bf521c21c2c60085990d7e5332065c4c1180e08445fa86f50a0e14d42608c07010e08445fa91530dc1021e2608c070a622f0c1088bf504022914043853d010e30242608c070a0e084429a8bf4810f1c4c0658bfb0a622f0c1088bf5040229140fe86690cd62f6c5a492e10176419409f808722fe0b52065c4e5101e200c2988bc304222fd41008a4503fa13042a58be50afa30042b988590fa6160c38986d30b1a2f340658bed09ea09c49ad8405081204c45ed92e1169206242cc870b0726509455d41898ad211fc0c4458d84222fd42988bc304021554522458384222fd42988bc30402291426085768afb08445fa85311786080452284c12a6e15de2aa80a289cb1304603884f0ae63004a9b84e48ae7130460386bf0dc5130638c821117ea15cc5ed84c109ce154c5e644c19e5a2f941088bf50ae62f6c35a853117863c9c5f684f50aa62f3420485111006208c2ab84c10b9915ce35a90648abf1f041a0455b850a4cd49cc453f8e420c7c34845358b3a4b345f645078b32302435e8507148a155c60385350a0e291429ecbc304222fd4604891512324b1c274886110ae0bac1c98bb7104e172c2e48c1306523fb488e87c9071214f433a45358a0e291460487210aae14d2283c5070a6338642984535980e53cc274453184220902283c21117ea2f0c6048507093a) (ReplayFast.packedGroup 6 0x1bc035802500320de40388f19270e0dcc11794392026530c2a48f5f12d625840bc8145049a04d41ed8e0f06de3cd2038c027131616645af806d804e01b403b8549031101b60a480e301be0914013807100da153c2a486cd131616642a184f3045e22144b0892911ee04d40b8935d06710526a07802681c7154c01340df8aae009a03bc54f004d01861f68412804f009c0308555202501860308027119e22bc43b85472a7a22f2030c027202500a63919120804f009ca6380df112e00a4013807700c2059c068802500320dec0a2821d1165037e014802700ee059c2e2856280ef2f0406840618db601da014c027298615440148149004e0344038806f00da08bc030892906da25fc44d84c125ba0e4c393897a80c3225ca17822f01a201c4036905700c20de406f82990a8613cc281896528de38944bd40df81a2225c10a9057109e203c40186c1045e166484e80df12d2259427a8271092615a42cb84a112bd037e068821501c6037c2e18193280d018682b884d0f7a2154418884f10061b04a17822f10de01c4036806102964d6c289896509e61a5c34d84f909ee25a44bd82690b32427494a886109d2132407f839b073a14dc8809133088a3da2134c6c1045e01c4037806d0a861b5c4b7826f0c924d3c2518fda82970344098821511650526013854b298500a6a6180278aaa00a40138597111619944504029805215341bc816706f601de068806f00da0ca403ac3a506d500a62a68379004e1bc4377889701c601bc036806b00c200a4012801907a6059c2a381451d3e06dc90a85970b1612542ff83cf127624744d98999139a04d47098f3d1e3a3d1403b807504d609a40a4814b09010f3e0b380e30052125400c80250a8e051474f81fd0c26240c47a88fd079e2412309c16701c600a424a806d003200942a381451d3e07f406880710c26415c42788570f66200c41390290b9616642a184f302e2386446e46139d3e07f44978931026a4b047a28f250ace172a1e9c54d004e1bc437780d101c600a42a3855510fa223c45385970b16222c24a889309ea0f4c1f283930bfe220482b92c5109a176c3de84bd1fc23caa2ffc0d101c6037c9ef85c311590f4e449889701a2038c06f81fd242a0f3c44083d327be170a1e7d057109e215c401882704e24dd42e640278a8e009a1b7c29700e201bc79988bf0c763d2a14cc07100da508a013c54d112e03441b781fd004e0a6491183ab28de24ec2cc92950d7e438449a429981a207f444b80e301be0a642cc85c3035e540c49d92df12810a660fe8897259a0f4c49d894112621af42ce9294804f0a64068836f042a07f42a68897004e229c45586c129024a52013c29906de07f42a6889701a2009c360905710ae209c1e792950b324b34a3789d3297a248a1e7c0d113720eac2ff402781a208540fe89b3141e1c5c1d586d312d2009c38589cd2a2a16640cf9492853303441b7821503fa153444b86f7053226cc1e792cd139a184c47243cf8d8a1bd4068889701c6037c2cc85c3255206bc1c98d4107150a662a6836f20ae215c413829903fa0f3c44b42998a9a225c1b781fd01a2085437b905710ae209c472884f100601c403692cd13420a642798513026a241237bc6c5114e4a542cc859d259a224a1e9c0d100e201bc03688ad0db64b6c1e98fbc85330de42a1402781a20854453871703fa1b4c4b489cd004e0f5c37b870a804f01bc0358019004e0a6474146f78b32172c309c823100653ec48e45ff81a21c5c369870b079f16642e5436f81a2153444b802500320dbc2aa814506f63a7c453888f11020f3c7fc88aa89471bdc1a043cfa0ae213c40781c9033e3294a03889286df155400c8025028a0cf406883c500da01ac00c80270e424a74130836f11861bcc6c38da91aa24fcc6c9436f9c320342191c16d02d2352214cd27b0de50626068837306de08bc038806d13160de42cc85530a8650bc49494392986140c251896481c30ebc1b540d1804e00640c4832300de01ac06880e10642096c0bc41898ed60c8c07082990c26037c08e890f0bfe211444183cf131616640c4915f116242fc970806d00e20064013837504c2154c94f92da91070a640c4802522964c0a422c06f00d61e464898f8b1c9a0a3c7c945ff910617fc10088970ed7184c310c11d2831184e191806f00d6006401381790c2649eca0c46138bfe0c8c14c888301be0344037806b112e088410088e08bff062414c94c30aa60dfa200c4c508890c8e11788b70646154c46743cf85320dfc0c4432383121b741bf82998aaa06241e78371045e531c45b9439064608bc126896b048a220c037806d00d60a6430894130d5e1a9c4b7836b0c921afc7df432383120f3ca1c8371298e08bc45b85ff12de19243c886bf109e21543d98831066a1a64191922312f6184c31184010c49184e3388974880308bc911896f00de18842008393223917fe11786d927c625ac33194c4879f08bc2ff83cf0aae25da05fc0bf00f917fe0c4856106ed0f3e3b58189919606241e788c9111d06260c488cb10fa0f3e2aa83ce8313232c1e78889110615342aa8379112e01c4037806d114e17fc2cc81890d7a1b0435f88ab110222741b089090e0a52320c4d09d0dc6213c4268803101e417446a88ab12d2224c27a8271080a12ac0c4888a8bff01c403688ad0a86)))) (q (q (ReplayFast.packedGroup 6 0x1ae427e86b2818b03142a380c883031ae419c876a818b03242aa80c482b30aac67340c581921b6401181590302031406b867b08a61afc34685d10c6a17d4344852f0dde035c871924d09b21b741bf8971033a41fc888847d191a47320cec2e3070a02d410982d2818b0ca40648455033a06040ac86d906b618d429786d90dba008c1bf83652092140c46b80c486b70604011819d0c521a3429781590db21b741bf88d706c906760c086d901921b7422a89790a5e0fc20c5c3b5076e03aa0c0c15903020322062c0c503071bb4348418188aa060433d85d283030ca422a945b27521b6436e802306fe0604140827f030618a40c5835d076e150c07586a3108e021423e805901f2090446b82d483170ca436c92d70a5203143768691023a4ba20c1c4550db2008c43986ad11ee4cbc1ae868d09024ba20c0c6dd06fe1b64011863903020d8c1b3866f0cfa21dc1c9924f167e021423e805f13062afc588953d144d05662a680c8827f0b3c3fe82d08193032427d86b90db204fc337867905fa13a42cc81590c62150c1ad80c482b3032409f866f0cf20bf436e854b06fe2cfc1c986d906c104fe064854b031603240c186dd00460dfc47a8281027e54a42d4845909f616540a1852310e201640e78019021a1a3209fc6dd06fe1b6409f859910c214bc3b4413f8192060c2a288f504fe0a0427d86d9004604fca2d8543006e008c2ca81430a46016402f90bf048222c416a924d0ca904fe35c862b0b65032609f8599019219bc33c84e905f903260c5851102ba23ec140818300460324a9485a9069211640ac819c819304fc2cc886107261b64288815d11f609fc0c180c900460d940cc81930bfe166443083930dea008c0f98241117a02d406b88b106dd22f60f994070b85144606486dd0ac5062ea9b82fc827f0ca4481867d0cf64ea406486dd004622f413f86310c5231dc27986a3108e158c17e820d027e062a17ec2fd198e198c65e42fd8ca623520c5d2c7109e200c12092e10316194c32682fd0a222c2245ec9030cfa19ec33793a901921b6436e8023120a0d9c1b5837f07262cfc45f88bd26c2083409888cb18ee1ab40c048cb8046149c1db8241119603ac0579428920b05742b1490381921b6436e80230306158c0ae88fb050223dc31a852708b205643be876b0c7a0d240cec20d027e067247ec11d220923ee06486dd0ac6057436c80230c721e941b584590d1a235e1db8481048123563268b2a916f548404340c98aa251843378b730192166427488d5117d12363488107091903262a886dd06fe518433786d911ae18c447d85431806032445b48fba8c2154436e837f11ae19f433d871f0046058c294835b01d623ec348810d096d23ee21a826905fa35bc06248d78aa219bc36c88b7167e0e4c1b0c36106c614cc4bc48b796e622fc46b88b691ef1ab4315854291eb1b6431c87a502fd09a6327865314ba09a465148f1955a193c5e4418b831632e43278aee8317198c0c548d591aa22da46ec6bd0b3a427246bc54511ab54f445e48cf8d5a14ec0c048cb8c5a31da464c5350a45230e33d84530c7122fe5e8864d17fd22f6654864d1a0d22de546864d14c122ce9529406915f4d4c27091de80ef0db403b48ad827a00da185c3af061522ae2d48846914f527c5a08b7c914310fc64693b500be27d2282c50510dd227605a8438913705a487c48978176165c0e5489391ca32ca391c723043a0f9a09dc597027507ce19481f30715223e38990be9117192465b414981c605245b1430b8daa0db418541f7825e07dc01b45bf8b7e03aa444c889111612942508f029117402c2568f0691133c2480c84a9201922161228880910754348838245026222069708a07087d10461d594b30ade083c631841090fb0eaca59871728ea09f62c1827c8b031ad49fe401980321602285c0190a150ffe00c83fe908f00644234633803218ca29ac0190a691e2600c878884a7006412947c380321f0a3b6c0190ed9032e00c80ca86170064185435580320d520a9c01902a521de00c8fa090df00648ea435780320d5a13ec01904f9001e00c8006908b00646cd484380322fca027c019009d1f9e00c943c8ed70064a69472780324af22bfc0190afd1c0600c94668def00649c946bf80324f2a330c01917b9184e00c8c8e8c130064645460380321c022ffc01917cd178e00c8aa2841b0064106442d803210b20a0c0190281172600c8cc28b5b00642f145a980324dda2bac0190b5115be00c85c88923006424845698032529a29bc0192969144e00c92d88a1300649ca44f980324e72260c0192375128e00c931a8927006498f4481803246da1e9c01925150f3e00c85ac873b006491b4379803242aa1b7c01920f103ae00c80ea806f006401b43398032415214cc01920b505f613580b180321b4c19785830e26419462385970d4a54fc1ca80eb016205f4330426b8312325c3328cb884d354f45e4422f881e295a0c4c6690cc6326a0a5c6090c0651f20a4c667197104ee05d8725039a11fc2b740e38cd6198c5b240df8c9e190457640d1a07e40e42b38f8280ef0ebc3f3407181624de2037c1ab027501b600c927525960acc284406b81de43ac8c980c7266d009e1eb8574804b006405d843f062a0c742cb92e1039a16044218c8c803301dc0138553004e262c2cc806d01a2) (ReplayFast.packedGroup 6 0x1f4c1b28397076e194c5e4950d05360f221dbd2c7109a41749d787db09aa0e5c42c87d30f7a213c3d98ab7118a54341a184bd22ba0f240ea85a286cb01c45658653182909fe038864d0c9e2ab45608ae715de4b1c2ef884d258a417427a8ae9259a166470c93af0f1509a6192937284230bf40c092c7109e1ecc10b8269041e2adc5849491143d083e0388ac10c9a2b2a0c0c551048103860c6819307c9031699e83f08183015c02d81ce80e3031410786d500e213ec35b86dd00462b640c0907d01821adc219860d11550306062860f0d5e1adc10786dd00e2060456c84fb0daa41f406080230a9603840b085228303030427d86b70c22195435785f302c2152c07040c189f61adc011857d030101c628c8071041e1b5406286dd00460cfc2c183bf06aa03ac29f80c108561dc41318364818303141078071077e14643898023067e1a442c180eb02161b5436e821080e3083c36a80c50d6e008c19f8583077e03ac060827f076e0d64301860d00be4e8c930947700e10ede13f820f0a32160c19f8023077e03ac38980c50daa1adc36e83b70c1a017c1e793a324c251dc348810726f10f3e062860d0d6e31fc1958636876f160c30786ad0d5e17c42f9845b076d09fe060820f0a321c4c062827f0dba185430885f307620f3c0ae834f188a264c64943cf8e2618442f986af0d5a185435483b7a5b616d42ec40c1841e146438986d5018a1adc38580c1076e183463f8637065608c483e853906d50ede10787130daa1c2c062860f0a5e18aa060c20f0a321c4c1df8583067e031436e86110d5e17cc060879d06fe083c1df802301d61c4c1db40e18daa1c3c0708f4723bd09fe13f83cf041e1b5406286dd00461c4c19f8583077e0d54075853f0d22042c108842b0ee20d942ad837e8ee31adc01181610e4e14a4a65455b84fe083c1df8023079e1c4c06286910ab60d541dc911c8423183c30a847d0d5a17c42aa8533042109fe1e7820f0daa031435b80230bde115463f93e104fe1c16284939a879f146410780c50d6e1b740118713079e13ec2a58ad90e0a10cc2d493a50be61c9c1d8816101c11c160628519079e152c27d820f0e261b5435b86dd0c2a183c83e86af076203840b0870481c31b54070870e8e0b083c06286b7079e13ec36a861515b2008c291c53507b90f3e1078023079e146410787130c061aa406286dd0a464a5c94f909518ee18dc30886af0bb118de10786d5018a1adc01183291089148e28c820f0e26180c35484051772008c1df80c50daa1adc36e8431083e16a4348855b0a46091430686b309e62f7a291c7130d121b54291945b0ac61c14a314603841e008c30183cfa39e16d41e74603818a146410785830c1e17c422d85f30d5e1ab436e8c770bb3158c38983b1223a1c1434443bf877e1a04a9d4181a73610840c04519aa6e083a246c6b7274617cc301436f806a00cc010836e87e30a1417782ce875b0d242ec41818bde10cc0c0420f841e153424642ed803a10cc32a8ad90d6e008c30786ad0d4e232215bc2b705da50d21b7c02305c71424393860e841f1b74062848d041e18dc01183550db60b8c1bf836502c21e2412042e38dba0314246820f0c6e0b8c1d6872119110b8e10786dd018a1234171861102c2174c131861102c2174c35386ad00460d5435b872106da0dbc644421180460d5435b82110e1d0eb601183550db611441f8837f06ca0584294878921ca0eb21f8c4510db6386494490e5042214a41d6436f81ce035c011845102c2516c387872106dd0ec61428f470a310eb635b802320fa16f4284847c85c7008c30a93990a11084601183550762424c1b240c18be60a14060420f8c6e0314246939b2826008c1aa86dd07e24e6c2158211282614fc17183ad041e318c8bc92e48c6f155424642818db219f414086368ed319940434679aa2208da1d8c721004618ac307805f0b520ec41b5462b8d5e18aa2e9c6af0ba5195601186150c2210cc393463584ca311430a43b187623d1c7a8825a8c5717cc1b58f47266a1a2a2e9c6a706c9174620f860e8a47008c289c615083e144a1b2c3670a460d922d9c6dd014514f617791a08a470ec49e9448d8dba028c06243f18bde1b6435b80231a1631fc07c88cf07e10d5e45993f083e716642ce92cd17d103160f98b9701890a7e38f848c818b03141ab81f3053e5062276c32909d90a7e3be8183023a48fa0f9c29f07721c4ca72953b09c207cc12084538046144214fc0c50a460d5c194835b0b66114c1098361258e080442b88590ee2209c3e988e50a7a192468b93f1137a0e4c09883cd053e05d229ec0c50b66084c291845306ae0d84100835b258e215c41388e50a7a2c4a2d9c0c506b6148c1ab86410c9e54e45108add04024b1c42b882711ca2c5429ed3f1072653fc43044ed89da4472291c0c50aaa037a288c4810d2113f63248d1689d313a484e953889d3427410943619902192456d4357874a540c01194e928c22e940d3821d09c20d5a1adc35b06c1084e1098b1c88a7287c3248a86876f0de4a3a43b58c82193ca9c835b11ba2c521b0cb2b0c9234da1adc6410c9e2cc2109c6491a4d06a628181a881bf14f406f853d11162baa062c0c506b64b941d283290db2386478d821306d50d6ea7480c485c71c84011837926fe03aa109c52f1749067644f8ab28193)) (q (ReplayFast.packedGroup 6 0x307c2cc821a893b023449386dd06fa02143318c0f01962ebc60586e5026a213c34a90dd29b63034122858b034a0842239c6c12a1a20dc14684bc836341ec11b408d811a1adca0c808d0d6e06c4123420f828604f439341a5a8260ae40d287bb050d06c6a58808d0dba032c0d886dd010a0df404694b101960ae4a099399050e158c0d2c5fb08ba18547dd8fdd244a3a5c0d2901e836306c437785630f1206ac1988fff0d2106c612b821127da1e240d583310362039c95340cb8b2a42fc10880cb0f121eec56c82590a0204f4198812e83e74ed42e48c8c811b198c04681f3041e22dc5208be30dba0df42398bf10a9a127431088a0893b2f245f18bd9086a10246b7941888e7021436086df10ae209c100849d0b9a16649668237191a2fa45ec873711ca12b42508bff1bba3e5c78387132429083e0f98663011a021436086df10b21f4c426905d109e1ecc23982410e3e541c453820f09d2341a239c88309ca1fc20f9c663011a021436086df109a4174239888f09722ffc5f881f3275d11ce331808d010a1b0436f88590fa6213c3d985450b36223c441866529f229a467383972191023604286dd06fa198c2398c69011a14663328c5c811b13ec5298adb0a8e4afc627808d00f23a5a1ccc399119a092c59d44ff984e2ed4a9e8a4c89fb28cca488b8089f3199c3328b5689d32ffca488a8c89cb1994534953d17b111ce04286c10dbe213c3d98a5329222efa229c5c10b7d113e68194911511109e3338665169d037e06f883e8203040440a441981de14c2156c4c70559082607f8208829f03dc0a742ed81ae0bb21e6c0330b250efe0be8cbc876b17c42e84395812a2172061c4ff01850d8603387948017076400542ad83b20ab2104c1d904110d6ea598b7e85db037435f429fa966198214ccc3d0cd62d5213fd00f202a117c80f40b98172017425f423b881a102c5314213a68a0efa09dc405027501b62c59407254607f405a85cb0b3201b209fc3f129d65362065c4290c2902160658547019615f4042823b276a109c20c94a9191a38640388023042604fc08e93fc84770214065857d276a109c20c8c8d1c3201c40119537042715a411b84e50b6902162be80cb00e2008c70c82130f121eec00e8033010a03a40738583078617fa042c0cb0afa008c10987890d6e02140388033003a50640d583310a6e0e3c4f4823b0e260e54229423b9c32008c3428c89254e11cc34686ef03d61f9c0e54213810a1b74038857d1c320ddc1b0813f0602047418a823b01ce160c1e1882506b6506410986e310b21f4c14c839704fe199428c42998532401211dc085027e008c2be8481031e02142be813f023a506410980230902069c03883011c320d84412835b19120ed437186ef10b21f4c11d838d07260a661e685c710c108ee18082c92a26072a09fc57d0d221a34389829f027d0216038857d019602143dd823b22ae0fc211dc0cb0afa1eec038868d0cfa180a0d8c033003a17fc23981b0810b15f40428071019608ec33d802305321202042c23b0cfa19ec2be80cb0c56008c07580af05aa45fc042805f05d908ee2be807101961a3418a84f90afa1a24377868d019601c4011848104761e9431c844f004625cc0d382c90b6e124c0e5423b8d1a008c2be8481062a01c47ae8283047625ca0d8c033003a06c40d583310f860e3c0f582cb03950ed61098071104a0d6c274859d03520ed427e8636827f47148ce870d027d18de1da8b128c5701c414cc4550aaa0a62301c28307e113e646182830bee1e8214fce1900e2160c412835b0dc6213482e884f101e0d849fd86910d1a1bbc33784db0fb60a7c93884f88bbf53e469445d98cd233422ebc481058e25ca0d8c033003a198429b82b1036203aa2dbc0230b6e1e941c545b79eba455c00f86608b6b3edc9534299853216c6352883285331b5c7db897305660a642a181f52a0a0e2a248c4851fc90ef61bd858304fa034c10c8490831f0ef40c745a389ea4d8a1b0c3610c82193c56e4213aa72084a2bec2410a9a032a162c4d50589156e2ad8b530cc62d522adc6670cd630f2291c05b006d14660388ac3183d13e603884f90c9e31046178c37280251ac2b38ca489f32b4c564940087e31b5c9c542ed88aa11f214fc071158a309a13fc071187a193c567420fa8c21a0438f8691216a0c8425b85b1053d04be0d585ff039a0e3c0e4812f015e175c1ec93c909f1032e10780cb0dba165413f420f85da032c3c6820f177109fe10880de841f032c36e827f0422165c2c583f10c92032c1078aef13e22ba21f8ccbf0cca326217ec31b10f90bb606586dd04fe1adc051871320ca191c3298b2d0cca2bf213fc0cb01bd08469f680a2841f01c45608649182d032e10886b9283208441f885190196165401187bb05da2b640a040cb84fe01c4108859507e21ae437988f105fa032c1229163041d0bf613f826a8197008c01280cb087e02ec34382790b6d083e0388c150c9e083a13fc27f0a3254dc30b82fc876f24847bf8ea308d63ac21b2d48b1d2611a480842fd8c9a194c1b2878b076e0bf228cce1907e3090425c821087cb1b8c42788030f6617bc3079413080a091485043cf8f621ef484b43bf8a0621ba108c21104ff1b74a9b80a2842354dc10842698d8209a2108c2fd0422185c13f8e190f164b1c42788590f66) (q (ReplayFast.packedGroup 6 0x3872117ca59045e297225ec0e929a1008601080350142142c24c44b58d8a1bec2af8866894f3a8481684672055102e2058d0508121034672440b88161034669449d8a760d9a239cb070b3a2c1222bc4570b61113e2b38ebc884f3e9c2338fa4880f1d5c0b7816d1e450f96a328505006d0ede019843a870f24cc71842d185a2399a1b2cd7713ba03bc7844335866a186c30e9016866b3f5430c8fde865f407c80784ad1e150b467ea84671fb10a6602e843a84530b1ca7341c7876e1a0a060c0c1038e11c42358e8c838f3a5c236900e834b0d9474b901f08ce40520d0d0171fbe1874811414ba7a60d9a060d01f1d2611bc806408d8b164a72037d2ef10ee1daa036c06d01821b740a58c2104b601b4060808d0a9630a449c8085010e0a649b0806f089e04c425a869b21a200920a5c06d018202342a58c290dba19a461e83871832028c204953718864354427880304e2311c61840c182960cbc060414b88e6030403680850dca213c42c87b30fa6198c2ad8c0f176a309c22793610d3604c444283348183023403680c108e61b743328427183a24b45d893610262052a060c06d0cc6199460f406d83422e2c03680c1010e021436086df109e1ecc10b84fe834301b412041378d2e1452036c0c10d8202140d086df109e21643d987d300da220c043406d85a201b404680c103421b0404286df109e1ecc0d2884d0f7a021c09b83250f52278412294131a5e2c840e38c6d1a6504de036808d0182068436080850dbe213c3d981a5109a417436e80870f52091409b850109d2272c0a5c1c70aed04de2a589b1038e13a46878bc519e901b6046854b01821b0404286df109e1ecc0d2806d19a2021c66f899719c61b0404286df10ae209c192814b0e6e0f92036c0c100da19a4694406d811a030436080850dbe213c3d981a50a9612f4043866913de27cc4b686c1010a1b7c42b8827109e203c3d987a9220e04cc09b806d24b613d439b92c5080e12ac25382290e5e1734948877b23c9100e2c581af08050f96036925a83430304046854b18d61b0404286df0342318405d92bb09ea0f9463a41a18d82030436e8085011a152c63586df109e200c3348c830aaa314410884090b1609c463a40c18dba068412d80c0835308dc2818fb08303013473340c1811a06040d081a9010a023436086df10b21f4c42787b31106198c2a583e517c603045f443e58a0616bc2ba858c865f1b7412d41a98352060404641a98dba06a40d0825b8b2e096c10841a983420234042854b0352198c6388c69018313d4227406f8176165c36993fd0b060cbc0c7811d09fa08349cb80c100de08cc0f941a9a6da1b040d493b1090210fc12286df109e1ecc331950d177d06860d082d18aa202320d0c241011a02140d0854b20ae213c40187b30dba155410880a30b1619941688bd312022f549ad8131038d0b463d49107048a04c49ab81c6834302342a582d120ae213c3d980850fe2199433194f917b20c943d49107009204c40998663131226344c7905710ae209c427880f109a1b040368cd709ea1cc42f585ed0cba1cac94887791e020682168c2d109f10e1e2aa808c85a30214046854b093a1b74274866518ae2eec62c84f507c9071e2c1818f0da60cbc27e825904ae1adc240820d01d6178c05785f1162e071c1c382d089fb4d5c24091a701d513a61e6858b268a13963c48210893b198c28c44738a96023212dd1fd061a17cc5c1849d04b50f96360832507ca50dc62f444f817652fa0d2cceb010d032e331866514d10236042808d034a2b3c6088a4f01962d542728086819702340d28a4f010e032ca9e8c28819702340d289390dba032c04681a5010a2b3c372884f105630f4126866928fa4bb461086990262182c2028e16834b023404286c10dbe213c3d981a51446113c2748a32889f02340d28a551446021436086df109a1ef442787b309fa021c53b88a5010a1b0436f8857104e21343de884f0f66543488384730436113c1228131072e1adc54988db150a01b453f850189ea1cdc3cc92c489fb22940428595010e54348838473043609140988393151240ccaa284330bfe0acc14f41a5834a021436086df109e1ecc04680872922140427e9029161914060d2859a89ff2c9c8148b9c834b02340d28086897b176468141a5897a021436086df10b21f4c42b8827109e1ecc04686dd11065434a48824509fe0df49ab8b8b034a032c67d8ca726e2334227fc0850d821b7c42787b3097a524404684ff1a06086c58644ff810a1b0436f884f0f6621643e98883109a1ef444784ff08e6086c1cb8d3a89ff2c9c3348afe897b021436086df109e1ecc0468adf097a2d74274d029010d12f60468957010a1b0436f884f0f661b7425e8c830196021ca488c6a897b023456f80850d821b7c42787b3010e086e126950c811b023410d84bd0cce28aa25ec08d04361b743318a4d0cca1274525421b8436023425e44e58dca21643e988550f36139225ec085297612f2272c30722d20924152816f25d912f625e86e5109e215442c87b30f361f4c2728b390cc62d4c5da830722d20cec0b782a489cb2b2c3358a96897b198c607421b8436023436e8b8b2962032c332849d176254f460e449d8b2e52a4108421b811a086c33184fe84370214046849d111e12e43318c41186e199435e8201299a) (ReplayFast.packedGroup 6 0x1ffc184450780e61afc28344779fb2131c35f86e30ff21fdc89e874708ee3f2c083810d02163bd473385078d0e18ba23bc6bf1fb2373c16e82df05b23f447ef8fc90a0e3bd42528f1f1f5608cc9138fd300be0a4c733810908ee19f47c7447781ae033c1fa8477006e116c843862725410a4e149861e8a0f3f247ec81031cce3f742838fab0596423a371c6bf1fb203b427584a51dea041c6ba8fca80073f647ed84c70d763bd408181050dae399c7c78fd90d7e03b434380630ff21fd489e800b000601f236bc6bf1fb203b427846bb9fb23f6c26386bf01da024c2998f6300ca078c35d46c19cce00ec0318fcb01263f6426386bf01da12942cd84eb057a1fd47e487e300f63de41c28fd08d771fa406687f50aca13ac24f84a50d751afe22e8fd901ae373c3548fdd08e211ac7338fd30216040c08483f50a563f2c77a8f8f08b614cc2938fdb0b8e07647b180650d7e0b7416f82d91fa23f7c7e483810c591afe7ec84c7012603b494280cd093e12942b286bba0ce3f5a354cfd91faa11947ee469b9fa611bc7ee4697a5363f2234ac52f088d1a1e29984468d070e147e4467da1fe3cf233dcf8f1cce111c0b792051e79199e6c786f28cc31014392465d8572090232bd483014519560388f5a8783095c12c83c08ca73ce470e828f1e85096e2cb89db04b5193e69f864f1a7e096c3318d348c9f199467444d38f12028a254c595041e084209bc809026d12560db92c287df15e467041158086045404a806909a60b7c8cd87510ef61d1c0d180a70aca127c24a42f587de12a417a87d5014d109e213864f08d21194724464f9f4611c472341219fd20482326c25d1b96108e552864d17fa108c5a5464d96522ff45cf4457805e115c1f24649864a0e5c9734647826a1aec320c7b310060cdc34d81708c7f096412b8036884f109c726422b8d4e1abc11589708c6f03dc0414633a9c211f2315c0690132132c3ef4399873223345df824916b5188610088e487b3122c1ec461ba79a1a222a0c6a5071d10ce27d8421086618ca29cc5390a8241f230cc4c30942214a1c8c45f072113463b1910f09a226dc3ad41e788e2119474d41cf839e079c0e643b7803a0eda2add1e30ab6023a301c06300d23a3a2ffcfd509a23f6a284c07121d110a615994a084870acc12142538856106c1298508841f10a4107860e8bef0f4c16a45eda67a4f4c1c445eb8d6e1ab42f882fa8a271eec01b82590a250bee36d85a905f600da129c1610b6a094c14241e783ce0c3a2dac6db0b69174e39090a28ba32efc1008a408b9b183c308805f108d16fe1df859d1959107e20f84310b5116ee04589928b272eac2c945b789ea09ca125d3b5191a101423f945e833b067444f824b168512de25b8a15049a28a22dac32d1859126e9db849a8a0316540a1887107b9050695f8140896f093c50b43d9865201ba1ccc5fb07310aae3898510843b053403640b788760a6405b414d810a05320a9c1530a0105361558597043a12dc0a683d907ae4e5c21f9065070a08cc15d927a829b12dc10a821d0dba0dec0a645358b6614d225bc2ab043a02ec2cb81cb0636318c1c29396843b090410e82ab096e085c05d8c6302423d422d9c03528a116c690e90d9000d15bea82816506620e2a155c5fb05560bf422942ab8bf60aac370884f0f66198c2e6808688a70974065441184de2fe21ffc45328dd08ee5348a7508122972117c23b045d057e196815e848717dc12141f7818607da162c2eb05890fa607f863e876719fc2b743ab83b6216a025ce89009508ae29e836a8197032c11588af23be10449a9422b81961c5c36e822b063645c462a83e30766184c7a8422b848220bc065421f875652cc38b86d30b0609f40c783ff06f20dec10f83e681970214065833904560aae155866319dd08ae065833902b1032e06585b30b6a16dc18d87210dc2213482e86bd0b622f041f485bb0cd216fc11545bb8e5a19a453394bd19a9032e2d985b50b6e1c84370884d20ba0ce42d88bc101950fa6390831b042a16ec63140cb8bbe0fa42e887f12a7a032a2e8ca892a7a340a1f4c31b0e4208541f48c630ba2307c1c98c6519ad173633186690b9a2bfa2e8c31b0e4219942df8d188b9b086c61045cb86da0e940a645b58b6a170633180868b7f453c95645bb8726453c87445b786361c8c1c98f5b0b322e922dac3390ed22f622d9c339219d0f8e1f3935907c516c60d785731e4e166435288751eb516368a0884a8afb372c6e8828f1ac50ce6a09858d2976545c19c86dd0c221abc35693570f121adc0d587550d4e15f22c6c3390b66545c36e858d06fe164a17dc16105f5166e07a88488afb05841bf857c8b271b541dc8657255516361dc84ec87d30db410a83e8841f1ab410783dc8afb1ab43a0441d86da1072121c32b048515d62e98610867352ec70c806c825f15a42ca8339006e1484097455f8b7651ba2adc10b05a9153636b87008a770abc240868c891b1adc9d185f1091914de99e94448a63523c1e883888a2b145433586691535146679f8e15051e3cda28acaa10cda2bea0afc6d502bd08f611e872701b60a121e0c7270a15057e1e0815f06d5141604286e486970d2c1b5450189b61c1a27fd21d07f617e212ac03f04a913f613b8cd689f3541495384e983ea0e2a203c38912e60f0a1c3c407070e))))) (q (q (q (ReplayFast.packedGroup 6 0x3f6435f800f1fb6131c2d3881b0ff613c2092c1051dea3f640078fdb098e000c35f80ed01a607f42e381d9024a3f440948f6303ee3f4c2d38819103e44a43c38f55040e3cf40f8844683ef12b4aa49226824b003c7ed81d91fb2171c0fe81051dea03b40fb820704120f1c7e5810b1cce111c29981251fa907de0078fdb1fb21afc2c641059fb2003c7ed84c7000603b40698107020a3f2c7c785c703b2048c0948fd1078e08243bf88170b4d04a609481d906b205942d38167103e1e1c10341239fb2003c7ed81051f1e171c08180ed1ec6111c1ef8783227a048a0f8c47b03224e8208ac0030d5e1aac3588dcf057a07c2007cfd9001e3f4c15781151cce504439c910f0cbe07da157c2af022b07dc0078fd302063bd40238fd9095a197c3ee874702290abe297800f1fa63f642958fd501ae034c06a844707a63bd42568390801f3f6400784c503ef14ac7ea41f190c63f22091ce670d7e18bc31b8ef5020e254a007c0031fb207c4295852f1faa3d8c091800f1cce424484081f6801f048c7ea80030d7e03b408581091f963e3c0ea800f05b20ab61c08fc88247059c91281670006399c0b58f3d024622d20fbd20307063de20f8cfd1019e035c06a81f71f1e128c7e582dd03e23bd40848e670076018c04980030d7e03b4295852f1faa3d8c0f0800f0eb227740b587e51d063cf44c282350246210c7eb41f79fa21afc07681d703ee399c0858fcb05ba14ac2978fd51ec6003c0b3922483ef04847ec41f19fb2040c0828e671f1e048629583091fa904560818ef501da029a001c003055a3f541888ef5055e04547e9810b0d1a01a47ec84c5095a07c47e886bf01da048482485c50a0e13aa0f8c1091f1e042c7e580930d7e3f6407682dd03ae1d3a090cfd9095a131403486bf0aca04847bc85790f563f5a090c0471fb212b40848f8f02163f2c39982dd02423f4208ac2af02123e3c0858fcb06223bd47ec82ad1faa000c07680d700a611ec0fb849f094a3f5c1fb83ef086e3de429081d31e7a04540f88fde83ef0abc0858fcb06223bd47ec82ad1faa131435f80ed03ee3eac5558f1e83ef0abc00186bf01ae034c0678dcf08f6014c296852f0a4a52241fd85bd0d6618340be9231087211242a2943103ed0abe1888ef51fb20ab47ea84c50006035c06a80cf1cce0ff47c784a31f9611dc15743919fb203b41c885078ff244cc32f4487a27a0a4a23bc49f00060c4477a8fd9094a3f5c2568e451fa50ff673383091fb10d7e7bc91831fad0c467ec8003055a3f540818e67020a3e3c184c52f029e3d8a160d10f0cbd0ab629580039fb2035c06980d51fb6131c00185c71f1e04241e9810d1cce3bd47e582ad055f1afc7ec80ed25fe0a4a156c00300423f5406980d501ae3f647ed85c71f1e0f4c77a849f094a53847eb402181a6035406b8fd91fb6171c7c783d31dea0ab47eb82af01a6035406b8fd90b8e3e3c1e98ef5021a3f2c01080d301aa035c7ec85c71f1e0f4c77a81091cce131c35f80ed155620ea156cfd90b8e3e3c0868fcb01a6035406b83d31dea042473386bf055a121c0cd42ad81aa008615c82c1057a3eac94c8fc880073f647ed84c70d7e000c7ea80211dea0ab47c78109021a399c7e5803b01663f5c25286c10b360c0c90740b38212399c01d810d1f9602cc7ec84c70d7e03b415784eb241e1fdc741874710760ae415e8696855f3f6406b849f095a4b8c7e942ad812601a47ec86bf07d202cc7ec84c70d7e0494733810b1f960b647e486d70ff21fdc8998747055a26147eb42ad9fb203b406a81f11e3e3eac94c82b9015507c624f84ad1afa0fdc7e9412583b23f6426386bf01da035c09287f9103213ac24f84a5095a3f5c7e981f12789049603981fd0d7e3f64899913d0c5e059c223816f1e7a047c32f8101916a3f4a059cfdf01663f2c0868f8f00d21afc7ec810110961fe43fa8125102e19cc15641258d7e44cc6af41019f1e024c7ec86bf07d102ce04980691fb2131c35f80ed01ae034c6e7830105be04041f487f90fee1fd47c7913d0e8e1fa403d87e3021204940f18fd11ef2399c3608f63007618bc7eb8127014e059c24f84ad02ca3f4c1af8c3b20fa210a010c0031faa3f6c0108fdb1fae0fcc0828f8f03b2041c7e580691fb2131c35f80ed01663f242ea87ac81673f5c08381031fb20354059812504ab0b2c94c41259cce3a0c12a8faa81670fcc7ec84c70d7e3d32010c1071f963f6426386bf01da008439c8743221e1ffc05984eb02020fac24f8d7d1fbd00867ec84c70d7e03b401084f081671afc7ec84c7088900860828f8f00d23f6426386bf0ff21fd48998021226e002a010c1071f96040c7338fd901ae373c16e82df1fa23f7c059849727560fac010883d0e06185c15740b3820e3f2c16c8fc905be3f7c0818e6701663f62001cfd91fb6131c00184771fae0ff40928ef50206041c7338fcb05be0b6436b8fdf1f921fe46be913d016702cc259929b1fa63a0c18841259fb63f6426381250e9a1ffc36b41259fb6000c23b8fd707fa033c1848e67021604247e58f8f05be0b647ef8fc91afa127c8448f1f21fe16247d58f3d024a08cc291430988ee3f5c7ec84c70a0e3f2c08683088a0f0ff435f82df0dae3f7c3fc8d7d227a127c30f830310750c2623b8fd7018e3f6426386bf01da141c39c8743102e) (ReplayFast.packedGroup 6 0x2c22e80411fa611ec23a8fd91cce03ec7ea8003037e06cc77a8f79007618bc39c873b0eea1d1c0539307093e3f5c45a804702223d8c0ed84d1034646047ed4041808246547334041800606fc020400ba2de002a020d24b1de9002e02f8fd30016000c2b1906f03223e3c73380f70082029403e87430ffe01fc7ec40a58016158c0c88e6700be1a6a03fc12110963f6a030c325079e441a02fc05f1faa07c47338061031a05ec7c7807f1ec501860059347023e3d8c00583b700be3f54030856320de06447c78e6700ff053c7ec4061800600046e785570d9a34449508e670c1a3f744c984691431017e005805d23e20fd412d84368017151c0054011a31a399a005cfd90016152c7ec85211fa6004428680030002296c6888e670082504439c873b0ec61f640308413082e3f5400985fb02fa14ac53085331fb6168489d8f628023000422f846d1faa0044733400b8a4212ac7e940039fb2017c7ea84c50016000c7c78167000206fc0da81c31e7a3de403f8e6705a205ac01e8f6303d2029411080a903be14bc7ed40a99cce02546e788d924be3f447e582dd12a635da052c00b00063e3c0e18dcf241901fe88f800a80cb3f544c2844b1fae09b419a405f8016059c8f1800b00063e3c02f81bf1e79017e733816b0251002e0b38dcf00163f4c03f8f63014a039c0558e6702d63cf4290805f07ea11d414c908708b617bc95088b480bf3bd40018f8f014a07b47ed80ab00fe3d8c733816b1e7a07ac7e8805f00ca03d40498dcf1fba02a40e092468157002c7e981670002082a054cfdf066a0b12052c00b1fa6017c03f8f6300063e3c0b38dcf244a399c0b58f3d014a49a418740a580be000c7c783e100fe3d8c6e7816700163f4c9128e6702d63cf401391aa80ff14cc77a80031f1e07a40b3807f240a3cf4021805f02ca00740008fd5014a3f5c79d845d01120b42052c0031f1e07a40b380010ade07a40b2802b05e20f5c2499267097a1b4c38a815280ff017c0018f8f02ce373c0138ef500163f4c02f807f1e7a010c2da80031f1e07a40b38369065614cc7ee802300023f542328f3b1fae172442180531326399c984833505e6136c8e5407f80163f4c0b3804680bf00040b3800b1fa6082c03f8f6300be01ce29982d080bf3bd4000816700163f4c1058e6700763f2c02f8fab1d0645648b68d7880bf3bd4000816700163f4c1058e6700763f2c07a805f05261cec3a3841900e6029203fcef50002059c0058fd30416399c01d8fcb01ea05ac79e805d1fba254c2388d790e761d1c8ac8419014a3eac039cfc9057245e2023c11f1169011607a8aab014d002e0b3800100161174236808f1ccd002e77a80031f1e059c6e7800b008a009ca59404580063e3c01084ad01ea2aac913400b8016399c7e58ef5090e12b43a487f910763c7c33b82b9057a3eac34b8fde80173bd402280511f563f74303800b008e11e47ea400b82ce002a023c4ad008e0fb420a82c10fad01160b3804480ab1dbc0ba40218992131c7ef86091fb5000e0b380010006399c0108f6302d2463479e404580024442010cfdd02ce000c7338fd90a6648942978fd51fa63f6c23083a10cbd003e8f18ef480170004047400383fa01cc2238533000601cc0fe8447001e13a403981fd0d2a17fc7ea800302de3cf4223811f01ee059c0008dcf0cf61b6c294942b00163bd404d80550e4e42c445a85471fa64e4402092350fca1d0c03f85350b75002e2ff800a801f01cc0fe86950bfe05bc79e844702ce06e477a800b9faa047c45a800b1fa648d43ee8747244e3f62001c3290005002e08f88b500e614cc9c8400380063bd403981fd0d2a05bc79e8447023e03dc0b3950502023de401d8fdb05ea08dc7eb400380e607f434a8fdb03b205bc79e8447023e03dc031800303ea07bc7bc85330bfe3f5404a8fd100aa026c6e781c5001608fc01b83eb05a2111489987df05ba0bac7e592471fbd002e7ea8fc922123694009913305a21112001c167065219ea000c0011dea041c7e5800f1fb600847c78fd90b8e131c35f80030ea61e1a001c0011dea048c0838fcb0206003c7ed80211f1e07647ec85c7000603b40698209040e0f1c0b38fd106b219ea000c00f1fb600847c781d91fb2171c26386bf01da024c05484eb0fee1fd43fd87470f0a082410380a702ce0004022803b00163eac73391d11f960c1405540a99fb212b47e980c71fb2035c24f84a5278a3f5a010c00f1fb6035c06980d507a6043477a8fcb020a3cf40108779015204547bc81df02ed02a6010874901a6035406b83d31dea0424733803b018e3f64076926b033602a47e98fd7093e4f12010c1051e7a034c06a80d707a63bd40848e67001e3f6c35f9133227a18bc0b58f630a663f54010898501650416084810d001e3f6c0d98f7903be254c00180d301aa035c1e98ef501260424733803b021a3f2c7ec800f1fb6131c35f836505ba0b641568fd0818f15947ec800f1fb6131c35f80ed020a3bd40928f8f021204347338fcb018e00847ea81f70a663d8c1819191055e3de2181c03b00c6024c3bc877b227a1d2c8cd861f06060292157c10d1f96042473386bf022a06cc420816b1e7907de00780211faa3f6c0f181298a663d8a063c1251f1e043408481051dea003c7ed8129018e1aec3608fd5016702cc7eb412981da)) (q (ReplayFast.packedGroup 6 0x3f74238800b1e7a00f407d807d0e721d8c89e8023001e0fd40048f8f000238a490181e31ef23f6c26e90b300420062008c00f00123e3c0008082801f1aa40048f8f00823bd47ec800f008603ec0084043800e3f5c7ea89850fca1d0c0048f8f00823bd4007800b1e7a000c5f78011a292399a007c00f00163cf47b18113000e3f5c7ea83f3099601a40048f8f013200443b287eb0e8e19d424480451fb6159c7bc81b51dea010c05380f3015a1ca47e582b904460aa4a478fc8808b3d8c00780110eca1d1c022804f009a3de2027c0091f1e002c79e809d036a182477a8fcb008603cc053404d800647aa022cfd5000e3f5c1f984cb001e00443b287eb0912196c7ef4011800e3f5c7ea8f63001e01344c2845d07e6132c008800b1e7a044c0348099000600043ad9203282a3f6c7bc8fd123863eac024804509121fb439582270d050116000809d073a001c022404d80163cf408980071fae0fcc265800300021f743f087eb210212243ad9203282a3f6c7bc8fd1013a0e74022c385271d00467b18fd5000e3f5c0058f3d0006399c01e82d100222612007cf63001e3f62008c7e10fca42043a180bf1c51003e24f80071fae00247c78001094a128477a8fd3266606d47bc800f01f641c4733400f83b6002c79e81131faa00247c780071fae003c3b291290eee18ac0d182d70ace3f6c0f683d309c23f7c16f82e51f960b247e4400f83b6002c79e80031c5100260058f3d0006003c0ec8fd901fe171c10387832252002402280a48013003c7ec85c701fe010477a80111fa60004026849f00b202f4004809b03fa001c7eb800b1e7a0fd404784390a1a165494e81c9009e3d8c44d803d0301013e0938569025e18fc214404d801e3f642e380ff000e3f5c26681d9000613bc8a08206808b00240208ef51faa0114168818527a101160038fd707e644cc2008fd8802300240208ef5001e3f642e380071fae000c03f81808013003c7ec85c7000e3f5c00180091faa00447e9807f08f2399a008c00908ea3f52004c45d002200247e94011800e3f5c1f9800f1fb2171c07f84cd094213ac3fc91330801002622e800f1fb2171c07f81d9000611ec0048f72801f3f6c2958011001e0104168804d1de9003e7ed852b1faa001c7eb800b001e3cf2008c52b1faa001c7eb800b1e7a1174007c52f130a01147b140079fb2003c7c780071fa6002c79e80110a5614bc7ea8f63098a117c91a8045a1063d52008c00f1f1e3f6407f80031fb607642e3820700221dfa007c00f1fb100860728fd91cce03ec0318001008a3f440f08b35004213046d28fc8808b0bfc249868c801f001c7e9800300221ce4a088e67032e003a008c0071fa6443c3b1865f008a3f52007c041001d001e00380111de9011629580131fb501067ec80f500163cf40218041009e3f540228fd320e248940088f8f030a3f5c7b184a51eaa49f40534045898a0112027c0f500163cf4021800308f214ac2998fdb1ec6004c08987650e8e1d7491380a702723f4c24f850d00a6487a022c4ad08be0112020cfd900163cf402180031cce492c7e9804100be12940088fd680833f640018e6724963f4c07a82d100e614ac7eb8fdb260e1d24894801380163cf400185330149001e25994e10966001c4c885b10a92147410840079faa0164259800126660fdc0058f3d0006117423d85471cce3f647ee843d007a03ec26287bb00fa002400387390ff2044488780ab00ca3d8c29781ac80230fdc05080030002024c020845d08ea11ec7ea8e670c063f647ee80fb0c5e131400487390ff2443c222844b00260cd405584db1ec614bc7ed80111f1e013c8e5404187ee002c79e8003008201cc29585331fb63d8c0f18e290eca42043a3873f0c5e399c0299071244a3e3c2a58fb921fd01067ec807b1cce01042a5922480f703d40548fd5098a002c79e804307ee000c848807d0ef61ce439d8743221e1d1c3ff8445002602ac7b1852f1fb600447c7807b1ef2077c9e180a70aca127c48540118b8e004203dc3f71faa02a407a800300163cf4021807d0e861ffc2628739221e111400980ab1ec607bc2978fdb00d2024c05080010166136c075804f809e0b5c03d8fd081673f54262800300163cf402180f500fa1ce4887844b066a3f72055c0032122420426292030eb63de47ed91af07dd01064c88ef501520fdc7ea84c50002014c0448437093e002c79e800320e206147c78f6321fe0754020874481530fdc0058f3d08ba0b4402982cd20e248942a584371dea3e3c0c2849f21fe055c7b140738a563f6c05494e108ba135c000849f09663f6477a80f5098e02ac7b1802d00e502ae049800b1e7a000c000811303c6440471482d70eca00643a390ff1f1d02a629583f709ae4c92052c9c11ec5023e24f84a5086e016477a408388f2065c047407fa822465c30c400b9b9e5064005401181de000c31780110e7e1d7c7ed405f8c5e03bc9244041a21e1d8c22280132275004607f8003007618bc39d873f0e8e1e14053930701e2127c1af400b8016155400840099fba11047338003226644f4317807d01063bd40048953132620f419a82f3009500467ec800100820044001805f1fa6504439f87851f1e03fc9258ef503723de40e982070b8e04847ed405f9f1e017c0238f6280bf002c23a8fd508f6053c73340419fb2) (q (ReplayFast.packedGroup 6 0x3c6463f841f0056441407c834a80f7154c03d8a470b822904036837f001501ee2e08a410ba61da451c40758bf601ce2e08a4080d316b40c5806c80cf537c3084065852237f202fcef31df20a3c704405b8d865032022cad115c20e5c59b4043808a1c7c021824080970cd43e3404580860114025405796722aa454b824f1595014e3e48b2b174209245ff404782f6011a027c4231b79003e25b800e809b1bcc3528388809706bc2a08246808b1624022804300961bcc3528b59056a08dc7db83ba809715e411b40458b121bcc35185ae8087010c05d942c808706a424785790142162412d80bb112e07b4240843f057645fa020c4a703ce409c2348e9c807b0ac41d3838c804309bc0004019810e1c4c33192fd1481005601e865d16f61cb467b801500321b3c35a89a70652008429b87bb00820e4c9ea836b0b9a33ec09385f10a26199466640418e5a33dc00a802119f2006401e837114e62c1c0208553194218d403c864b1d41010600a8719004233e40098c6700320ee467f86c319f619c4a0683010d21008632e8b7b00320ca43968cf7134e342c9cd941307f2008431f82c7025a0e3a01ec015138e00660098018807709942ad40198e7a00ec1228019002a1c6436587668077005438c8c25282631e498a81f9000100ae2f7825718fe17341d6863e8043005438c86908033319c67c8b07002a30943638c7900322f84192950d0f6e1ec441887bd068231b41c98cff217619bc2b08ca119f6192c3c74019984a462c63c83750001005600a801919ed005667e808519fa0ce41228015184a1ea45f0401999fa087400ac01519fe33ec39e86650d6e4ff4666401580260ca467d8cfd00e21b8442a873d1062005467c86710906142413383930db613b41bf8362802b1adc194865d16f6269ca0985ef04ae1732009c72119f61cf433286b720ca3332007ca2f1482092450f400b801e0fc400180070aa61adc22e833d0b6a00040058021002601c41b7864f0c3a00ac01d8abd00323bec7018f0521ea005488980370e7200e402d80810a8e001409a8b0e8077004c00780010aa60fc4038864f0c3a002c00386db052e3a3c1aa817e8057003c2da80030016004c1b7863f0db6423c8f64019801e001c009807100020cf42fd845d003239e487a8797106a196200cc01300e217ec22e895a802b1b6c11a849d20f9004e010800f00020cf4003845d1d2e006400a8f0b00263fd2010c00f0006002c2da86db0d6e015c393876d21ca16a4a158366802b00640038e97001e0fc4001800b00020cf42fd845d046645ec1298f0b201e00ec30f82291f221ce439d8ffb2036444c3ec82db04ea005420a849f0c6500660078003000e254c114801902c60574007800712a63a5c1f880030016000403385b50d6e11747fa809705c20d541b4854705e2009c981804b1f3a3d2480f8f0b262e05bc1f4805f20420cbc29c82528033003c00586db06aa0d9a005c00f00020cf4003809d013e024404d80a100463c2c74b8ff520363df407782e1001600647b5902303b6045c2674013a422187a005c45d001e0fc40098001003214cc005401981ba036c00783f10fde1a12009c0a10046406c04d8f0b1176129480f400f8006001c22e8231001e185c22a813f067a180c009809d013e026c05080231e163a5c7fa901b202a3df4077912509961f84899908110be3dac1ae900703ba3692009c6b7001e17bc0018231027e31fc382400f8006462c99480db0462094c307800304621abc2f64003800e185430894130856003c00c8003132615d40b0823c8007003c30885f32826001c001882102f1000e0018013001e154c19c94130c9e184435680070d6e14f401080db01ba282c342867104490086308861508561c9c2a994130c221ab435b853d0d5e0064353816106d60f441314019801e18442f986af2826001c143899302f2006418d85308033001c00786110be6504c14389930aa60dda001c0072826154c00786110be6000c14389930aaa0dea001c6150856184418683390aa6004c509872719e23514a09864f0be61a9c3568161003203a422882850a86391427085b90005006630a94130c2210ac19c85530026284c2f985eb19121c841314013801e18442f99413000e154c2c187130762264c0bc8013067e1fbc1bc82628027003c00394130c2217cc38983b113261abc0fc853f002354fc13e400f8aa60c3419c8ad4800f001c23d8614800f154c095805107e2003c003809d013e026c05080cf01b60374011811922221a140b39355269245c4009833d02ba004483991ee8023004480f901b1e163fd47be8f6b098603d417083aa8027008c050837700da406c4e88a0b090a2672003c00700a21adc393876d048d003e0038051001e1c9c3b682e3006a08cc346868902161c84980829e801f014406785552221002e50081a0800f11ec0034009a006401a003c5550256001c2da803307e201442a991e32222482c06b928905f2125c99f91e300da193c0088889160209bc61140078aa61554003816106f5001e2aa8051006600ac095855306fe0dec36d85a900e9000e2488d248003000422e80111cce003c0038fd7000611d47ec8fd301f650443a187ff16e100060048fdb00023f4c0088e67001e000c00990810e7e50447ec40098a56003a000cfd9001e04a400180111cce) (ReplayFast.packedGroup 6 0xf40098089139e027445480c1136a4a4440887b501860c2c48f893d042a1e9c468902911de0c6418983fe8187026404a803d002602244e780c1136a4a44409886914220274454841d127a31941c9821518c60902060c03d0026022450486651732266a04ec013007a02244e7891f013a2f044da40898aae0224060871d0d6a1524832897d0cca26ba060c0c1018623fc2cb8a028187026404a90b90812154c47c40c1813202549488811100a42e438e86b529f6419444684090aa6221a044c5570e3a1ad448388950a92154c4d18967026a02248328980811302640498088802700f44f289bf0a92155c03e80131132027609a92d28113139c20485170fe612ba01ec58b0abe025404c8241035e00f443c92c3256e1a946d38fb709b215fa01bcbc1011200dc2ca81cd017652ac037806d01e21812044c54b006e13ec2808521178252ac2ca85470a8a0224447806f026201b404e837d018102760568c53199232d460d8649179d022684280890206072a01bc0c30372050c2a58595111e151c0378bc1006e0c7418a82791a22152410884b900da0dd4098809d13260b1c1308235080d02760558ae1166e2c8c55e864915a100de06181b905aa050c09e809d01ea00dc85f87190a8e165410885b281872f0427d83dd0b2a15142a5806f013a151c06180f1019215142a5859509f602ec0a081cf01e9032621c80c9054e073c16a40c38a9213ec1ee806d0186108430240f5a2fa0b52079c8d3004224fa062c3770c9e22245808021184501be2ca86b90db601bc27d907d01e20a9c130406f8a96151c70c806f09f60f742ca80c5065203c427d86b901e60b5402c92ef087e10e2079c0f3018a03c402c832909f61ae497780bb087103ce27d806f018a0ca4a5586b905a64e9497786f30056431c079863d06fe489418e81a5015a03d496b81630a5e138c2e740f586ba009c70d40f38db618e429980f311bd032644e83dc818b01bc07883290db613ec35c80c501864e9406485f8818b01bc27d83dd01e20ca436d86b909fe4e92037c14326ae1b6c27d86b9018a01bc86f88ac80df01bc36d832906d64e9446f86b90a3e0f5437940c586524e9403786b9006a17d428f86f3018a237c36d832901e9031619493a50bea00d4062406fa6ae03c419486db09f61ae40b0806f00ba0fec21c803701934cc48c3406f82c24d5c07894ab065213ec35c81430a6614bc06480f900de42fc39284b101be09fc13540f986521b6c35c80f90176126a07cc16101e213ec35c82d3205e0f6415994ee8193050c2ca816101e20ca436d84fb0d720324109857b0b0e53bc0dc933105a503d606280f387aa0daa078c5470b2a52ac108407382c20cb401886db00e62e4a077d2ab2a6e1c4c99e86d506520ee4a72852f06d503b62f786d080cb01c4372405f80be01946fd82971ddd019614e806480a30b54028917e81d3177ca7c90b681bb184c075870905e21a3a06bc0d701ba3e3414d8f9281bb0a441468f9481af3e247c382951f15035638880cf862a1a0434540c7881a42b205fc9db046e162c3b04025a83a04c40128245284102f635b87131e4d02e6126833b032a04dc3dc40ad94be02b4059c663005102b6332825b14ad02ae0558a1f0cc6288a055cb8b00f701ec38c86b720ca02b203dc0ab00f652dc513407b8dea02ac43d807a815702ac056ca1b0cca288a055ca25180a289c963885510621af42b19483084a288404291fd000e11f42ed8a23088219c431140a98f3e441a015c02b0cf1029e1968754814b17bc35b87bb00ce15341f2832908ad02867e783b2811b0234572866515dd023612d80290cc62bba041c0710dc100a60a4808d189e020c65d8cb90d6a2f243909469217e02846568ca31022203c27a8805104600a40b8837314b9020e0468c4f0e420efc65c80850dc2213c40790bf1946028435280a50b32020c5d28cb2814b213482e83bf21a642941c989a51959028639090bf19463c9c19980a1195a168c64b40a1a832020c659408d811a0f14050806d1975028686b8c970e320efc0468c15072e32e4a3490bf0a9e32b46518cb3090a31948a8946a811b02840468c4e8143172c78c8bc914ba32ec135953d1732328a046c08d011f435c135408d877e32ec35e80710dbe0234427884d0726203c82e93d5033e023c38f8cb319720efc1358043195a16fc2b6865b2559023e046839327aa067c1df86bd00e21b7c427880f04d6023c0219229196632b46528ca280530efc18d933f1e4e00a40fe88931959023e047808d0291023e1c983bf065201c435e86df10b21f4c0a48389071606ac2c882b31972199464b80bb20ea12fc0f9884301722202046c3bf0caa020c65984b928320474450826a8107166496685be81030b1c348407f8e261e240af851080fb2f5c12d85c117e101ee10780a280eb1ecc10d407386fe052a015c0430361006600c807500f601cc2e08a41171600aa03ac07b00e901ce051807280eb01d452094ab014500ae0438019149201f4015807e8033021c00c807f8cca28e203ec073010e01f451e8719011901f651f8553146e1c6451d859d16ee28e43318a4127360ed430a861b04ca071a015c7190d9a198c52086eb14761adc00c8a49147e21fc2028043147a1674138880120ba550c52185ef2826542c348866f0df21bfc3628393146a)))) (q (q (ReplayFast.packedGroup 6 0x20044068081084e08042168ae3194a2b5a040cb210cca2be2022cf7704e210b4559404180062e2c02280410119011628c804103f602b409a807c8067000c019402d800e000c037825b158d002630a85ef0be20b549f5805928b61c9a003c7bb000e4be414394b30149001e70c806d01261eec00394130006184430a86ad0d5e1a9c2f8802d062a030c019854310da13e42ab81870c9e264c02280088067186c38c80a2805b0b3c16a93eb056201642a1886d06b5001e04980c126d6001c072802d00660332016d36b04b23864049863f03561f0a003c0931c3203049b580a5048a08dc067808105961bbc38c80d3000e183425f80c4800f386403683770c1e00b48fe800712a62b52016c377000201b432793eb1402012c05a9053005a254a069c03309a5033e9b580931c32101c19880cd8f122bcc4ed80a2818309643dd8e190d6e0c5416384070d621aac357860f017a106c1fa854310da0e34a828557014502f620386af0d561c0414f80d9078502d65688abd15c23f8c59b40a78d5e54fc35680a30f1206ac0534093817a3864077806d1716063c2c1809312564124a5982aa812703bc70c81f92132160c0c780930f760a0c9d4864f01e60aaa015c043005608dc9db86d30b55004e2c5825b0025009e19486b7004e100c9d14027819e096401380b505a5009e06782590672007400f80c109161adc06480cd01de02d42a782d5002a0c044ed86110e320ec43c48615118e030c06980d527aa009c61c40d58d5a0e140db822b0a5e07ea069c015143a2c4423988b8819f034c24580cf0e4e0ca40d5838f019a1c640408553158d034e24580cf0e4e17c42f980c10dba178c03940cf8652122c35b87bb108d030606082592825030619480c10bde122c35b83e4819b334c3328d0c81930324635866504b6315a064cc690cc631aa062c06d0189030e83585590c29030612b8242800b001491040bf800a0332057c00507d10286002836081330014778407f800a440200bc005002d01461c983e2804317842a787110d9217ec2c1936d01aa0084106818f01ba12040578051021d008637a85fb26da223c2c1802101a609f403f40218dea008422e803b0bf64db438886c901ba1204057810f043201fa04bc21b160901fe04186c90e22198c03f4077833a031a010c08300ee00840be8553012b346c3318d2080ff025404340218e262e2ca8b802119623134657807f0cca48a464a407f99562f1c3648713193e191c2ab80ac80432e2c03f80210481025668a8c7519ea191c53f407f8232238a010c0ed0e2601fc98a80210d9249ba010c64f16320ddc0108c3281271c4c067407f8f76160c38983b100fd01de05f951700ee024c4e28663139501de0428077029a2c4c617949d17d20c9442787b328a60bf45c440938e2e024c1d780a123bd024e36e83bc8107020c68e825b19b61994691407584de192c03a824d05410246100813501121dbc5fb4089826a1902041c6631a4501a6042842280cf2a4403386631515019e033825b14dd019e3328a90800b019c00280690cd22652034c66300cd00160338663000a01a41e2806d011219744758083000a0214372884f101e025404c929100862722044c091109e0222048c80f0b1e025404c80431392254494886b9135d020e03789ae80cf02440338095018228340348005078a01b4041884f101e27cc04c8b8b0086277c96a89c88123001403483c500da019c04a80c1141a020c4278329101e27cc35b80850122026419c8b8b13be4b544e481af27e20f341238f7d06a20f02033c005010a019ca3d883880cf0304061851b0192019c332898c80cf001403483c500da1b6404280990126025c35b85ef28260a04194806709363fdc12a8f1480cf17bc033939b28261adc0028069078a01b436c80850122026404b832907f6142c33c82331fed03260028069078a01b406080c30a3603244fd80f1109e020a078c0950132203c02189c325224b544d484b913ad032600286dd0cad030e04c8097288e27ec332825b133d03060028069078a02fe077806c813b1b74077821e80d3022405f9517013a1c840028091012a026404980970086162c0d792c31ad615cc3528da71b4613644d2928100d20b2c62a409d909e203c0028095013203045e080c3029a02744e140c38e42026404992e52a060e9412f82290b660f9c0158d7b092903064078721000a025404c80c10cc627240659291245226ba060c721012a02644e19291217e26a205fc0bf171625343318954817f2554331894d0112213c407800500da1b7404880950132090419484a904b6251419c929104b212344a340898a0a00160028a090cc627dc12d86651335004e1e684e4800b004c2a78004807b04d432440058482435c2ab9469171e00f404980bf000a026404b8efd072a0e140618089249a3bb406480c11e25032604c80931e22171c4c3866513bd022601e809301320e5404b8efd070a3c340d394690122170c78989db090202240db8eff1dda0f1c4a3859d1295030e1ca86b50132024c38894270de606dc77680c18182223433288a28183026404981690a5e3b9a05fc03d017e0e540dd89da813b4a444d4403d807a1c6405d80950132025c05f8f7b05921a42044c99f0cca283201ec1bd13b5004e009854f1412004c3318b8b13ed004e04880950132) (q (ReplayFast.packedGroup 6 0x46c0899442800b0e5c3d9950d220e0014098813303fa00f41e482c3145a4b8453280458cca29fa01ec20303fe0c943e787cb0fa21f0482e88270686425ca4f8c1305d201fa002d10702665434024824511220e5c362832510d610bc1e585a1045a1f3c3e08343000a13dc1d486010bce29eca098a7c80730e5c32490c9026a1f343d98007012e33ca01ac3971376005453c9491026a1ec43d9806120ba1f34a4f93af07920f2c17481d909aa03f405f402396a22de4516803d170d003e019800f006a001c011801116261c645c48037118e33cc0488a7a8047008c0084035970e000c68940258aa60042007c0010022001c15c871920ca003a008c039006a01b4000828b000200c401283292832198c008802b191900960008247006e0004a0c8003006a019442788030f6620ac03880451a320ca4043802b19ea198401240458006496a01cc039008308e401fc001066500e6a8b8001006a00e419984528073000415c83330022346201ac007012900ce000941880630004123402f80024192016c40d001100a60038c70804f001c61740238aa6002200fc24d018d00760038be8802319945b5800319ad003e27e82770cd62daa006c00111b60902000c183001a1a7c00780010d4214cc31d400f801a004400780010d3e1a941b383d126dd00360088267067a003c1e283010d6a00741e883db06da0d4c00f8de71b6e36740eb802300ce02ac0a88065225221543c1879b001a0a8a011c6f10dda05b40b48d63248a199a00fc011003a0d4c007836d07b61adc35a807100ce047412e84231b52364c0b681691aa249146c3401d8022378c038811d0d6e1ad412e804e80231adc08e825d0d6a00446f180691b79004608e800f063e4ef418b86a100022e9c075801103a209f435b825d0de21bb435a83d107b60dec0b385510aaa002400e80851b9636746db8de700ae014c40e80e10b0a0e6c1a386671ac6044c07b807e803b1adc08e825d0d6a108c00e8dc7001211c42c28d50801f003c08e88fd0d6a0ddc35b825d1b7a108c1cc8057002e17f402983971bad003e47e869f0d4a1ad400782f105de5462007c11d216a54b48718dab001e155400f952d21c6064c37b401f80121adc35c8ddf1aae11b42338dd91bb610d41fa80b6801f1adc12e86f10d6a0dfc5a289e31b5e0e64017800e803b1adc35a864c80031adc08e8001013e026c011934b005a372c6ea8d81002e0afc2b888ed11e6239c3388df48003000408586f10dda009c00e801f1b561304178804c803f0bb40188ef6803b00040858027023a1bb40c2908b22ea007c00e8321056e4b940b240278002042c08e910504fa039c3768c8880231ad40ad816306f61eba000c02700520004008403189be1df2008c6b5023a1bc435b825d13c62d141bf8423001e0e64008810d1b5e00be0b682011b322074297944e80231a7c352930106c601b2000c6a5063e004435a80290d6e047412e8317004e1bc434f86a50d720004017864f00ce108c6a88db91b7a018c99383d11b520dac6df816f02c20b9c6c38047216214bc2998dc1097e37246e1840b015e18746f9402f823a009c01480010d6e09740388dcb023a009c01480010d6e014c0388d6300e20cf40138dd1078a0a3c0178f75167e07941738fc10f261f141cf402f8cde1df2000c6b50d6e097435c837b1aae36f4000842300ae003c147814d161209a455b4029804e047435b86b502ce00a41e28317063e4ef413e825d0aaa037c6b1857d1b9600fc21180531bc64c9c6db844d040900a601486b70d6a2c2c2aa80de805b047435b86b500464d2c9208dca805304743528027223a0bc45c6836d22e61adc12e815d067a059c35b86b50aaa064c06f8dd11ac6363c6e58d811b3a044c0354027823a009c99a82ef0d6e1ae41448285003e00c401a80290aaa05140168d511aae003c1a993271a960c8c6a7402d8aaa04740178071005900be08e86b70d6a108c03389e31b7a361c0b7816b07b60d4c6c8402d85de1adc6f18dcb06a64c9c1c3800e80531adc37686b50d72002406f843b1bda358c30d84631be1009e373810b003e022c2aa908a80130024003808e801300bc0148027005a00a400480a2805f00b40c480e30cc608740438065109e200c3d9882b010a02ec0198ca726c200bca5f403380de0872017c50f004900b60178b8b005200b43358b66805f0904016ccc5000602ca013c0ef0145006e00b8d050e221ad468186f30cca165c66740178012005c1dc90e109d9005e04e86dd06fe164a005c5e90bce3dbc00b4009813a01b2003d4bb00071eec70c8b8b0d6e024c004800700061aac35783290662183c1ba8789086626b42b140038f761adc70c80930006002405285ed1f6e001c29d84dd09c2542c1bf804b0146193c005806c8013027c00d802f01b6122c05e40078aae024c2bb400381261eec70c86b7000e122c19486db0b9a1ab42f885ef0bda000c12c863f05f6516c0b0836b0012155c053400980e60f542a9861a80071eec35b80070652122c2e685ef0bda17c43568b8b00de1b6c11b80931c320ae40018615080a002418e8315018600b401c805908620174013803325ba4cbc2a18c770442051c4e3834f27aa067c02080450f22017c0fd81d700fa1e0409a8f770ca6202c3b98173052e0a7479a404581862e2c046807b008a) (ReplayFast.packedGroup 6 0x64026807900b217040038bf9000a2434019852708b201f4058807f0042008c33787a511c21e442eb802a80ff001401c82650d1a18c406b402180b217045fc80051c9e0ca4010405980ee001c01f804b00b2185c2e0800d17fe1b0c02b8091006e2ed403f8397010102462e0800d17fe02c4045c27b00f50206a4f84b510ce1a641d140678b3a2db202cc0070b820242023c04700b10196050868880af0284a794045867a010a011c02300cd00460088066808702bc03340398b0a019a01bc0a300cd00d61a68066800b019c0cc80330166001499380810d2100a623e8038800b019c0cc803301160ca400680a5010200bc05380b3000e01942ca8005036e00dc9ea838f008a00d417b85b31b0600fc014400f833e16dc0074037814e00da01cc0430071013e0348434807300e402740238692008a01cc03900ad013e753903d009e40c2020c00d00bd00f604e802d0082025a009c03d002502ce01e8344816300f42e840af807a07e2056c03d0731029e01e924c8003157400040a5807a52c2051c3710001028638c8000813f00f456d409d807a032204dc03d18b5026601e8c60812f00f462e4095807a31ea049c03d14a5024601e8bbe811f00f463e408d807a303a045c03d06e9021e01e8b5a810b00f46434083807a3242040c6e9000101fe2088bb480f7000400289da80f300f41ba806680ef00cc03e406b8aae0002033d16f0001017e000805f13b501964ed800080bf165c581866900bd01860018b6c80bf001c595405d800e2c2202cc02d0171014686b8000807f154c0004039807200fc758404380b20144021805f1d45016602c8eab00c23ad202bd04700ba3b02014c05700ca00a4035803900ce38ea035d0370ace3e02014c051008600a2032c06500a2010c75440659d7e00e481d405780ca034402b806a80b3015c02c903480eb000469490d70cca337202ac13501120152039c04d054901c619380a080df09bc25a406d808209c2035cf85209e159c8254069a956000201bc1ed006d019e75c85671d7d000601980010481007600e823a80cb3b0c2278e3c80c7018c7d18fa7009e3922031c06300b2017c72640639c8e01447d240178db6005a004c4430011018622f800880bf1194004405d88c6002202cc4670011015e236800880a311c4004404f88d20022026c0790011012e3258008808f1944004404388d6002201fc461001100e62378008806f15942e140358aca1262002c58b0009009628180048037006c683401d8bf608ba009c00718b9003600680130e261a2433f8691031e1202009c09326d9000e27380088003000c00986630001004e0188037003a001400980430095004e00e80050072004c021804e803b00740128033007e011c003804d0496013a000c0010069013e0008604809b00043d1404b800233b2023c0011a1900fe0008d308073000450540258002351200fc6430011007601980010482024c01c401786520072000c0170002000c1204017971600060198017004a090401f8001008e01b400f87210636162c002815900da021436e805128ad011e00b8241007e00040328329109a41740258047000a4fc42c581af072627ac95b404b804a0562023c851004a167492990a5006e340c2428cce807f09040748001807e01b41948000804b009401b8216804b08740198025002e011c025804d0cc619a457f8c61010e019442c87d3288204c41ab404d8cc648ca025c025000a19a43318065002e17ec19480e919de16748528cd0808f00940658663008e19a40128cd0808f091410b802500e201944278047081e198c2e093f9026a172c53640478cc62ad40434025842e08741948025000101160f584930bed01062048008806b00d4642803d806653a201ac035007302c430240359a7a00cc01e8d2b006a090401c83cb0f9a1f2c302880f20ba010c64686fd000a11fc349403983fa00f41e286050072225a01ec7a3072e30fc19486050003000464640399a5632142cb819f035e06ac01a8005007a0f241808039173e02ec21f84bf01ea210c25d403d8f9a1f2c407905d299e15aa01cd54d190900d62e28599259a0552015c00704b900a671b85671d49009e9f8800480030004015402580021cd2011c0010c790086000862c803f0004961401d80021aca008c34912f1003e0d78005800e00442ab800f000a31c4002800f15ae00140078a51004a002403c801d181a00445de837500ea39ac639400f803e009400480110a92003c00e8007008233cc0138be9064a04d42049526801f001c007801f0cd229ea00fc0010042004438e9065199600440038cd7004a2f54004855714ca007c57b401d80223c640028025177a002456b800f14a20074010c54900210076064801f00510016002801d0b820016002800f8aae0042002c0330cba00840118039007a00dc0028035001e30ba01ac0450022154c0048035007a00dc00f866921ae332a022c00100221c64334906515ed00f60118b89006a00442a98549001201dc5bc40398a9e0042011c01100461c6c2d240238bf6003c01080110072152401140398bf6008401c8037000900e600780268043001c0088083004200e42c0949a807300440418021000e346201ac011008a435c5324005864a0e5c01a803914e200143df87cd10ca0d0c84b83c907964ebc16d859f0132))) (q (ReplayFast.packedGroup 5 0x92c535400380f6001409a800f00060004023808900be208c0198621163d003e0358005000600045438b25009a015410080331a4d002e0348d08801301a46804003814200bc01f8033001600240088003001d0046331808e8013002404d8665011d00260058009001f198c04c400980160034034809d005a01ec034809d0cca019c041400180120004003800b807e0284034809d001a01ec0428033005e025404b803d0006019a000c0070066003c01b80050016002400086c300ae007c03480a100f6309c61b859d0df22194401802f183e00fc036400180d2002400d800f006e0014000800d00f631040548325026201a4363801b09ea34ec2f2869d26f60564409813a801f01a4002800b0012003400380110066004c00d8d2d0402003c02a401380d21b0c02b8013002a080404540138112208c03a862100f50046003800d000200245468033007e01a45408a7500f6092c2ce8a69003a0182007c03f0099002e0008009000a0064020800700162b2c01b80ab000e027c03d8089104600cc3108b1c8017001c460809f00ae0ae4a4f8fe310ca1ecc8838049026601ec00584f5001d00060348009000a00440208043006e00340038ba1151a006c0428053026a0c1c19d87b70f661e6c3e694af1a5a00040258072802300440508007005e1452008c0070142004c004801116a619b40178c1e802300140088023026a0082011c0a1006e0024517802f0cda29a2010c023000a00240088037004a0e4c01080a1000a0024124802f16de19945ce402580ae1b0c02d86fb060e21944338a2f0f6620a409a833706761a6414d94728047004c00880570d86002400280230726001c056808d006e024c09a8b948047001c0048005015a0044009808d006e024c09a802186761ee4404935b004d004e02b8009000a0c941378949000e021c028866d0025007e192839700dd0066034800900b90046028806916d10026034800900a2198c2ec4009814200bc0218005001204d401b86690cc629b2004c005001200fc32285dd005a0652004c005002202ac006805f008a00fc09a80570d86177400f802d1eee201c400882d1062417430586230c4a0944004952700e21bea008c045006e198c567400f80ae0ea44744005806600140038ab7001e19ac54a400f80d20014558803f00fa003402f8007156e00b403d824b0b3a2db40018aae800b00fc03b801900d6170400380050162003c031803904ca035a007c0590b82001c5fc806b0032003c0588079002200345ff8629006a0e2c00b819f09e609cc012400f80d2001c2e080b100b22fe403c8011001a2ffc5f18639006a003c1c5401980d6) (q (ReplayFast.packedGroup 1 0x1c018805100d6013c000803b00f2019401486270a4e005a000c00100060024331800a80070034000806b001e000c547866b006628c4541807b0cd2) (ReplayFast.packedGroup 0 0x7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37225 : (runProg 6 (evenMask 217) (s37225,get4 s37225 0) p37225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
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
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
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
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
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
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h78 h84 h90 h93 h104 h107 h108 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37225 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,(R (R Z7725 u104 104) u116 116),(R u1 Z3 1)⟩,⟨Z777,Z4702,Z777,Z777⟩,⟨(R u65 Z1703 65),(R (R Z5408 u90 90) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u54 Z2567 54),Z6720,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z165,Z3990,Z165,Z165⟩,⟨Z961,Z4883,Z961,Z961⟩,⟨Z1873,Z5638,Z1873,Z1873⟩,⟨(R u120 Z2860 120),Z6826,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4272 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,(R Z5146 u84 84),Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z5774,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3246,(R Z6992 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u108 Z579 108),Z4523,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u93 Z1484 93),(R Z5273 u117 117),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2346 u125 125),(R Z6094 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3470,(R Z7372 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3758,(R (R Z7766 u28 28) u116 116),(R u65 Z23 65)⟩,⟨Z809,(R Z4763 u84 84),Z809,Z809⟩,⟨Z1746,(R Z5460 u117 117),Z1746,Z1746⟩,⟨Z2632,Z6751,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4034 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z994 u28 28),(R Z5067 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1925,Z5665,Z1925,Z1925⟩,⟨(R u121 Z2951 121),(R Z6854 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4308 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u84 84),(R (R Z5174 u84 84) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 Z2177 108),(R Z5833 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7050,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4558,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1578,Z5302,Z1578,Z1578⟩,⟨Z2411,Z6242,Z2411,Z2411⟩,⟨Z3521,(R Z7463 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R Z7821 u116 116),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),(R Z4793 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,Z5498,Z1765,Z1765⟩,⟨Z2668,Z6780,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z305 7),(R Z4165 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,(R Z5090 u84 84),Z1088,Z1088⟩,⟨Z1977,Z5700,Z1977,Z1977⟩,⟨(R u57 Z3022 57),(R (R Z6876 u104 104) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z479 78),Z4366,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1363 u28 28),(R Z5198 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2234 107),(R Z5865 u117 117),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3357,Z7104,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z691 78),Z4626,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1598,(R Z5347 u90 90),Z1598,Z1598⟩,⟨(R u107 Z2446 107),Z6370,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3575,(R Z7550 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨(R (R Z914 u84 84) u90 90),Z4848,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1821,(R Z5604 u117 117),Z1821,Z1821⟩,⟨(R Z2745 u61 61),Z6805,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4230,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R Z5125 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z5737,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6898,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),Z4474,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1388,Z5247,Z1388,Z1388⟩,⟨(R u108 Z2288 108),Z6018,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3417,(R Z7200 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z722 7),(R Z4660 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1652,(R Z5375 u90 90),Z1652,Z1652⟩,⟨(R u57 Z2515 57),(R Z6558 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3647,Z7605,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3713,(R Z7741 u28 28),(R u1 Z7 1)⟩,⟨(R Z782 u14 14),(R Z4715 u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1723,(R (R Z5414 u90 90) u117 117),Z1723,Z1723⟩,⟨(R u54 Z2579 54),(R Z6729 u116 116),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z189,Z4004,Z189,Z189⟩,⟨(R Z968 u84 84),(R Z4890 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1894,(R Z5643 u117 117),Z1894,Z1894⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R Z6837 u116 116),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4286 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1203,(R Z5151 u84 84),Z1203,Z1203⟩,⟨(R u121 Z2126 121),(R Z5779 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3259 u125 125),(R (R Z6996 u28 28) u104 104),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z583,Z4529,Z583,Z583⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5286,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u126 Z2382 126),Z6118,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3489,Z7400,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,Z7779,(R u65 Z27 65)⟩,⟨(R u1 Z821 1),(R Z4768 u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1752,(R Z5469 u117 117),Z1752,Z1752⟩,⟨Z2652,Z6757,Z2652,Z2652⟩⟩,⟨⟨Z270,Z4043,Z270,Z270⟩,⟨Z1030,(R (R Z5073 u84 84) u90 90),Z1030,Z1030⟩,⟨Z1931,Z5671,Z1931,Z1931⟩,⟨(R u121 Z2956 121),Z6860,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4322,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5181 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5839 u117 117),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3319,Z7071,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z629 78),Z4567,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u93 Z1582 93),(R Z5308 u117 117),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2426 u43 43),Z6294,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3546,Z7490,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3840,(R Z7830 u116 116),(R u1 Z43 1)⟩,⟨Z875,(R Z4798 u90 90),Z875,Z875⟩,⟨(R Z1789 u43 43),(R Z5504 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2675,(R Z6788 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z315 7),(R Z4170 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1105,(R Z5095 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1987 7),Z5707,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3045 121),Z6885,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z496,Z4442,Z496,Z496⟩,⟨Z1369,(R (R Z5204 u90 90) u117 117),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5958,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3375,(R (R Z7135 u28 28) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4635 u117 117),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5357 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6390,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3613,(R Z7568 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3885,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z919,Z4853,Z919,Z919⟩,⟨Z1828,Z5611,Z1828,Z1828⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6810,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4237 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R Z5130 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2048,Z5745,Z2048,Z2048⟩,⟨(R u108 Z3116 108),Z6926,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z547,Z4486,Z547,Z547⟩,⟨Z1392,Z5258,Z1392,Z1392⟩,⟨(R (R Z2316 u46 46) u61 61),Z6034,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3427,(R Z7250 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z736 71),Z4670,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1658 u94 94),(R Z5391 u90 90),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2522 57),Z6602,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3661,(R Z7616 u116 116),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,(R (R Z7749 u28 28) u104 104),(R u1 Z15 1)⟩,⟨(R u78 Z788 78),Z4731,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1732,(R Z5439 u117 117),Z1732,Z1732⟩,⟨(R (R Z2608 u116 116) u118 118),Z6735,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z194,Z4017,Z194,Z194⟩,⟨Z974,(R Z4899 u117 117),Z974,Z974⟩,⟨Z1902,(R Z5649 u117 117),Z1902,Z1902⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R Z6842 u28 28),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z387,(R Z4295 u90 90),Z387,Z387⟩,⟨(R Z1208 u56 56),(R Z5156 u84 84),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5788,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3291 126),(R Z7022 u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u108 Z587 108),Z4535,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5291,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6174,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3501,(R Z7418 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R Z7798 u104 104),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z4779,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,(R Z5484 u117 117),Z1757,Z1757⟩,⟨Z2658,(R Z6762 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u78 Z288 78),(R Z4130 u84 84),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u93 Z1051 93),(R (R Z5078 u84 84) u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1955,Z5685,Z1955,Z1955⟩,⟨(R u121 Z2963 121),(R Z6864 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,Z4338,Z440,Z440⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5186 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z5848 u117 117),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3325,Z7079,Z3325,Z3325⟩⟩,⟨⟨(R u93 Z637 93),(R Z4576 u117 117),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1588,(R Z5316 u90 90),Z1588,Z1588⟩,⟨Z2430,Z6314,Z2430,Z2430⟩,⟨Z3563,(R Z7499 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3860,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z884,Z4830,Z884,Z884⟩,⟨(R u107 Z1796 107),(R Z5594 u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2682,Z6793,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z319 71),(R Z4183 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5100 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),(R Z5713 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3055 121),Z6889,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4451,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1374,Z5214,Z1374,Z1374⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5974,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3384,(R Z7153 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z705,Z4644,Z705,Z705⟩,⟨Z1637,(R Z5362 u90 90),Z1637,Z1637⟩,⟨(R u108 Z2486 108),(R Z6442 u116 116),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3618,(R Z7588 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3931,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z930,Z4860,Z930,Z930⟩,⟨Z1837,Z5626,Z1837,Z1837⟩,⟨Z2836,Z6815,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z336 7),Z4248,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R Z5136 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2055 u56 56),Z5752,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3205 126),(R Z6954 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4495,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1430,Z5263,Z1430,Z1430⟩,⟨Z2322,Z6050,Z2322,Z2322⟩,⟨Z3437,Z7275,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z745 71),(R Z4678 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1669 1),(R Z5397 u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2541 121),(R Z6646 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3672,(R Z7630 u116 116),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3753,(R (R Z7754 u28 28) u104 104),(R u65 Z19 65)⟩,⟨(R u78 Z798 78),(R Z4756 u84 84),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1739,(R Z5450 u117 117),Z1739,Z1739⟩,⟨Z2619,(R Z6743 u104 104),Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4023,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z982,(R Z5060 u84 84),Z982,Z982⟩,⟨(R Z1921 u117 117),Z5658,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2946 57),(R Z6847 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4299 u90 90) u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1222,(R Z5170 u84 84),Z1222,Z1222⟩,⟨(R u108 Z2164 108),(R Z5824 u117 117),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7038,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u108 Z591 108),Z4546,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1562,Z5296,Z1562,Z1562⟩,⟨Z2401,(R Z6194 u28 28),Z2401,Z2401⟩,⟨Z3509,(R (R Z7448 u28 28) u104 104),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z35,Z3805,(R Z7806 u116 116),Z35⟩,⟨(R u65 Z849 65),(R Z4788 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,(R Z5490 u117 117),Z1761,Z1761⟩,⟨(R Z2662 u116 116),Z6772,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z292,(R Z4144 u84 84),Z292,Z292⟩,⟨Z1076,(R (R Z5083 u84 84) u90 90),Z1076,Z1076⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5694 u117 117),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6869 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4356 u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5193 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u107 Z2228 107),(R Z5858 u117 117),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3351,(R Z7093 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z683 78),Z4586,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u93 Z1592 93),(R Z5326 u90 90),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u107 Z2438 107),Z6350,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3569,(R Z7524 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,Z4839,Z909,Z909⟩,⟨(R u107 Z1808 107),Z5600,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2692 u56 56),Z6799,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4206,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R Z5120 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),(R Z5728 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),Z6893,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z525,Z4462,Z525,Z525⟩,⟨Z1379,Z5239,Z1379,Z1379⟩,⟨(R u108 Z2279 108),Z5994,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3390,(R (R Z7165 u104 104) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),Z4654,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1642,(R Z5367 u90 90),Z1642,Z1642⟩,⟨(R Z2504 u104 104),(R Z6538 u28 28),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3633,(R (R Z7592 u28 28) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z161,(R Z3979 u84 84),Z161,Z161⟩,⟨Z941,Z4876,Z941,Z941⟩,⟨(R u108 Z1853 108),Z5631,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u120 Z2856 120),(R Z6819 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4267 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R Z5141 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2093 57),Z5769,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6969 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z575,Z4508,Z575,Z575⟩,⟨(R Z1443 u90 90),Z5269,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2336,Z6074,Z2336,Z2336⟩,⟨Z3445,(R Z7322 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z751 71),Z4688,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R Z5403 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u117 117),Z6714,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3691,(R Z7688 u28 28),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R Z7734 u28 28),(R u1 Z4 1)⟩,⟨Z778,Z4703,Z778,Z778⟩,⟨(R u65 Z1704 65),(R Z5410 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2572 54),(R Z6721 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨Z166,Z3998,Z166,Z166⟩,⟨(R Z964 u84 84),Z4884,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1876,(R Z5639 u117 117),Z1876,Z1876⟩,⟨Z2868,(R Z6829 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z361 71),(R Z4274 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1183,(R Z5147 u84 84),Z1183,Z1183⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5775 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3255,(R Z6993 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z580,Z4524,Z580,Z580⟩,⟨(R u93 Z1485 93),Z5275,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2347 u125 125),Z6098,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3471,(R Z7375 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3759,(R (R Z7768 u28 28) u116 116),(R u65 Z24 65)⟩,⟨Z811,(R (R Z4764 u84 84) u117 117),Z811,Z811⟩,⟨Z1749,Z5462,Z1749,Z1749⟩,⟨Z2634,Z6752,Z2634,Z2634⟩⟩,⟨⟨Z247,(R Z4035 u117 117),Z247,Z247⟩,⟨(R Z995 u28 28),(R (R Z5069 u84 84) u117 117),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u54 Z1927 54),Z5666,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2952 121),Z6856,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4310 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5176 u84 84),Z1235,Z1235⟩,⟨Z2187,(R Z5834 u117 117),Z2187,Z2187⟩,⟨(R u126 Z3306 126),(R Z7051 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z625 u29 29),Z4559,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1579 u29 29),(R Z5303 u117 117),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2415,Z6246,Z2415,Z2415⟩,⟨Z3524,(R Z7469 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,Z7822,(R u1 Z40 1)⟩,⟨Z859,(R Z4794 u90 90),Z859,Z859⟩,⟨Z1768,(R Z5499 u117 117),Z1768,Z1768⟩,⟨Z2669,Z6782,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z309 7),(R Z4166 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u54 Z1089 54),(R Z5091 u84 84),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1981 7),Z5701,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3029 57),(R Z6881 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z484 78),Z4422,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1364 u28 28),(R Z5200 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2241 107),Z5868,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3359,(R Z7105 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z693 78),Z4627,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1604,(R (R Z5348 u90 90) u117 117),Z1604,Z1604⟩,⟨Z2451,Z6374,Z2451,Z2451⟩,⟨Z3606,(R (R Z7559 u104 104) u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z915 u90 90),Z4849,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1822,Z5606,Z1822,Z1822⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6806,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4232,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R Z5126 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2024 u104 104),(R Z5739 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6899 u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),Z4476,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1389,Z5252,Z1389,Z1389⟩,⟨(R u108 Z2294 108),(R Z6022 u116 116),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3422,(R Z7217 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),Z4666,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1654 u94 94),(R Z5376 u90 90),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2516 57),(R (R Z6562 u28 28) u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3649,(R Z7607 u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,(R Z7742 u28 28),(R u1 Z12 1)⟩,⟨Z783,(R Z4716 u117 117),Z783,Z783⟩,⟨Z1724,Z5433,Z1724,Z1724⟩,⟨(R Z2584 u58 58),Z6731,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R Z190 u84 84),Z4006,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z969,Z4892,Z969,Z969⟩,⟨Z1897,Z5645,Z1897,Z1897⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6839 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4290 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1205 u56 56),(R Z5152 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2128 121),Z5782,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3260 u125 125),(R (R Z6999 u28 28) u116 116),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z584,Z4530,Z584,Z584⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5287,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6122,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3495,(R Z7409 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,(R Z7780 u116 116),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),Z4769,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1754,Z5471,Z1754,Z1754⟩,⟨Z2655,Z6758,Z2655,Z2655⟩⟩,⟨⟨(R Z271 u14 14),Z4046,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1044 u29 29),(R (R Z5075 u84 84) u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u54 Z1936 54),Z5680,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u121 Z2957 121),(R Z6861 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4324,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R Z5182 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5841,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3321,(R Z7072 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z4570,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u93 Z1583 93),(R Z5309 u117 117),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2427 u43 43),Z6298,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3547,(R Z7491 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R (R Z7835 u104 104) u116 116),(R u1 Z45 1)⟩,⟨Z877,Z4802,Z877,Z877⟩,⟨(R Z1790 u43 43),(R Z5505 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2676,Z6790,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z316 7),(R Z4172 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,(R Z5096 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1990 7),Z5709,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),Z6886,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z499,Z4443,Z499,Z499⟩,⟨Z1370,(R Z5206 u90 90),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5962,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3376,Z7142,Z3376,Z3376⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4636 u117 117),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5358 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6394 u116 116),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3614,(R Z7578 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3886,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z922,Z4854,Z922,Z922⟩,⟨Z1830,(R Z5613 u117 117),Z1830,Z1830⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6811,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4239 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),(R Z5132 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2052,Z5746,Z2052,Z2052⟩,⟨(R Z3119 u116 116),(R Z6936 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z548,Z4490,Z548,Z548⟩,⟨Z1393,Z5260,Z1393,Z1393⟩,⟨(R (R Z2318 u46 46) u61 61),Z6038,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3428,(R (R Z7255 u28 28) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z739 71),Z4675,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,(R Z5392 u90 90),Z1659,Z1659⟩,⟨(R u57 Z2524 57),(R Z6610 u104 104),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3663,(R Z7621 u116 116),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,(R Z7751 u28 28),(R u1 Z16 1)⟩,⟨(R u78 Z795 78),Z4732,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1734,Z5446,Z1734,Z1734⟩,⟨(R Z2611 u118 118),(R Z6738 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4018,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z976,(R Z4900 u117 117),Z976,Z976⟩,⟨Z1908,Z5652,Z1908,Z1908⟩,⟨(R u57 Z2940 57),(R (R Z6843 u28 28) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4296 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1210,(R Z5166 u84 84),Z1210,Z1210⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5817,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7024,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u108 Z588 108),Z4536,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1553,Z5292,Z1553,Z1553⟩,⟨(R u126 Z2391 126),Z6178,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,(R Z7421 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,Z7800,(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R Z4780 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,Z5486,Z1758,Z1758⟩,⟨Z2659,Z6766,Z2659,Z2659⟩⟩,⟨⟨Z289,(R Z4131 u84 84),Z289,Z289⟩,⟨(R u93 Z1054 93),(R (R Z5080 u84 84) u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1957,Z5687,Z1957,Z1957⟩,⟨(R (R u121 Z2964 121) u125 125),Z6866,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z450,Z4342,Z450,Z450⟩,⟨Z1296,(R (R Z5188 u84 84) u117 117),Z1296,Z1296⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5849 u117 117),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3326,(R Z7080 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z679 78),Z4582,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1589,(R Z5319 u90 90),Z1589,Z1589⟩,⟨(R u107 Z2432 107),Z6318,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3564,Z7500,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z885,Z4832,Z885,Z885⟩,⟨Z1797,Z5596,Z1797,Z1797⟩,⟨Z2686,Z6794,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z320 71),(R Z4184 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5101 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),Z5715,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6890,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4452,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1375,Z5216,Z1375,Z1375⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5978,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3385,Z7155,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z707 7),Z4646,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,(R Z5363 u90 90),Z1638,Z1638⟩,⟨(R u108 Z2487 108),(R Z6454 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3619,(R Z7589 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3947,Z141,Z141⟩,⟨Z935,Z4861,Z935,Z935⟩,⟨(R Z1844 u44 44),Z5627,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2843,(R Z6816 u116 116),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z337 7),Z4252,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R Z5137 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z5762,Z2083,Z2083⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R Z6957 u116 116),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4496,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1439,(R Z5264 u117 117),Z1439,Z1439⟩,⟨Z2323,(R Z6062 u28 28),Z2323,Z2323⟩,⟨Z3439,(R Z7276 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z746 71),(R Z4679 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R Z5398 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),(R (R Z6682 u104 104) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3675,(R Z7632 u116 116),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,(R (R Z7757 u28 28) u116 116),(R u65 Z20 65)⟩,⟨(R u78 Z799 78),(R Z4757 u84 84),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1741,Z5452,Z1741,Z1741⟩,⟨Z2620,Z6745,Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4026,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z983,(R Z5062 u84 84),Z983,Z983⟩,⟨(R Z1922 u117 117),(R Z5659 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2947 57),Z6849,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4300 u90 90) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1223 120),(R Z5171 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 Z2166 108),Z5826,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3302 126),Z7040,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u108 Z592 108),Z4547,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1571,Z5298,Z1571,Z1571⟩,⟨Z2403,Z6198,Z2403,Z2403⟩,⟨Z3512,(R Z7450 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R Z7809 u104 104),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R Z4789 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1762,Z5492,Z1762,Z1762⟩,⟨(R Z2663 u116 116),(R Z6774 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4148 u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1077,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1077,Z1077⟩,⟨(R (R Z1974 u104 104) u118 118),Z5696,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3018,Z6871,Z3018,Z3018⟩⟩,⟨⟨(R u78 Z467 78),Z4362,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5195 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2230 107),(R Z5859 u117 117),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3352,Z7096,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z685 78),Z4621,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u93 Z1594 93),(R Z5341 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u107 Z2439 107),Z6354,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3570,(R (R Z7529 u28 28) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4842,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1814,Z5601,Z1814,Z1814⟩,⟨(R u54 Z2722 54),(R Z6801 u104 104),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 Z325 71),Z4208,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R Z5121 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z5731,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6894,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u107 Z526 107),Z4464,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1381,Z5241,Z1381,Z1381⟩,⟨(R u108 Z2282 108),Z5998,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3412,(R Z7170 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z716 7),Z4655,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,(R (R Z5369 u90 90) u117 117),Z1649,Z1649⟩,⟨Z2507,(R Z6542 u28 28),Z2507,Z2507⟩,⟨Z3642,(R Z7594 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z162,(R Z3980 u84 84),Z162,Z162⟩,⟨Z942,Z4877,Z942,Z942⟩,⟨(R u108 Z1859 108),Z5632,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2857 120),Z6821,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4268 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),(R Z5142 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5770 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6972 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u108 Z576 108),Z4510,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5270,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2342 u125 125),Z6078,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3446,Z7337,Z3446,Z3446⟩⟩,⟨⟨Z754,Z4691,Z754,Z754⟩,⟨(R u65 Z1695 65),(R (R Z5404 u90 90) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z6717,Z2560,Z2560⟩,⟨Z3692,(R (R Z7695 u28 28) u116 116),Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R (R Z7736 u28 28) u104 104),(R u1 Z5 1)⟩,⟨(R Z779 u14 14),Z4704,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1712,(R Z5411 u90 90),Z1712,Z1712⟩,⟨(R u54 Z2573 54),Z6724,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z180,Z4002,Z180,Z180⟩,⟨(R Z966 u84 84),(R Z4885 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,Z5641,Z1879,Z1879⟩,⟨(R Z2877 u117 117),Z6832,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4282 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1184,(R Z5149 u84 84),Z1184,Z1184⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5777,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3257,(R Z6994 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u108 Z581 108),Z4526,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u93 Z1487 93),Z5276,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2377 126),Z6110,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,(R (R Z7390 u104 104) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3760,Z7769,(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R Z4766 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,Z5466,Z1750,Z1750⟩,⟨Z2635,(R Z6754 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R Z268 u14 14),(R Z4036 u117 117),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z996 u28 28),(R Z5071 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1928,Z5667,Z1928,Z1928⟩,⟨(R u121 Z2953 121),Z6857,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4318,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R Z5178 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5837,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3317,(R Z7058 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z626 78),Z4562,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u93 Z1580 93),Z5305,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2417,(R Z6254 u28 28),Z2417,Z2417⟩,⟨Z3528,(R Z7472 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,(R Z7824 u104 104),(R u1 Z41 1)⟩,⟨Z864,(R (R Z4795 u90 90) u117 117),Z864,Z864⟩,⟨(R Z1787 u43 43),Z5501,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2670,(R Z6783 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z312 7),(R Z4167 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1097 u30 30),(R Z5092 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1984 7),(R Z5703 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3031 57),(R Z6883 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z490 u90 90),Z4431,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1365 u28 28),(R Z5201 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5871 u117 117),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3372,(R Z7131 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z696 78),Z4628,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1606,(R Z5351 u90 90),Z1606,Z1606⟩,⟨Z2454,Z6378,Z2454,Z2454⟩,⟨Z3610,(R Z7564 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3882,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),Z4851,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1824,Z5607,Z1824,Z1824⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6807,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4235,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R Z5127 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2035,Z5741,Z2035,Z2035⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6900,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z540,Z4482,Z540,Z540⟩,⟨Z1390,(R Z5254 u117 117),Z1390,Z1390⟩,⟨Z2295,Z6026,Z2295,Z2295⟩,⟨Z3424,(R Z7222 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z725 7),Z4667,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1655 u94 94),(R (R Z5378 u90 90) u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u57 Z2518 57),(R Z6566 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,Z7612,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,(R (R Z7743 u28 28) u104 104),(R u1 Z13 1)⟩,⟨(R u78 Z785 78),(R Z4719 u117 117),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1726,Z5435,Z1726,Z1726⟩,⟨Z2596,Z6733,Z2596,Z2596⟩⟩,⟨⟨(R Z191 u84 84),Z4007,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z971,Z4893,Z971,Z971⟩,⟨Z1898,Z5646,Z1898,Z1898⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R Z6840 u28 28),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4292 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1206 u56 56),(R (R Z5153 u84 84) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2136,(R Z5784 u117 117),Z2136,Z2136⟩,⟨(R Z3261 u125 125),Z7003,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u108 Z585 108),Z4531,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5288 u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u126 Z2386 126),(R Z6130 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,Z7412,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R (R Z7789 u104 104) u116 116),(R u65 Z29 65)⟩,⟨(R u1 Z825 1),Z4776,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1755,Z5472,Z1755,Z1755⟩,⟨Z2656,(R Z6759 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R Z272 u14 14),(R Z4124 u84 84),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1046,(R (R Z5076 u84 84) u90 90),Z1046,Z1046⟩,⟨Z1937,Z5681,Z1937,Z1937⟩,⟨(R u121 Z2961 121),Z6862,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4328,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R (R Z5183 u84 84) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5842,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3322,Z7073,Z3322,Z3322⟩⟩,⟨⟨(R u78 Z632 78),Z4571,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1585,Z5312,Z1585,Z1585⟩,⟨(R u107 Z2428 107),Z6302,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3550,(R Z7496 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R Z7842 u116 116),(R u65 Z62 65)⟩,⟨Z879,Z4807,Z879,Z879⟩,⟨(R Z1791 u43 43),Z5590,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2680,(R Z6791 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4176 u84 84) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,(R Z5097 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z5710,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6887,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z514,Z4447,Z514,Z514⟩,⟨Z1372,(R Z5207 u90 90),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5966,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3380,(R Z7143 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4642,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5359 u90 90) u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6398,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3615,(R Z7583 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3895,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z924,(R Z4855 u117 117),Z924,Z924⟩,⟨Z1831,Z5615,Z1831,Z1831⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6812,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z334,(R Z4240 u117 117),Z334,Z334⟩,⟨(R u71 Z1158 71),(R Z5133 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2053 u56 56),(R Z5748 u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3200 126),Z6940,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z551,Z4492,Z551,Z551⟩,⟨Z1426,Z5261,Z1426,Z1426⟩,⟨(R (R Z2319 u46 46) u61 61),Z6042,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3430,Z7265,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z740 71),Z4676,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),(R (R Z5393 u90 90) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2525 57),(R Z6622 u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3665,Z7622,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3741,(R (R Z7752 u28 28) u116 116),(R u1 Z17 1)⟩,⟨(R u78 Z796 78),(R Z4751 u84 84),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1735,Z5448,Z1735,Z1735⟩,⟨(R (R Z2612 u116 116) u118 118),Z6739,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4019,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z977,(R (R Z5057 u84 84) u90 90),Z977,Z977⟩,⟨Z1919,Z5655,Z1919,Z1919⟩,⟨(R u57 Z2941 57),(R Z6845 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4297 u90 90) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1212 120),(R Z5167 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5819 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3293 126),(R Z7025 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z589,(R Z4539 u117 117),Z589,Z589⟩,⟨Z1558,Z5293,Z1558,Z1558⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6182,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3505,(R Z7442 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3800,(R Z7801 u116 116),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R Z4784 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1759,Z5487,Z1759,Z1759⟩,⟨(R Z2660 u116 116),Z6767,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4138 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1060 93),(R (R Z5081 u84 84) u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1968,Z5691,Z1968,Z1968⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6867 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z456,Z4350,Z456,Z456⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5189 u84 84) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5855,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3333,Z7082,Z3333,Z3333⟩⟩,⟨⟨(R u78 Z680 78),Z4583,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u93 Z1590 93),(R Z5321 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u107 Z2433 107),(R Z6330 u104 104),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3566,(R Z7512 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z887,(R Z4834 u117 117),Z887,Z887⟩,⟨(R u107 Z1799 107),Z5597,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2687 u56 56),Z6795,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4187 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5115 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1997 7),Z5725,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3057 121),(R Z6891 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z522,(R Z4455 u117 117),Z522,Z522⟩,⟨Z1376,(R Z5218 u117 117),Z1376,Z1376⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5982,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3386,(R Z7156 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z710 7),Z4650,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1639,(R Z5365 u90 90),Z1639,Z1639⟩,⟨(R u108 Z2493 108),(R Z6486 u116 116),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3620,(R Z7590 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z155,Z3955,Z155,Z155⟩,⟨Z938,Z4862,Z938,Z938⟩,⟨(R u108 Z1846 108),(R Z5628 u117 117),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2848 u56 56),Z6817,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4254 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R Z5138 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R Z5764 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3211,(R Z6961 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4498 u117 117),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5266,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2330,Z6066,Z2330,Z2330⟩,⟨Z3441,(R (R Z7285 u104 104) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z748 71),(R Z4680 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),(R (R Z5399 u90 90) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),(R Z6710 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3689,(R (R Z7650 u28 28) u116 116),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R (R Z7760 u28 28) u104 104),(R u65 Z21 65)⟩,⟨(R u78 Z800 78),(R Z4758 u84 84),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1743,Z5454,Z1743,Z1743⟩,⟨Z2623,(R Z6746 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4030,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z986,(R Z5065 u84 84),Z986,Z986⟩,⟨(R Z1923 u117 117),Z5662,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6851 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4306 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u120 Z1224 120),(R Z5172 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2173 108),Z5827,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3303 126),(R Z7043 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z593,Z4548,Z593,Z593⟩,⟨Z1572,(R Z5299 u117 117),Z1572,Z1572⟩,⟨Z2404,(R Z6226 u116 116),Z2404,Z2404⟩,⟨Z3517,(R (R Z7451 u28 28) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R (R Z7810 u104 104) u116 116),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),(R Z4791 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,(R Z5495 u117 117),Z1763,Z1763⟩,⟨(R Z2664 u116 116),(R Z6777 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z296,(R Z4150 u84 84),Z296,Z296⟩,⟨Z1079,(R (R Z5086 u84 84) u90 90),Z1079,Z1079⟩,⟨(R Z1975 u118 118),Z5697,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3019 57),(R Z6872 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z473 78),Z4363,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1341,(R Z5196 u90 90),Z1341,Z1341⟩,⟨(R u107 Z2232 107),Z5862,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3353,(R Z7097 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z687 78),Z4622,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u93 Z1595 93),(R Z5344 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u107 Z2440 107),(R Z6362 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3572,Z7532,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4843,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1818,Z5602,Z1818,Z1818⟩,⟨(R u54 Z2725 54),Z6803,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u71 Z326 71),Z4214,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R Z5122 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z5732,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,Z6895,Z3071,Z3071⟩⟩,⟨⟨(R u107 Z529 107),Z4466,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1384,(R Z5243 u117 117),Z1384,Z1384⟩,⟨(R u108 Z2285 108),Z6002,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3413,(R Z7192 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z719 7),(R Z4658 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1650,(R Z5371 u90 90),Z1650,Z1650⟩,⟨(R u57 Z2509 57),(R Z6546 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,(R (R Z7595 u28 28) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z163,(R Z3986 u90 90),Z163,Z163⟩,⟨Z943,Z4878,Z943,Z943⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5634 u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u120 Z2858 120),Z6822,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4270 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R Z5143 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),Z5772,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6976,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z577,Z4515,Z577,Z577⟩,⟨(R Z1445 u84 84),Z5271,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2344 u125 125),(R Z6082 u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3449,(R (R Z7360 u28 28) u116 116),Z3449,Z3449⟩⟩,⟨⟨Z758,(R Z4695 u117 117),Z758,Z758⟩,⟨(R u65 Z1698 65),(R Z5406 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u54 Z2561 54),Z6718,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3694,(R Z7713 u104 104),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,(R (R Z7739 u28 28) u116 116),(R u1 Z6 1)⟩,⟨(R Z780 u14 14),Z4707,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1717,(R (R Z5413 u90 90) u117 117),Z1717,Z1717⟩,⟨Z2576,(R Z6726 u104 104),Z2576,Z2576⟩⟩,⟨⟨(R Z188 u84 84),Z4003,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z967 u84 84),Z4889,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,Z5642,Z1893,Z1893⟩,⟨(R u120 Z2913 120),(R Z6834 u104 104),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4283 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1193,(R Z5150 u84 84),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5778,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3258 u125 125),(R Z6995 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u108 Z582 108),Z4527,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u93 Z1490 93),Z5285,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 Z2380 126),Z6114,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3475,Z7398,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3762,(R Z7777 u104 104),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R Z4767 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1751,Z5467,Z1751,Z1751⟩,⟨Z2651,Z6756,Z2651,Z2651⟩⟩,⟨⟨(R Z269 u14 14),Z4042,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1023,(R Z5072 u84 84),Z1023,Z1023⟩,⟨(R u54 Z1930 54),(R Z5668 u117 117),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u121 Z2955 121),(R Z6858 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4320,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),(R (R Z5179 u84 84) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5838,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3318,Z7069,Z3318,Z3318⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z4564,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u93 Z1581 93),Z5306,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2423 u43 43),Z6270,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3545,(R (R Z7481 u104 104) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,(R (R Z7825 u104 104) u116 116),(R u1 Z42 1)⟩,⟨Z869,(R Z4797 u90 90),Z869,Z869⟩,⟨Z1788,Z5502,Z1788,Z1788⟩,⟨Z2674,Z6786,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z314 7),(R Z4168 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1103,(R Z5094 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1986 7),(R Z5704 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),Z6884,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z493,Z4439,Z493,Z493⟩,⟨Z1368,(R Z5202 u90 90),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5954,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3373,(R Z7134 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4631,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1614,(R Z5355 u90 90),Z1614,Z1614⟩,⟨Z2463,(R Z6382 u104 104),Z2463,Z2463⟩,⟨Z3611,(R Z7566 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3883,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,Z4852,Z917,Z917⟩,⟨Z1825,Z5610,Z1825,Z1825⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6808 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4236,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R Z5128 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,Z5742,Z2041,Z2041⟩,⟨(R u108 Z3107 108),Z6911,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z546,Z4483,Z546,Z546⟩,⟨Z1391,Z5256,Z1391,Z1391⟩,⟨Z2310,Z6030,Z2310,Z2310⟩,⟨Z3425,Z7224,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z733 71),Z4668,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1656 u94 94),(R Z5381 u90 90),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u57 Z2521 57),(R Z6594 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3656,(R Z7613 u104 104),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,(R (R Z7746 u28 28) u116 116),(R u1 Z14 1)⟩,⟨(R u78 Z787 78),Z4730,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1729,Z5437,Z1729,Z1729⟩,⟨(R (R Z2607 u116 116) u118 118),Z6734,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R Z192 u84 84),Z4010,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z973,Z4897,Z973,Z973⟩,⟨Z1899,(R Z5648 u117 117),Z1899,Z1899⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z6841 u28 28),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4294 u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1207 u56 56),(R Z5155 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2145,(R Z5785 u117 117),Z2145,Z2145⟩,⟨(R Z3263 u125 125),(R Z7020 u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z586,Z4532,Z586,Z586⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5290,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u126 Z2388 126),(R Z6162 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,(R Z7413 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,Z7795,(R u65 Z30 65)⟩,⟨(R u1 Z827 1),Z4778,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1756,Z5482,Z1756,Z1756⟩,⟨Z2657,Z6761,Z2657,Z2657⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4126 u84 84) u90 90),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1049 u29 29),(R (R Z5077 u84 84) u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1946 u46 46),(R Z5683 u117 117),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2962 121),Z6863,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,Z4330,Z436,Z436⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5185 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5843 u117 117),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3323,Z7075,Z3323,Z3323⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R Z4575 u117 117),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1586,(R Z5314 u90 90),Z1586,Z1586⟩,⟨Z2429,(R Z6310 u28 28),Z2429,Z2429⟩,⟨Z3551,Z7498,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R (R Z7846 u104 104) u116 116),(R u65 Z63 65)⟩,⟨Z882,(R Z4809 u117 117),Z882,Z882⟩,⟨Z1794,Z5592,Z1794,Z1794⟩,⟨Z2681,Z6792,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z318 71),(R Z4182 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5098 u84 84) u117 117),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1993 7),Z5711,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),Z6888,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4450,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1373,Z5211,Z1373,Z1373⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5970,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3382,Z7145,Z3382,Z3382⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4643,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5361 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2481 108),(R Z6410 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3616,(R Z7586 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3927,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z926,Z4857,Z926,Z926⟩,⟨Z1834,Z5616,Z1834,Z1834⟩,⟨Z2825,(R Z6813 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),Z4247,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R (R Z5134 u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2054 u56 56),(R Z5749 u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3202 126),Z6946,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z557,Z4494,Z557,Z557⟩,⟨Z1427,Z5262,Z1427,Z1427⟩,⟨(R (R Z2320 u46 46) u61 61),Z6046,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3433,(R Z7273 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z742 71),(R Z4677 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R Z5396 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),(R Z6634 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3670,(R (R Z7625 u104 104) u116 116),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3750,(R Z7753 u28 28),(R u1 Z18 1)⟩,⟨(R u78 Z797 78),(R (R Z4752 u84 84) u90 90),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1738,Z5449,Z1738,Z1738⟩,⟨Z2613,Z6741,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4022,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z980,(R Z5058 u84 84),Z980,Z980⟩,⟨(R Z1920 u117 117),Z5657,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2945 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4298 u90 90) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1217 120),(R (R Z5168 u84 84) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5823,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3294 126),(R (R Z7029 u104 104) u116 116),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u108 Z590 108),(R Z4540 u117 117),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1560,(R Z5294 u117 117),Z1560,Z1560⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6186,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3506,(R Z7447 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R Z7803 u104 104),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R Z4787 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1760,Z5488,Z1760,Z1760⟩,⟨(R Z2661 u116 116),Z6771,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4142 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1072 u117 117),(R (R Z5082 u84 84) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5693,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6868,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z460,Z4352,Z460,Z460⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5192 u84 84),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2226 107),Z5856,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3337,Z7086,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z682 78),Z4584,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u93 Z1591 93),(R (R Z5323 u90 90) u117 117),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,(R Z6342 u116 116),Z2435,Z2435⟩,⟨Z3568,(R Z7520 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,Z4838,Z897,Z897⟩,⟨(R u107 Z1805 107),Z5598,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2689 u56 56),(R Z6796 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4190 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R Z5119 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z5726,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6892,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4456 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1378,Z5236,Z1378,Z1378⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z5990 u28 28),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3388,(R Z7158 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z713 7),Z4651,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,(R Z5366 u90 90),Z1640,Z1640⟩,⟨(R u108 Z2499 108),(R Z6534 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3632,(R Z7591 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z158,(R Z3978 u84 84),Z158,Z158⟩,⟨Z940,(R Z4864 u117 117),Z940,Z940⟩,⟨Z1848,Z5630,Z1848,Z1848⟩,⟨(R Z2850 u56 56),Z6818,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4266 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),(R Z5140 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2091 57),Z5768,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3231,(R Z6966 u104 104),Z3231,Z3231⟩⟩,⟨⟨Z574,Z4506,Z574,Z574⟩,⟨(R (R Z1442 u84 84) u90 90),Z5267,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2332,Z6070,Z2332,Z2332⟩,⟨Z3443,(R Z7290 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z749 71),Z4687,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R Z5402 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6713,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3690,(R Z7676 u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u65 Z22 65)⟩,⟨Z801,(R Z4762 u84 84),Z801,Z801⟩,⟨Z1744,Z5458,Z1744,Z1744⟩,⟨Z2629,Z6748,Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4031,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z989,(R Z5066 u84 84),Z989,Z989⟩,⟨Z1924,Z5664,Z1924,Z1924⟩,⟨(R u121 Z2949 121),Z6853,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4307 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1228 120),(R Z5173 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 Z2175 108),Z5831,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7046,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z599,Z4551,Z599,Z599⟩,⟨(R Z1574 u29 29),Z5301,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2409,Z6238,Z2409,Z2409⟩,⟨Z3519,Z7461,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R Z7815 u116 116),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),(R Z4792 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1764,Z5497,Z1764,Z1764⟩,⟨Z2665,Z6779,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z304 7),(R Z4162 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R (R Z5087 u84 84) u90 90),Z1082,Z1082⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5698 u117 117),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z3020 57),(R Z6875 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z477 78),Z4364,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1358,(R Z5197 u90 90),Z1358,Z1358⟩,⟨(R u107 Z2233 107),(R Z5864 u117 117),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3355,Z7098,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z689 78),Z4623,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1597,(R Z5346 u90 90),Z1597,Z1597⟩,⟨(R u107 Z2444 107),Z6366,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3574,Z7543,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z913 u84 84),(R Z4845 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1819,Z5603,Z1819,Z1819⟩,⟨Z2735,(R Z6804 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z327 71),Z4226,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R (R Z5123 u84 84) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),(R Z5734 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6896 u104 104),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z531,Z4470,Z531,Z531⟩,⟨Z1386,Z5246,Z1386,Z1386⟩,⟨(R u108 Z2286 108),(R Z6010 u104 104),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3415,Z7195,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z720 7),(R Z4659 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1651,(R Z5372 u90 90),Z1651,Z1651⟩,⟨(R u57 Z2512 57),(R (R Z6550 u28 28) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R Z7596 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z164,(R Z3988 u90 90),Z164,Z164⟩,⟨Z958,(R Z4879 u117 117),Z958,Z958⟩,⟨Z1871,Z5636,Z1871,Z1871⟩,⟨(R u120 Z2859 120),Z6823,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4271 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),(R (R Z5144 u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z5773,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6986,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z578,Z4522,Z578,Z578⟩,⟨(R (R Z1446 u84 84) u90 90),Z5272,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2345 u125 125),Z6090,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3469,Z7370,Z3469,Z3469⟩⟩,⟨⟨Z768,(R Z4696 u117 117),Z768,Z768⟩,⟨(R u65 Z1700 65),(R Z5407 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u54 Z2566 54),Z6719,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3696,(R Z7716 u116 116),Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37225 ok37225)
