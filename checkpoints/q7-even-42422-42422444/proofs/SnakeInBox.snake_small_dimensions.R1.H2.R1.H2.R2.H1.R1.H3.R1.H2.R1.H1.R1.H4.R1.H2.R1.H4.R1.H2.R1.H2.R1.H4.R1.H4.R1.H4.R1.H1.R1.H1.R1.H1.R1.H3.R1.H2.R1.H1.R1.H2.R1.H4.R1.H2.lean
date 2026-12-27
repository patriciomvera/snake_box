import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s37312 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211615) (lf 8781623065464292442182) (lf 57349)) (node (lf 12013838499) (lf 1008906378532012056) (lf 12013838499) (lf 12013838499)) (node (lf 14295801989) (lf 864793390150582330) (lf 14295801989) (lf 14295801989)) (node (lf 9003074083391570215076) (lf 828750301493461000) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 79174032212100) (lf 123154362794008) (lf 79174032212100) (lf 79174032212100)) (node (lf 3020251149) (lf 1008900880973856812) (lf 3020251149) (lf 3020251149)) (node (lf 936861435992506508) (lf 8855401037858544992332) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131957436235950) (lf 7969714092754625363980) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 11879587985) (lf 954863185621057590) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 1035922479409578028) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522516036) (lf 136347898544234) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905573990584) (lf 828753600967917590) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1270046982769172490) (lf 1117010364392734806) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 69823350956091) (lf 117656200593460) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711885015) (lf 1103492970386636836) (lf 16711885015) (lf 16711885015)) (node (lf 3162411) (lf 8781623046772594769956) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335429) (lf 3309929) (lf 1335429) (lf 1335429)) (node (lf 94569074278532) (lf 963875879145439256) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503777987) (lf 9150593969139103825978) (lf 15503777987) (lf 15503777987)) (node (lf 131407143297191) (lf 7010510420318724866056) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112709673787525) (lf 94567328546860) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062946280693907596) (lf 819749698637578284) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448519) (lf 9150548947436481200212) (lf 14027448519) (lf 14027448519)) (node (lf 132507124990128) (lf 6124994653782087483412) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161207443) (lf 102261695397899) (lf 14161207443) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 1026920777309929524) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775720983) (lf 1103463281961631756) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 8191246163922941165590) (lf 3514795) (lf 3514795))) (node (node (lf 10738679948) (lf 1117018060974129252) (lf 10738679948) (lf 10738679948)) (node (lf 7084410014100092207262) (lf 131948912394292) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 69825498701911) (lf 1103489672657010736) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359031) (lf 7969903258232626429990) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3424627) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1080980466318344216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 972891882010476680) (lf 954868681233039424) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 991333) (lf 936849886690279432) (lf 991333) (lf 991333))) (node (node (lf 1187975) (lf 100059182432263) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 8486367059599694495788) (lf 12819243183) (lf 12819243183)) (node (lf 12396716473473078771728) (lf 9150593984532266614870) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023603) (lf 7969732111551181389844) (lf 2023603) (lf 2023603))) (node (node (lf 47830836387863) (lf 105560230330379) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 918839882200645684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976631447) (lf 1103472078591655956) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260687) (lf 7674593220167616217120) (lf 3260687) (lf 3260687))) (node (node (lf 12819112095) (lf 1117024658043895920) (lf 12819112095) (lf 12819112095)) (node (lf 106115624206496) (lf 9150449851752004452406) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332287299617) (lf 5460866824533992112136) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293511) (lf 1071957878195994672) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 125352782102552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 1026926276613275712) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929895) (lf 6272559594774731063308) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214731789) (lf 125351036878859) (lf 2214731789) (lf 2214731789)) (node (lf 7583703057) (lf 8265105209906579554348) (lf 7583703057) (lf 7583703057)) (node (lf 8855446076609906966672) (lf 1035951068054077536) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7986798679) (lf 8191327227616722354196) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619768341) (lf 1035944471588290644) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276699) (lf 1117004865827602484) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769431) (lf 1103473178908606496) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162395) (lf 828759099465662500) (lf 3162395) (lf 3162395))) (node (node (lf 12953329823) (lf 100059182432280) (lf 12953329823) (lf 12953329823)) (node (lf 55531042021443) (lf 8855464076158700388406) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181475939) (lf 7674512142180183867400) (lf 7181475939) (lf 7181475939)) (node (lf 3342673) (lf 972886383511928902) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548869) (lf 3342687) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 864793387331960856) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 7896125300132025040954) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927751) (lf 6125057697579801018376) (lf 7449927751) (lf 7449927751))) (node (node (lf 352267) (lf 126452897726488) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 1080958476085526572) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 8486529206778466173004) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 7969732107153134878732) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1204243) (lf 1080963975187660854) (lf 1204243) (lf 1204243)) (node (lf 92484965266054652776169490) (lf 1080958476085968940) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1531272257522401300) (lf 1103464381204840456) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1720444884563640414) (lf 8191102048734865047574) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12550627475) (lf 1026943867054456843) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705591) (lf 1080987063388209204) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711950553) (lf 1103475378334548006) (lf 16711950553) (lf 16711950553)) (node (lf 3326251) (lf 7969786164642314584102) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335431) (lf 3457387) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 1116998268757737496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486466157489704943750) (lf 1026922978078392378) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071983720075411622) (lf 8191102041038283653128) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11610988677) (lf 954857684640038923) (lf 11610988677) (lf 11610988677)) (node (lf 3288719403) (lf 7896044227642150830124) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 9150593983432754987092) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 7305586274501646270484) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 102263642112058) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 100064014286900) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151174) (lf 1103473177566429196) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 828753601236353050) (lf 3227913) (lf 3227913))) (node (node (lf 2214846491) (lf 126452897759334) (lf 2214846491) (lf 2214846491)) (node (lf 864796144030826654) (lf 131949851967540) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12913288357932668928030) (lf 1103503966308384816) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3309887) (lf 8191327237512327004198) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (node (lf 2617548809) (lf 1026938369496236056) (lf 2617548809) (lf 2617548809)) (node (lf 118761216049288) (lf 8412679173491640680512) (lf 118761216049288) (lf 118761216049288)) (node (lf 1630363545429098570) (lf 7969849198544423469064) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302667) (lf 105562176487476) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 864785694911365164) (lf 16040452267) (lf 16040452267)) (node (lf 15101206735) (lf 8855464093750886432854) (lf 15101206735) (lf 15101206735)) (node (lf 1108019663920054450) (lf 7010510426915794632724) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 84023517438318590189256710) (lf 105562176995392) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 1026926274868150324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068439) (lf 1103489670777962516) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195157) (lf 972878685319921696) (lf 3195157) (lf 3195157))) (node (node (lf 14966579355) (lf 136348771008632) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 8855355989767643299894) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401054597152) (lf 6272523563778688778248) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244363) (lf 8191327243009885143088) (lf 3244363) (lf 3244363)))) (node (node (node (lf 188423) (lf 94560952975371) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 126452293746712) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920055308) (lf 1116998268758081600) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826572574799) (lf 7231790286609372577804) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288473609) (lf 9060565044) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607919) (lf 8855401020266358947884) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839151123) (lf 8855473108646722584676) (lf 5839151123) (lf 5839151123)) (node (lf 16712130775) (lf 7231844335302459260950) (lf 16712130775) (lf 16712130775))) (node (node (lf 48930482233367) (lf 1080980468130512980) (lf 48930482233367) (lf 48930482233367)) (node (lf 104466155454618) (lf 1026937269984591924) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332287332377) (lf 1103489671583268896) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293467) (lf 855785095276511268) (lf 3293467) (lf 3293467))) (node (node (lf 15100813457) (lf 116553870114840) (lf 15100813457) (lf 15100813457)) (node (lf 11953940561512599404548) (lf 9150620988537844842550) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369789635) (lf 6051207670890045292552) (lf 15369789635) (lf 15369789635)) (node (lf 3473749) (lf 972888582535184458) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548875) (lf 3473761) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 1008908577555300376) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 9150539925943575281722) (lf 56630687948871) (lf 56630687948871)) (node (lf 56631493189671) (lf 7305649318299359805448) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1400971) (lf 131948911722503) (lf 1400971) (lf 1400971)) (node (lf 130303739125925) (lf 7084369473998944649260) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449747535) (lf 9150621000632472748108) (lf 7449747535) (lf 7449747535)) (node (lf 62129856716849) (lf 7969786150348663422988) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3422740499) (lf 864793392096739386) (lf 3422740499) (lf 3422740499)) (node (lf 12550824099) (lf 1080958477025542188) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 1103478674856214536) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162371) (lf 855785094336987158) (lf 3162371) (lf 3162371))) (node (node (lf 12550660251) (lf 1080987064931844192) (lf 12550660251) (lf 12550660251)) (node (lf 96114251522628260181950494) (lf 125351439925300) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14966939803) (lf 1103490771497566246) (lf 14966939803) (lf 14966939803)) (node (lf 3309873) (lf 891813892429758502) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3244399) (lf 1597579) (lf 1597579)) (node (lf 3691372583) (lf 1035940071326973976) (lf 3691372583) (lf 3691372583)) (node (lf 14564335815) (lf 1116994970223198266) (lf 14564335815) (lf 14564335815)) (node (lf 7584145509) (lf 828759097586614280) (lf 7584145509) (lf 7584145509))) (node (node (lf 253969) (lf 1026915279751708683) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 8855274919476792344620) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 9150611997831264501844) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 828750302298767380) (lf 679987) (lf 679987))) (node (node (lf 10182836929063844724740) (lf 963875879145439243) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135802102669463) (lf 963872580610506804) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 1103489670241091596) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195149) (lf 7969876230037792391194) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 1117019159478976523) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 8412553067204515938358) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321375) (lf 134703731900490) (lf 15101321375) (lf 15101321375)) (node (lf 3178821) (lf 882806693443436586) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 319497) (lf 1026943867054456856) (lf 319497) (lf 319497)) (node (lf 12175328513094792527882) (lf 8412724209487914467392) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177957) (lf 7969930263337716285448) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433735) (lf 116557292929076) (lf 1433735) (lf 1433735)) (node (lf 8781505959783715651750) (lf 9150503889449974857772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948557) (lf 1117010363385987158) (lf 16174948557) (lf 16174948557)) (node (lf 2023543) (lf 7969786154746709934100) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 1035940071326973963) (lf 100615985488019) (lf 100615985488019)) (node (lf 136352328261814) (lf 1116998268757737524) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076798002144061571222) (lf 1103478675795738646) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211543) (lf 6494001601647080685604) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 918828887084204056) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 8412679167994082541622) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 5534689829625983565832) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375437) (lf 972881985465417790) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1237127) (lf 100064618266648) (lf 1237127) (lf 1237127)) (node (lf 837765199746654346) (lf 131949851967512) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130305886871749) (lf 7896161338824648720460) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438324303) (lf 7969660049559096819724) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5436219409) (lf 131948911951883) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607889) (lf 8486511174787770613804) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916691) (lf 9150666049822886068324) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 6272631657866327261206) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945329673) (lf 116556688949259) (lf 48929945329673) (lf 48929945329673)) (node (lf 483381) (lf 1117009263874179124) (lf 483381) (lf 483381)) (node (lf 12691900403601495457816) (lf 1103512761327796256) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3244321) (lf 972878685588357156) (lf 3244321) (lf 3244321))) (node (node (lf 1335331) (lf 126450682724376) (lf 1335331) (lf 1335331)) (node (lf 14295802051) (lf 9150666024534118629430) (lf 14295802051) (lf 14295802051)) (node (lf 1035953273856082082) (lf 7010438362724686807048) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424599) (lf 1071975470918910040) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6778429477) (lf 1080966172666970136) (lf 6778429477) (lf 6778429477)) (node (lf 12027736550504854511622) (lf 8412724206189379584058) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407143526567) (lf 8781388844198808289288) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9887797105876965343236) (lf 136348770959384) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304007577741) (lf 8486322023603420708908) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 8265105231896812109908) (lf 6375989319) (lf 6375989319)) (node (lf 132507192107185) (lf 972878683977744396) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013707411) (lf 1008908580172857402) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 918834384642424884) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098995421161226388) (lf 1103490769484300296) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326211) (lf 1071957876451164182) (lf 3326211) (lf 3326211))) (node (node (lf 10403094669) (lf 123154363039840) (lf 10403094669) (lf 10403094669)) (node (lf 106115691372719) (lf 126450951569460) (lf 106115691372719) (lf 106115691372719)) (node (lf 14899822746) (lf 1103478677137915946) (lf 14899822746) (lf 14899822746)) (node (lf 3424565) (lf 999900283486847014) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 963886874261880856) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027366537) (lf 7822338327135587500096) (lf 14027366537) (lf 14027366537)) (node (lf 925799) (lf 8781442887394336833544) (lf 925799) (lf 925799))) (node (node (lf 647199) (lf 1116987274648551468) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 7822284272944942678060) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 1117009263874359380) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007251) (lf 6125057704176870785044) (lf 2007251) (lf 2007251))) (node (node (lf 116558232961156) (lf 1026926277217255488) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015642742935) (lf 102261695397940) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415303) (lf 1103503963892465676) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326221) (lf 7969732118148251156512) (lf 3326221) (lf 3326221))) (node (node (lf 6375596055) (lf 131948912394251) (lf 6375596055) (lf 6375596055)) (node (lf 106115288670369) (lf 7822284278442500816950) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 1103512763341062206) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 855785096081817648) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 401417) (lf 123153758814232) (lf 401417) (lf 401417)) (node (lf 927853687049044106) (lf 8486529200181396406336) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676909) (lf 5682263784414951669772) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695919) (lf 123154362794036) (lf 1695919) (lf 1695919)) (node (lf 4362477613) (lf 8412670155297269645356) (lf 4362477613) (lf 4362477613)) (node (lf 16175079633) (lf 9150612004428334268512) (lf 16175079633) (lf 16175079633)) (node (lf 8121147447) (lf 999900282278887444) (lf 8121147447) (lf 8121147447))) (node (node (lf 963857191810515078) (lf 1008922873824018516) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1531963) (lf 1008918473160097844) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 134702523695130) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 7969741127546529169444) (lf 3326231) (lf 3326231))) (node (node (lf 10625756950164884619280) (lf 1026915279751708696) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15235342531) (lf 963870384271835190) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976446263456) (lf 6493920521460625080328) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178833) (lf 936856486981271620) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1677795333) (lf 112159246352408) (lf 1677795333) (lf 1677795333)) (node (lf 26941055131685) (lf 864785690750517292) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 9150539935839179931724) (lf 114912724033677) (lf 114912724033677)) (node (lf 110621361578709332299202606) (lf 6124994649384040972300) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14026940557) (lf 9060728884) (lf 14026940557) (lf 14026940557)) (node (lf 8855301943827497320592) (lf 8486529189186280128556) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728707) (lf 9150666050922397696102) (lf 1728707) (lf 1728707)) (node (lf 136905708437720) (lf 7453223278585886048278) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10330573015638421454856) (lf 1035945571099918422) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 434221) (lf 1035945568885194804) (lf 434221) (lf 434221)) (node (lf 14564384981) (lf 134702523777060) (lf 14564384981) (lf 14564384981)) (node (lf 3227943) (lf 7969876235535350530084) (lf 3227943) (lf 3227943))) (node (node (lf 3422871587) (lf 8456142872) (lf 3422871587) (lf 3422871587)) (node (lf 14295867589) (lf 7896071256936496496698) (lf 14295867589) (lf 14295867589)) (node (lf 130307497435301) (lf 8191029983444245594120) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227993) (lf 8781587032269226901566) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 90117) (lf 3244383) (lf 8781650087062056714310) (lf 90117)) (node (lf 15235063971) (lf 1080963973643681816) (lf 15235063971) (lf 15235063971)) (node (lf 15369543813) (lf 8855301948771138011194) (lf 15369543813) (lf 15369543813)) (node (lf 1099008066820014244) (lf 7231844327605877866504) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1138699) (lf 125351036649479) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 1026915279751774252) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027697804) (lf 9150548943038434689100) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1080995317645164718) (lf 6125057699778824273932) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14027071633) (lf 963870384875814966) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 8855473077860397006892) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522515988) (lf 1117024657439916144) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007277) (lf 7010510428015306260502) (lf 2007277) (lf 2007277))) (node (node (lf 10404224882845061103626) (lf 1117010363385823243) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356211759) (lf 1026943867054456884) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101272277) (lf 1103496268921569316) (lf 15101272277) (lf 15101272277)) (node (lf 3195179) (lf 828755801064947750) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597573) (lf 3359083) (lf 1597573) (lf 1597573)) (node (lf 125355869642914) (lf 1026926274868150296) (lf 125355869642914) (lf 125355869642914)) (node (lf 15503843527) (lf 8486529196882861523002) (lf 15503843527) (lf 15503843527)) (node (lf 135805189808295) (lf 7305658325498614562824) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11611021453) (lf 837764098019508268) (lf 11611021453) (lf 11611021453)) (node (lf 1062944631225090188) (lf 7084387488397454164012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966989007) (lf 8412724220483030745172) (lf 14966989007) (lf 14966989007)) (node (lf 1085498367919390896) (lf 6493929535256949604372) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013756563) (lf 1080966174210916410) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503480342) (lf 100062672109620) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 48934106488855) (lf 1103466580496564236) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 8781587010278994346006) (lf 3383707) (lf 3383707))) (node (node (lf 10335977612) (lf 1117018059967332363) (lf 10335977612) (lf 10335977612)) (node (lf 864796144299327662) (lf 136347495776308) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 69825364418639) (lf 1103490772168654896) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408183) (lf 7969930279830390702118) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3506547) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 1117009263874179096) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114362498449544) (lf 8855392024062220468288) (lf 114362498449544) (lf 114362498449544)) (node (lf 991345) (lf 972878683709308936) (lf 991345) (lf 991345))) (node (node (lf 1302673) (lf 100064618266676) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 864785693569187884) (lf 16040468655) (lf 16040468655)) (node (lf 12396716473473078755344) (lf 1008923972731666518) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1859795) (lf 8191093040436098662420) (lf 1859795) (lf 1859795))) (node (node (lf 47832447000599) (lf 1080969472745799744) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 954868679756480564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 1103473178103300116) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293455) (lf 8191102054232423186464) (lf 3293455) (lf 3293455))) (node (node (lf 14966595743) (lf 1117024657037197323) (lf 14966595743) (lf 14966595743)) (node (lf 106115221553312) (lf 864791192469504054) (lf 106115221553312) (lf 106115221553312)) (node (lf 1585320401457315920) (lf 5534653800828964536328) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3342663) (lf 8191246178216592326704) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 126452897726475) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 126450951569432) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388872717) (lf 8855473088855513284672) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574827) (lf 6493920523659648335884) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288473613) (lf 126452897726516) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491191824) (lf 8412679162496524402732) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1728595) (lf 1117015860944126048) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 6051252714582900473878) (lf 7986798647) (lf 7986798647))) (node (node (lf 13745439023113) (lf 1035944469373550603) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911211163) (lf 112158642372660) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287348761) (lf 1103475377931894816) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195163) (lf 7305703376888051138596) (lf 3195163) (lf 3195163))) (node (node (lf 15100813471) (lf 102258474123288) (lf 15100813471) (lf 15100813471)) (node (lf 55531042086981) (lf 9150611981338590085174) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778806307) (lf 7969660047360073564168) (lf 6778806307) (lf 6778806307)) (node (lf 3375445) (lf 999907981276201030) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155655) (lf 3375457) (lf 155655) (lf 155655)) (node (lf 12013887651) (lf 918836583665713176) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 8265060181606887161914) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 6272631650169745866760) (lf 7449927719) (lf 7449927719))) (node (node (lf 614411) (lf 126450682494987) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 1116987273641361452) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 8855464088253328293964) (lf 5436465227) (lf 5436465227)) (node (lf 1974385) (lf 6494001588452941152268) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 1116992772206690358) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 1116987273641803820) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530437) (lf 1103469878763061256) (lf 119311307530437) (lf 119311307530437)) (node (lf 1720444884563640382) (lf 6494019608349008805910) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1269907) (lf 1035951068658057312) (lf 1269907) (lf 1269907)) (node (lf 69823216672815) (lf 1117015860944044084) (lf 69823216672815) (lf 69823216672815)) (node (lf 1117015867454570708) (lf 1103478676869480486) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3522861) (lf 8191147093527231856678) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597575) (lf 3506539) (lf 1597575) (lf 1597575)) (node (lf 125355869642884) (lf 105561572507672) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027382981) (lf 8855473085556978401338) (lf 14027382981) (lf 14027382981)) (node (lf 1108012517094375590) (lf 6494019600652427411464) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 13758472325) (lf 963864884028997643) (lf 13758472325) (lf 13758472325)) (node (lf 3288719399) (lf 8264979109117012951084) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 8486529211176512684116) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 7969669061156398088212) (lf 974899) (lf 974899))) (node (node (lf 46732801122323) (lf 954868683179196480) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091735) (lf 864793387331960884) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151126) (lf 1103475376589717516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260681) (lf 7453250302382673575962) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 126450951569419) (lf 2214846487) (lf 2214846487)) (node (lf 860289795624386718) (lf 136347898544180) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 105785658228184424395685918) (lf 134702926594110) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3350935) (lf 8781623047872106397734) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 319525) (lf 1035945568885194776) (lf 319525) (lf 319525)) (node (lf 1663051) (lf 8486466149786613104704) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098538) (lf 7969885227341442498568) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433739) (lf 105557411659787) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 7822338316140471222316) (lf 12819226791) (lf 12819226791)) (node (lf 16174948559) (lf 9150611998930776129622) (lf 16174948559) (lf 16174948559)) (node (lf 2040053) (lf 7969741118750436147220) (lf 2040053) (lf 2040053))) (node (node (lf 84023517546404981246148614) (lf 105561572507659) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136902151184567) (lf 1035933474257109044) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804116066455) (lf 1103512760522489876) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227925) (lf 999900283084193824) (lf 3227925) (lf 3227925))) (node (node (lf 12819095703) (lf 94561490010136) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 8412670160794827784246) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179345) (lf 6493884492663606050824) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260747) (lf 8781623053369664536624) (lf 3260747) (lf 3260747)))) (node (node (node (lf 319495) (lf 3489857543) (lf 319495) (lf 319495)) (node (lf 102816082649251) (lf 131948912394264) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724082885) (lf 9150666030031676768320) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574767) (lf 7305577262904345001996) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5435957257) (lf 7113965579) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766673) (lf 9150548925446248644652) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 9150621013826612281444) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 7969714098252183502870) (lf 16712130743) (lf 16712130743))) (node (node (lf 48929945346057) (lf 1117009264881107028) (lf 48929945346057) (lf 48929945346057)) (node (lf 104466155389082) (lf 1035944469373550644) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526426865689) (lf 1103490771094913056) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326235) (lf 882806693040783396) (lf 3326235) (lf 3326235))) (node (node (lf 15101075617) (lf 117653515960344) (lf 15101075617) (lf 15101075617)) (node (lf 11953940565910645915652) (lf 1035927978309894198) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369789603) (lf 6124994647185017716744) (lf 15369789603) (lf 15369789603)) (node (lf 3490133) (lf 972891881070067792) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (node (lf 3557072931) (lf 1026922976333217816) (lf 3557072931) (lf 3557072931)) (node (lf 12027664488512300269574) (lf 8265105217603160948794) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029808136231) (lf 7674584199774221926408) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 131950455947288) (lf 1663115) (lf 1663115)) (node (lf 130303739125901) (lf 7527091331768779194412) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214727) (lf 1035940072937799756) (lf 5302214727) (lf 5302214727)) (node (lf 7583965233) (lf 882806691430170636) (lf 7583965233) (lf 7583965233))) (node (node (lf 5570224147) (lf 918836587893719098) (lf 5570224147) (lf 5570224147)) (node (lf 12550824083) (lf 1116987274044571692) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070630109380) (lf 134702523547656) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3195139) (lf 891813891356016662) (lf 3195139) (lf 3195139))) (node (node (lf 12550627475) (lf 1117015860944044039) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405495) (lf 1080989262411497524) (lf 106115691405495) (lf 106115691405495)) (node (lf 14161633435) (lf 1103492970520854566) (lf 14161633435) (lf 14161633435)) (node (lf 3326257) (lf 909828290939273254) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 6912598055) (lf 1080976068271767576) (lf 6912598055) (lf 6912598055)) (node (lf 14027382921) (lf 9150666026733141884986) (lf 14027382921) (lf 14027382921)) (node (lf 8121016421) (lf 7305703361494888349704) (lf 8121016421) (lf 8121016421))) (node (node (lf 385041) (lf 1035922479140667403) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 9150422824656682041388) (lf 4228243499) (lf 4228243499)) (node (lf 8781650092566125297862) (lf 1026937271729553492) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1666396739890462770) (lf 7231844334202947633172) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10182981044251920580612) (lf 963875882702389312) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015642841255) (lf 1008908577555300404) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610110881991) (lf 1103490769752735756) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244301) (lf 6125057710773940551712) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 1117019160754192486) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 8486340043499488362550) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967038159) (lf 134704134553680) (lf 14967038159) (lf 14967038159)) (node (lf 3195205) (lf 972878685991010346) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 3288637449) (lf 1035951066443415576) (lf 3288637449) (lf 3288637449)) (node (lf 13893214411) (lf 8486511185782886891584) (lf 13893214411) (lf 13893214411)) (node (lf 16175177933) (lf 8191327221019652587528) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695879) (lf 116553870114827) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 918828890439909420) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 1080981566769725526) (lf 14027432081) (lf 14027432081)) (node (lf 8523817079) (lf 855785094202769428) (lf 8523817079) (lf 8523817079))) (node (node (lf 118209782145171) (lf 1080976068271767563) (lf 118209782145171) (lf 118209782145171)) (node (lf 16644513974) (lf 105561572507700) (lf 16644513974) (lf 16644513974)) (node (lf 9076770979996205891734) (lf 134702523662358) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227927) (lf 828753601907441700) (lf 3227927) (lf 3227927))) (node (node (lf 53328528744465) (lf 954857684640038936) (lf 53328528744465) (lf 53328528744465)) (node (lf 15235326147) (lf 8486466144289054965814) (lf 15235326147) (lf 15235326147)) (node (lf 123709958062288) (lf 5903624711100845686792) (lf 123709958062288) (lf 123709958062288)) (node (lf 3391821) (lf 999903583229689918) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1368199) (lf 102263641554968) (lf 1368199) (lf 1368199)) (node (lf 837764100167843978) (lf 136347898544152) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 112713566560397) (lf 8265096220299510841420) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291535) (lf 8191020978444014092300) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9731940489) (lf 136348502523956) (lf 9731940489) (lf 9731940489)) (node (lf 864788446912544912) (lf 1008900881645305900) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1761491) (lf 1080989263351119972) (lf 1761491) (lf 1761491)) (node (lf 2039929) (lf 6493992586751244533782) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233353) (lf 1008923970718318599) (lf 48930482233353) (lf 48930482233353)) (node (lf 483373) (lf 116556688949300) (lf 483373) (lf 483373)) (node (lf 12691900407449987498008) (lf 1103473179177041956) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3277089) (lf 999900283352629284) (lf 3277089) (lf 3277089))) (node (node (lf 2885984291) (lf 7113965592) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 1116992771602710582) (lf 15369543875) (lf 15369543875)) (node (lf 1876069) (lf 7231799291609604079624) (lf 1876069) (lf 1876069)) (node (lf 3490135) (lf 1071978769453793374) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1106053) (lf 3506533) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 1116994970222805016) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 8486511182484352008250) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 6272640657369000624136) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017446539126980612) (lf 9060728856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 819749697295401004) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 8412679184486756958292) (lf 7449731143) (lf 7449731143)) (node (lf 132507191877809) (lf 1071957875780075532) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161191059) (lf 1026922978682372154) (lf 14161191059) (lf 14161191059)) (node (lf 11437260579116744491030) (lf 954863182198259764) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1098997070629994644) (lf 1103496267042521096) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3350935) (lf 7305766419586253045782) (lf 3350935) (lf 3350935))) (node (node (lf 10805747853) (lf 123153758814219) (lf 10805747853) (lf 10805747853)) (node (lf 106115691372703) (lf 1080990361923141684) (lf 106115691372703) (lf 106115691372703)) (node (lf 14094516378) (lf 134702523826218) (lf 14094516378) (lf 14094516378)) (node (lf 3473717) (lf 1071957877524906022) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 1008922871206674456) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564237449) (lf 7896161332227578953792) (lf 14564237449) (lf 14564237449)) (node (lf 991335) (lf 855785093397463048) (lf 991335) (lf 991335))) (node (node (lf 647215) (lf 1116987273641295883) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 7896071249239915102252) (lf 7449600047) (lf 7449600047)) (node (lf 53331750395921) (lf 9150666041026793046100) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007219) (lf 6493992585651732906004) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 1026926274868150283) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 1080966172666970164) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441649815) (lf 1103512759985618956) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162383) (lf 8191093047033168429088) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 136347495776267) (lf 6375858207) (lf 6375858207)) (node (lf 869299194036617376) (lf 8265006136212335362102) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332690018385) (lf 1103490773510832196) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211591) (lf 891813893100847152) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 1035953265466703896) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1026926275271098432) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 5903624713299868942348) (lf 15906480301) (lf 15906480301))) (node (node (lf 7600842271574581133446) (lf 123151745187851) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288702993) (lf 8486457131592242069548) (lf 3288702993) (lf 3288702993)) (node (lf 15101206673) (lf 1026943868799320160) (lf 15101206673) (lf 15101206673)) (node (lf 8523800679) (lf 7969849205141493235732) (lf 8523800679) (lf 8523800679))) (node (node (lf 963870385950048390) (lf 1008922871206674443) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228341811) (lf 1026932871938015284) (lf 4228341811) (lf 4228341811)) (node (lf 53332287348821) (lf 1103486372645683226) (lf 53332287348821) (lf 53332287348821)) (node (lf 3408153) (lf 8191102056431446442020) (lf 3408153) (lf 3408153))) (node (node (lf 10625756967207516225552) (lf 1035922479140667416) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161633475) (lf 8412724203990356328502) (lf 14161633475) (lf 14161633475)) (node (lf 123709555343520) (lf 828743704423596040) (lf 123709555343520) (lf 123709555343520)) (node (lf 3211601) (lf 972885284000301124) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1677860873) (lf 116557292929048) (lf 1677860873) (lf 1677860873)) (node (lf 26941055131661) (lf 918828887084269612) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323533) (lf 8265105227498765598796) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192058063) (lf 6272568601973985820684) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805715081) (lf 8456142859) (lf 10805715081) (lf 10805715081)) (node (lf 1080969475564880016) (lf 8855464070661142249516) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1728659) (lf 1080990362862747750) (lf 1728659) (lf 1728659)) (node (lf 136905708437688) (lf 7674584207470803320854) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1269787) (lf 1035945568885194763) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 117654858416180) (lf 1564735) (lf 1564735)) (node (lf 136903762043093) (lf 1103486373316771876) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260711) (lf 7969903257133114802212) (lf 3260711) (lf 3260711))) (node (node (lf 6644097059) (lf 837769590141796376) (lf 6644097059) (lf 6644097059)) (node (lf 15369609413) (lf 8265006138411358617658) (lf 15369609413) (lf 15369609413)) (node (lf 1099008066820260036) (lf 6051252706886319079432) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3277145) (lf 7969903274725300846660) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 8781623070961850581072) (lf 155653)) (node (lf 11476983971) (lf 1116992771199516696) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 9150449853951027707962) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 7969714090555602108424) (lf 1892455) (lf 1892455))) (node (node (lf 106507) (lf 125353386082328) (lf 106507) (lf 106507)) (node (lf 3020201997) (lf 1035922479140732972) (lf 3020201997) (lf 3020201997)) (node (lf 1062962225558880396) (lf 8486511192379956658252) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131957436039342) (lf 828752500785184780) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 14027202705) (lf 1008906381149601846) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 9150620983040286703660) (lf 3959873587) (lf 3959873587)) (node (lf 12544182333624451366932) (lf 1103458883646619656) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1999084) (lf 7305658333195195957270) (lf 1999084) (lf 1999084))) (node (node (lf 12550660251) (lf 117656804900950) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956087) (lf 1035951066443415604) (lf 69823350956087) (lf 69823350956087)) (node (lf 136904298930389) (lf 1103500666968145956) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260715) (lf 828759099599880230) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1138823) (lf 3391851) (lf 1138823) (lf 1138823)) (node (lf 1026915284114751620) (lf 1035933474257109016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503909063) (lf 8855464078357723643962) (lf 15503909063) (lf 15503909063)) (node (lf 1108016365720846534) (lf 7674593206973476683784) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 13758505101) (lf 864785690750451723) (lf 13758505101) (lf 13758505101)) (node (lf 1062946280693858444) (lf 7527109346167288709164) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040730831) (lf 8486511196778003169364) (lf 16040730831) (lf 16040730831)) (node (lf 132507124760752) (lf 828744804740546580) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14161240211) (lf 1116994971229945914) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091763) (lf 1080963973643681844) (lf 105015777091763) (lf 105015777091763)) (node (lf 47834326425623) (lf 1103469879031496716) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178761) (lf 8191327228716233981974) (lf 3178761) (lf 3178761))) (node (node (lf 10738630796) (lf 1117018061242564708) (lf 10738630796) (lf 10738630796)) (node (lf 864796144299327646) (lf 8456585268) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 12913288357932668993614) (lf 1103496269726875696) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3424567) (lf 8191291208715307974694) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 116556688949272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118760544960648) (lf 9150539929242110165056) (lf 118760544960648) (lf 118760544960648)) (node (lf 1621361844068073572) (lf 999900281473581064) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 1433745) (lf 102263641554996) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 8855301941074556616748) (lf 11745452199) (lf 11745452199)) (node (lf 14027448525) (lf 8486529212276024311894) (lf 14027448525) (lf 14027448525)) (node (lf 1859763) (lf 6494001592850987663380) (lf 1859763) (lf 1859763))) (node (node (lf 47832446984211) (lf 1116998269764829248) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076626847213796245654) (lf 963875879145439284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 1103478675661520916) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326223) (lf 855785095008075808) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 136348502573176) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 8412634131997808754742) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315872) (lf 6051162634893771505672) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162443) (lf 7969903263730184568880) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1105927) (lf 136348502523915) (lf 1105927) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 1080990361923141656) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495239061920104460) (lf 9150620994035402981440) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826572574823) (lf 828743704692031500) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5435957261) (lf 126450682724363) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 8486466138791496826924) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 9150666047623862812768) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 6125039690877872898070) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945346069) (lf 116555346771979) (lf 48929945346069) (lf 48929945346069)) (node (lf 102816351084699) (lf 963886874261880884) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426882073) (lf 1103478676466827296) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244315) (lf 7969786163542802956324) (lf 3244315) (lf 3244315))) (node (node (lf 123708011454623) (lf 105557411659800) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042021381) (lf 1026920779055136822) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181492323) (lf 8191020976244990836744) (lf 7181492323) (lf 7181492323)) (node (lf 3391829) (lf 1071965575314260038) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 954865381221548056) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 8486421110491804434490) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 6493992579054663139336) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155211) (lf 9060565016) (lf 1155211) (lf 1155211)) (node (lf 130304007577771) (lf 94566456131628) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465223) (lf 9150611993433217990732) (lf 5436465223) (lf 5436465223)) (node (lf 7584211025) (lf 828753600296828940) (lf 7584211025) (lf 7584211025))) (node (node (lf 1812111379) (lf 1116992771199516683) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 94566456573996) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 1103472077786349576) (lf 119311307530389) (lf 119311307530389)) (node (lf 1720444884563509310) (lf 7969759134248457289750) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1532059) (lf 1035951066443415563) (lf 1532059) (lf 1532059)) (node (lf 69823216672799) (lf 123153758814260) (lf 69823216672799) (lf 69823216672799)) (node (lf 14967005387) (lf 134702523793446) (lf 14967005387) (lf 14967005387)) (node (lf 3178801) (lf 855785095410728998) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204363) (lf 3539307) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 963882476215304216) (lf 1368103) (lf 1368103)) (node (lf 14564253893) (lf 9150620990736868098106) (lf 14564253893) (lf 14564253893)) (node (lf 1108016365720617126) (lf 7969759126551875895304) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13758734477) (lf 1008900880973791243) (lf 13758734477) (lf 13758734477)) (node (lf 4228259887) (lf 8412553061706957799468) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 1026937270387376212) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 8191029990041315360788) (lf 811091) (lf 811091))) (node (node (lf 46732801155093) (lf 954868679756480523) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 918836583665713204) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511405016791359471638) (lf 1103478675124649996) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326217) (lf 7674611231267590848538) (lf 3326217) (lf 3326217))) (node (node (lf 4228128799) (lf 1080990361923141643) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 7084387493895012302902) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 134703329247300) (lf 15101321431) (lf 15101321431)) (node (lf 3506497) (lf 8781650069469870669862) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 3288653833) (lf 1080981565829988376) (lf 3288653833) (lf 3288653833)) (node (lf 12175202411205714526218) (lf 8855401031261475225664) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1630363545428901930) (lf 8191246156226359771144) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695883) (lf 112155286732807) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 7896125292435443646508) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353743) (lf 1026938371241181270) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007269) (lf 8191102047635353419796) (lf 2007269) (lf 2007269))) (node (node (lf 84023517546408279848181766) (lf 105562445430848) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12886417590) (lf 105560230330420) (lf 12886417590) (lf 12886417590)) (node (lf 9076798002144061571270) (lf 1103469879702585366) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326229) (lf 8191246169420499304480) (lf 3326229) (lf 3326229))) (node (node (lf 14966579351) (lf 837764092583575576) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 8486457137089800208438) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179297) (lf 828739306377019400) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293515) (lf 882809992917844030) (lf 3293515) (lf 3293515)))) (node (node (node (lf 581639) (lf 9060122648) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 136347495776280) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323595) (lf 1080969472141819968) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438324327) (lf 7453151215494289850380) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288604689) (lf 9329000500) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607917) (lf 963864886713696300) (lf 132504104607917) (lf 132504104607917)) (node (lf 1745107) (lf 1035953267077333092) (lf 1745107) (lf 1745107)) (node (lf 16577781975) (lf 8191075027137100775446) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619751945) (lf 1117009265149542484) (lf 18143619751945) (lf 18143619751945)) (node (lf 102816283967642) (lf 116555346772020) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526963769369) (lf 1103492970118201376) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178785) (lf 891813892295540772) (lf 3178785) (lf 3178785))) (node (node (lf 123708011454609) (lf 123151745187864) (lf 123708011454609) (lf 123708011454609)) (node (lf 11953940565911115702276) (lf 1116992771199942710) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15504007363) (lf 6493929528659879837704) (lf 15504007363) (lf 15504007363)) (node (lf 3539285) (lf 1071971072872398928) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 3557138469) (lf 1035930175722176536) (lf 3557138469) (lf 3557138469)) (node (lf 12027736546106338197510) (lf 8412679170193105797178) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214782563297027211302) (lf 7969732104954111623176) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1155085) (lf 131948911722507) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 7822239236948668891180) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 9150666036628746534988) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792661942320) (lf 909828289194442764) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10134659219) (lf 954865384644313146) (lf 10134659219) (lf 10134659219)) (node (lf 1387137825643986964) (lf 837769590141796404) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1098997070630109332) (lf 1103486371437723656) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3227907) (lf 972878684648833046) (lf 3227907) (lf 3227907))) (node (node (lf 10805797013) (lf 1117015861950873696) (lf 10805797013) (lf 10805797013)) (node (lf 106115691405487) (lf 1117018059967332404) (lf 106115691405487) (lf 106115691405487)) (node (lf 14899888330) (lf 1103500667102363686) (lf 14899888330) (lf 14899888330)) (node (lf 3277107) (lf 936849888703545382) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (node (lf 6912663591) (lf 1117004865827602456) (lf 6912663591) (lf 6912663591)) (node (lf 14564253833) (lf 1080966173606936634) (lf 14564253833) (lf 14564253833)) (node (lf 843877) (lf 7969786148149640167432) (lf 843877) (lf 843877))) (node (node (lf 647185) (lf 94565113888779) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 837764097147093036) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 8855473099850629562452) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 7969714097152671875092) (lf 2023669) (lf 2023669))) (node (node (lf 14295408787) (lf 1008911876090232843) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841239) (lf 1026922976333217844) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653084887) (lf 1103492968776024076) (lf 135804653084887) (lf 135804653084887)) (node (lf 3260685) (lf 6493992592248802672672) (lf 3260685) (lf 3260685))) (node (node (lf 6375596059) (lf 126452897923174) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389089) (lf 8855274924974350483510) (lf 106115691389089) (lf 106115691389089)) (node (lf 14967038111) (lf 134704671424600) (lf 14967038111) (lf 14967038111)) (node (lf 3227973) (lf 7674728333653995716650) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 401445) (lf 1080987063388209176) (lf 401445) (lf 401445)) (node (lf 13758980291) (lf 1008911876761583680) (lf 13758980291) (lf 13758980291)) (node (lf 16175177901) (lf 8781623031379431981064) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433759) (lf 117656804573236) (lf 1433759) (lf 1433759)) (node (lf 3288719405) (lf 7896161321232462676012) (lf 3288719405) (lf 3288719405)) (node (lf 132506252353741) (lf 8486529217773582450784) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147495) (lf 891813891221798932) (lf 8121147495) (lf 8121147495))) (node (node (lf 118209782210711) (lf 1117004865827602443) (lf 118209782210711) (lf 118209782210711)) (node (lf 136352328261814) (lf 954875276826345524) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076798002144061472918) (lf 1103472078994309146) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3277079) (lf 7305658340891777351716) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293657) (lf 963864884028997656) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624729795) (lf 8855401025763917086774) (lf 13624729795) (lf 13624729795)) (node (lf 123709958062240) (lf 6051198663690790535176) (lf 123709958062240) (lf 123709958062240)) (node (lf 3457357) (lf 891820490707484740) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1630343) (lf 105557411430407) (lf 1630343) (lf 1630343)) (node (lf 837765199679471754) (lf 819749693805723692) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130305886871693) (lf 8412670172889455689804) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438291503) (lf 8781316788803793485836) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805715085) (lf 136347495333899) (lf 10805715085) (lf 10805715085)) (node (lf 1080969475564880044) (lf 8855446056262632734764) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430134467) (lf 1117018060370149476) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161176) (lf 828752501456273430) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10330573015638421454868) (lf 1008923973335646294) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 532533) (lf 1008923970718318644) (lf 532533) (lf 532533)) (node (lf 12691900407449987481624) (lf 1103475378200330276) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3326241) (lf 1071957877390688292) (lf 3326241) (lf 3326241))) (node (node (lf 3422855203) (lf 131948911951896) (lf 3422855203) (lf 3422855203)) (node (lf 117111747289283) (lf 7527136375461634375738) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778560549) (lf 7305586267904576503816) (lf 6778560549) (lf 6778560549)) (node (lf 3539287) (lf 7969876249829001691198) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 102263037575192) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893165251) (lf 1008908578226700346) (lf 13893165251) (lf 13893165251)) (node (lf 135805726941383) (lf 6494001586253917896712) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9887797121270329483274) (lf 94567060111404) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 792728653582860428) (lf 8855256905078282829868) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 8486466160781729382484) (lf 7449862223) (lf 7449862223)) (node (lf 132507057660081) (lf 5903633724897170210836) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403111059) (lf 1035930177937129530) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 963870381587218484) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761367) (lf 1103500665089097736) (lf 1761367) (lf 1761367)) (node (lf 3449251) (lf 7969849206241004863510) (lf 3449251) (lf 3449251))) (node (node (lf 87971266199692) (lf 1035953265466703883) (lf 87971266199692) (lf 87971266199692)) (node (lf 105015911309487) (lf 1117019159478976564) (lf 105015911309487) (lf 105015911309487)) (node (lf 122059885199514) (lf 134702523875376) (lf 122059885199514) (lf 122059885199514)) (node (lf 3506485) (lf 7969849215037097885734) (lf 3506485) (lf 3506485)))) (node (node (node (lf 872488965) (lf 3359091) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 1026937269984591896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564335753) (lf 8412670166292385923136) (lf 14564335753) (lf 14564335753)) (node (lf 8121098341) (lf 882806691161735176) (lf 8121098341) (lf 8121098341))) (node (node (lf 81605370723245044590002182) (lf 1116987274916986924) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 8265006130714777223212) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502292496) (lf 1117009264277127252) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023651) (lf 828752501322055700) (lf 2023651) (lf 2023651))) (node (node (lf 47830433718291) (lf 1035933476472012864) (lf 47830433718291) (lf 47830433718291)) (node (lf 135801968320663) (lf 1116994970222805044) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 1103464382010146836) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211535) (lf 6494001599448057430048) (lf 3211535) (lf 3211535))) (node (node (lf 10805829787) (lf 136348770959466) (lf 10805829787) (lf 10805829787)) (node (lf 106115624272048) (lf 8412580088802280210486) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332690018337) (lf 1103500669115629636) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227975) (lf 936849889374634032) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (node (lf 58827831877675) (lf 1080989262411497496) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 8855464081656258527296) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080994217999302828) (lf 6051198665889813790732) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1187857) (lf 123154631229492) (lf 1187857) (lf 1187857)) (node (lf 7583703085) (lf 8855392013067104190508) (lf 7583703085) (lf 7583703085)) (node (lf 16174948497) (lf 8855473106447699329120) (lf 16174948497) (lf 16174948497)) (node (lf 8523800663) (lf 8191246162823429537812) (lf 8523800663) (lf 8523800663))) (node (node (lf 963870386419851398) (lf 1026937272333533268) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 34638576050203) (lf 1035940071326974004) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426882133) (lf 1103492969715548186) (lf 66526426882133) (lf 66526426882133)) (node (lf 3490073) (lf 828755800930730020) (lf 3490073) (lf 3490073))) (node (node (lf 87046201075363972919787536) (lf 1080958476085461016) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235375299) (lf 8486511180285328752694) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 7010429355525432049672) (lf 1859683) (lf 1859683)) (node (lf 3244369) (lf 999906881764573252) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9739988966106397196292) (lf 117656804573208) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3020251173) (lf 954857684640104492) (lf 3020251173) (lf 3020251173)) (node (lf 130305886822541) (lf 8412679180088710447180) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192058031) (lf 6493929530858903093260) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456905) (lf 837769595309211702) (lf 11879456905) (lf 11879456905)) (node (lf 1080969475564863632) (lf 9150611975841031946284) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1744981) (lf 1117019159881777254) (lf 1744981) (lf 1744981)) (node (lf 1121531563521802424) (lf 7969732112650693017622) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10404224882845061103626) (lf 117654858416139) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356244535) (lf 1080981565829988404) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272279) (lf 1103489671851704356) (lf 15101272279) (lf 15101272279)) (node (lf 3309863) (lf 7969930278730879074340) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 864791188308672536) (lf 11208532131) (lf 11208532131)) (node (lf 13758931077) (lf 8412580091001303466042) (lf 13758931077) (lf 13758931077)) (node (lf 1099008066820260004) (lf 6125039683181291503624) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342681) (lf 8191291226307494019142) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 8781650096957661364312) (lf 286725)) (node (lf 12013854883) (lf 100064014286872) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 864793391492759610) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927779) (lf 8191075019440519381000) (lf 7449927779) (lf 7449927779))) (node (node (lf 221195) (lf 125351036649483) (lf 221195) (lf 221195)) (node (lf 11068262641749675245580) (lf 94565113954348) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1062963875027648652) (lf 9150593979034708475980) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1080995317645164718) (lf 7231862344203410636812) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7674638256168252833928) (lf 1035927978913873974) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691405347) (lf 1035922480751755308) (lf 3691405347) (lf 3691405347)) (node (lf 1531270608053633044) (lf 1103463281693196296) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 69826438225983) (lf 7969741119849947774998) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302683) (lf 1026943869403299936) (lf 1302683) (lf 1302683)) (node (lf 34638576148527) (lf 123152416636980) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711885013) (lf 1103512761596231716) (lf 16711885013) (lf 16711885013)) (node (lf 3309867) (lf 7305703377987562766374) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204359) (lf 3441003) (lf 1204359) (lf 1204359)) (node (lf 125355399856260) (lf 1080969471201902616) (lf 125355399856260) (lf 125355399856260)) (node (lf 127008023044291) (lf 9150611983537613340730) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720846502) (lf 7969741112153366380552) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112711552868493) (lf 918828887084204043) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 7822257251347178405932) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 8855446078252865290324) (lf 13893198023) (lf 13893198023)) (node (lf 132506990543024) (lf 7010438369321756573716) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 7748434236364146507923) (lf 1116994970222805003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 1116992771199516724) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641372183) (lf 1103472078054785036) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 7969732114849716273178) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 125352782102539) (lf 1302559) (lf 1302559)) (node (lf 864796144299262110) (lf 1117024657037197364) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 12913153249393488019486) (lf 1103500667773452336) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211583) (lf 8781587019075087368230) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 3288653861) (lf 1008923970718318616) (lf 3288653861) (lf 3288653861)) (node (lf 118761216065672) (lf 954868682575216704) (lf 118761216065672) (lf 118761216065672)) (node (lf 61030076604459) (lf 1071957875511640072) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695889) (lf 102263909990452) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 9150449846254446313516) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 1026938369899003990) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 828753600833699860) (lf 1728691) (lf 1728691))) (node (node (lf 84022336846697872777953286) (lf 1116998268757737483) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 1008911876090232884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 134702523645972) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178773) (lf 891813892027105312) (lf 3178773) (lf 3178773))) (node (node (lf 12819095707) (lf 136347898544139) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 8486421108292781178934) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457250336) (lf 6124949611188743929864) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195211) (lf 7969930285327948841008) (lf 3195211) (lf 3195211)))) (node (node (node (lf 73735) (lf 94567060045848) (lf 73735) (lf 73735)) (node (lf 102816082665643) (lf 1117019159478976536) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495237412451287052) (lf 1035933475868033088) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856897071) (lf 7010429357724455305228) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214731785) (lf 7113965575) (lf 2214731785) (lf 2214731785)) (node (lf 132503030849709) (lf 963864885371519020) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933443) (lf 1080987064327864416) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 828750302432985110) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619768329) (lf 1080980466318344203) (lf 18143619768329) (lf 18143619768329)) (node (lf 104466155454634) (lf 1008922871206674484) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526963769429) (lf 134702523744288) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 8781442902787499622436) (lf 3277083) (lf 3277083))) (node (node (lf 12953329809) (lf 112155286732824) (lf 12953329809) (lf 12953329809)) (node (lf 11953868503918561476612) (lf 8855473083357955145782) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15504023779) (lf 5903633718300100444168) (lf 15504023779) (lf 15504023779)) (node (lf 3424597) (lf 936859785516154954) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286731) (lf 3440993) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 963872580610506776) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687883331) (lf 8855392020763685584954) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029808365639) (lf 828752500516749320) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1269899) (lf 7113736203) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 6863008545114027376684) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 8855473095452583051340) (lf 6376005711) (lf 6376005711)) (node (lf 7584210993) (lf 7969759128750899150860) (lf 7584210993) (lf 7584210993))) (node (node (lf 1812127763) (lf 100064618856502) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 9150666019036560490540) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 1103473177297993736) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884026638398) (lf 7969786155846221561878) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 102815008776339) (lf 123152416636939) (lf 102815008776339) (lf 102815008776339)) (node (lf 96111964126363120197550110) (lf 1035953265466703924) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967005339) (lf 1103489671985922086) (lf 14967005339) (lf 14967005339)) (node (lf 3244337) (lf 882806693175001126) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3162479) (lf 1335435) (lf 1335435)) (node (lf 6912532515) (lf 1026932871938015256) (lf 6912532515) (lf 6912532515)) (node (lf 13356277897) (lf 1035930177333149754) (lf 13356277897) (lf 13356277897)) (node (lf 9076870067985174806694) (lf 8781415865796572561416) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046280383705464964) (lf 1026915282100977708) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 8486340038001930223660) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 8855464092651374805076) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 6125039689778361270292) (lf 811059) (lf 811059))) (node (node (lf 46732801122309) (lf 963875882433953856) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802102669479) (lf 954865381221548084) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 134702523580428) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178765) (lf 972878684917268506) (lf 3178765) (lf 3178765))) (node (node (lf 6375612447) (lf 1117019160485757030) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 8264979114614571089974) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321423) (lf 134703463465030) (lf 15101321423) (lf 15101321423)) (node (lf 3547567) (lf 7969786166841337839658) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (node (lf 401447) (lf 1117010363385823256) (lf 401447) (lf 401447)) (node (lf 99740291179273090748661770) (lf 9150548936441364922432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630361895557480490) (lf 7969903241739952013320) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1302663) (lf 112155286732811) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 918828889097732140) (lf 16040583343) (lf 16040583343)) (node (lf 15101206733) (lf 8855473100950141190230) (lf 15101206733) (lf 15101206733)) (node (lf 2007253) (lf 7969759133148945661972) (lf 2007253) (lf 2007253))) (node (node (lf 84023517546408279781031942) (lf 1026932871938015243) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136352328261814) (lf 1080969471201902644) (lf 136352328261814) (lf 136352328261814)) (node (lf 8191327264458147414166) (lf 1103472078725873686) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162391) (lf 8191327234213792120864) (lf 3162391) (lf 3162391))) (node (node (lf 14966841503) (lf 864785690750451736) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 8855392018564662329398) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 7969624018563054534664) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342667) (lf 891817192172601406) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122439) (lf 3489857547) (lf 1122439) (lf 1122439)) (node (lf 783720904639398026) (lf 1117024657037197336) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082829) (lf 1116998269160849472) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076833839) (lf 7674512144379207122956) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5436088337) (lf 131950455947316) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833297) (lf 8412724198492798189612) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916739) (lf 1117018059967381604) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 6125057705276382412822) (lf 16577781943) (lf 16577781943))) (node (node (lf 48930482233365) (lf 116557293273172) (lf 48930482233365) (lf 48930482233365)) (node (lf 532539) (lf 1080980466318344244) (lf 532539) (lf 532539)) (node (lf 12691792317210438565912) (lf 1103500666699710496) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3211553) (lf 936849888569327652) (lf 3211553) (lf 3211553))) (node (node (lf 1008911880453079184) (lf 125351036878872) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13758931139) (lf 100064014712886) (lf 13758931139) (lf 13758931139)) (node (lf 15504007331) (lf 828744803935240200) (lf 15504007331) (lf 15504007331)) (node (lf 3359063) (lf 999917876880851032) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548899) (lf 3424613) (lf 548899) (lf 548899)) (node (lf 6778363941) (lf 102261695397912) (lf 6778363941) (lf 6778363941)) (node (lf 12027736550504384708614) (lf 8855401027962940342330) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407143526599) (lf 8191093033839028895752) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9887652990688889487364) (lf 136348502523928) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304007577765) (lf 8412535047308448284716) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731147) (lf 1117004866230616140) (lf 7449731147) (lf 7449731147)) (node (lf 132507192107217) (lf 936849886958714892) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10403094675) (lf 963872583899070522) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 864791188308672564) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 1103489669972656136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3318163) (lf 999900282413105174) (lf 3318163) (lf 3318163))) (node (node (lf 10805797005) (lf 1117015860944044043) (lf 10805797005) (lf 10805797005)) (node (lf 106115691405471) (lf 125352782102580) (lf 106115691405471) (lf 106115691405471)) (node (lf 14899888282) (lf 1103512761730449446) (lf 14899888282) (lf 14899888282)) (node (lf 3391797) (lf 972878685722574886) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597603) (lf 3342703) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 112158642372632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564335813) (lf 1116994970625966138) (lf 14564335813) (lf 14564335813)) (node (lf 8121098343) (lf 8191147077034557440008) (lf 8121098343) (lf 8121098343))) (node (node (lf 385055) (lf 1080958476085461003) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 7527136367765052981292) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192783) (lf 9150621005030519259220) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007267) (lf 8191075026037589147668) (lf 2007267) (lf 2007267))) (node (node (lf 14295408773) (lf 1008911878976176192) (lf 14295408773) (lf 14295408773)) (node (lf 100617327796375) (lf 1035930175722176564) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881943) (lf 1103496267310956556) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293453) (lf 828752502127362080) (lf 3293453) (lf 3293453))) (node (node (lf 4228112407) (lf 126452293746699) (lf 4228112407) (lf 4228112407)) (node (lf 106115691323553) (lf 9150422830154240180278) (lf 106115691323553) (lf 106115691323553)) (node (lf 1008928926440472734) (lf 134705074077790) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3342661) (lf 7969903260431649685546) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (node (lf 303113) (lf 1117015860944044056) (lf 303113) (lf 303113)) (node (lf 13893198019) (lf 8855446067257749012544) (lf 13893198019) (lf 13893198019)) (node (lf 15906676941) (lf 5534689831825006821388) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695903) (lf 117653515960331) (lf 1695903) (lf 1695903)) (node (lf 7583703087) (lf 8265096202707324796972) (lf 7583703087) (lf 7583703087)) (node (lf 123709085556881) (lf 8855464099248444571744) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147479) (lf 972878684514615316) (lf 8121147479) (lf 8121147479))) (node (node (lf 819742003734659206) (lf 963886877550231636) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16644571321) (lf 963882476215304244) (lf 16644571321) (lf 16644571321)) (node (lf 9076798001593970114710) (lf 1103478676064174106) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293463) (lf 7674593222366639472676) (lf 3293463) (lf 3293463))) (node (node (lf 10625612834976808763408) (lf 1008900880973791256) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14161600707) (lf 9150548930943806783542) (lf 14161600707) (lf 14161600707)) (node (lf 123709957996704) (lf 6124985639985762959368) (lf 123709957996704) (lf 123709957996704)) (node (lf 3490125) (lf 909834889216999492) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122313) (lf 105562176487448) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 837764092583641132) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 8855392030659290234956) (lf 130306155323589) (lf 130306155323589)) (node (lf 110620845065368920025317422) (lf 6051207673089068548108) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456909) (lf 136348770959412) (lf 11879456909) (lf 11879456909)) (node (lf 1080961229026328720) (lf 9150593961442522431532) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134419) (lf 1117019159479009382) (lf 14430134419) (lf 14430134419)) (node (lf 136905775325369) (lf 7231862349700968775702) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10330573011789929414664) (lf 1026938371845161046) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 532525) (lf 1026938369496236084) (lf 532525) (lf 532525)) (node (lf 123709622509781) (lf 1103478676735262756) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211559) (lf 7969849213937586257956) (lf 3211559) (lf 3211559))) (node (node (lf 2886000675) (lf 136347495333912) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 7822284280641524072506) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 7969669054559328321544) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178841) (lf 7969885257028256448574) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 954868679756480536) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430036163) (lf 8855446063959214129210) (lf 14430036163) (lf 14430036163)) (node (lf 135805726941351) (lf 828753600028393480) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9731940485) (lf 94561490010123) (lf 9731940485) (lf 9731940485)) (node (lf 1062946280693907620) (lf 9150404810258172526636) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448523) (lf 8855401042256591503444) (lf 14027448523) (lf 14027448523)) (node (lf 132507124990160) (lf 6051207677487115059220) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 12013723795) (lf 1035930175722176523) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 1008906378532012084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232775721031) (lf 1103503963624030216) (lf 52232775721031) (lf 52232775721031)) (node (lf 3482023) (lf 8781505945485701529622) (lf 3482023) (lf 3482023))) (node (node (lf 10738679956) (lf 1080989262411497483) (lf 10738679956) (lf 10738679956)) (node (lf 105015911309471) (lf 126452293746740) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826911) (lf 1103486374122078256) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 8191246172719034187814) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409359877) (lf 3391859) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 1035944469373550616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118761216065732) (lf 8486457142587358347328) (lf 118761216065732) (lf 118761216065732)) (node (lf 925797) (lf 891813890416492552) (lf 925797) (lf 925797))) (node (node (lf 1187979) (lf 94566456066059) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 8412580083304722071596) (lf 11879702695) (lf 11879702695)) (node (lf 12396716465226540220432) (lf 8412724221582542372950) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023635) (lf 7305649324896429572116) (lf 2023635) (lf 2023635))) (node (node (lf 30238650343447) (lf 1035933474257109003) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 102263037575220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976631495) (lf 1103469879568367636) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244303) (lf 828753601639006240) (lf 3244303) (lf 3244303))) (node (node (lf 10805829783) (lf 8456585227) (lf 10805829783) (lf 10805829783)) (node (lf 106115624272032) (lf 8486367065097252634678) (lf 106115624272032) (lf 106115624272032)) (node (lf 53332689952801) (lf 1103512763877933126) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260743) (lf 972878686393663536) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 1117018059967332376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 9150611986836148224064) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 6124985642184786214924) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 125353386082356) (lf 1140957193) (lf 1140957193)) (node (lf 7583834161) (lf 9150539918246993887276) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353681) (lf 9150621011627589025888) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523800631) (lf 7674755343157132083220) (lf 8523800631) (lf 8523800631))) (node (node (lf 7896026205551422750854) (lf 1026937272601968724) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015911276715) (lf 112157300195380) (lf 105015911276715) (lf 105015911276715)) (node (lf 48934106603545) (lf 1103472079396962336) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522841) (lf 7969759141945038684196) (lf 3522841) (lf 3522841))) (node (node (lf 10625756967207516176400) (lf 1116987273641295896) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1613893) (lf 1008906380545622070) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 7305577260705321746440) (lf 6913040483) (lf 6913040483)) (node (lf 3260753) (lf 1071964475802632260) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9731907717) (lf 123151744958471) (lf 9731907717) (lf 9731907717)) (node (lf 24741897609229) (lf 963864884029063212) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027697860) (lf 8486466156383682871372) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 131957436235982) (lf 8781343810401557757964) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14026940553) (lf 864791193073483830) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 1026915281496997932) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1117024657037197418) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521802424) (lf 6494001593950499291158) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1270031589404983306) (lf 1080981565829988363) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 35738356244527) (lf 1117010363385823284) (lf 35738356244527) (lf 35738356244527)) (node (lf 136904298930391) (lf 1103490771363348516) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326247) (lf 8191291207615796346916) (lf 3326247) (lf 3326247))) (node (node (lf 11476967587) (lf 918834384642424856) (lf 11476967587) (lf 11476967587)) (node (lf 15369674949) (lf 8486367067296275890234) (lf 15369674949) (lf 15369674949)) (node (lf 1099004218327990436) (lf 6493974564656153624584) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162463) (lf 8191327255104513048646) (lf 3162463) (lf 3162463)))))))
set_option maxRecDepth 524288 in
private def p37312 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bf28c9c6e720c140260399008a3230b3c86e518f8ee2075a845c07100a2422a8c6c17303b1462e0df877b80e21dea0bec087021a05f28c4c47b0e09461e03881bf02ad1d4e03881bf0ea510a603a8428a30b16dc8c1c4f30b351ea640387a88f9f1eac3e751818e5e1d864288760a2ff042c0b08146a2fb00d4205517b811e07248b15179837e036a8bbc037081545d60fe8226a2e707f41125171884a154a890c4af22414076048901ca2df0b243444741895a18ba05ec7410179427e028806f213d45b602a902ca2d715f42ed516980aa323a8b3c051191d459608284a101b5458e08291618946036a8afc0fd010300a40108080a2bb432404d515b89b2176a3a9c75302ad44ae03881590ea7007c845473f80ce02f4033873f108a1d4c8958146a2b31a4425f5157875e075a8aac4d90d4d454e3dc8724a2a3019c04590c5226d453e3b187baa1ef43dc0ee514d879644b28a5c7bb0f8f214c3e350b181220af406d47bd85de036a39dc0bd2162052203ec0bd0e761cfc42888450e4a1ef403e80090825452619c83aaa28f03dc8a2c073057e036a890c2cd2241450e26a86a6a28343540ee513f8632434289ec4d301b544ee06382faa27300f404d51378916019c1e58414a26b019c20a5133817a1cec42887d9097d44c6033800900f91d163a280bca25f019c0b38148a25b191c228512b862e08f2894c5bf2045449e39487dca1f3059c87c51258e7602f241fc855107e1aca891c06700f944863108688a23f019c021807ca23b16fc26050a3817a428c0ee511ba1661d92853c019017a429c3894787900e1e1a88cc2c30d11445e03881cd0a6e05623dac8450f6944560ff82a08f871eac3e150c9a19202f2889c1ff04411cf639e80bca2230d74854c0bd215205f2887c3b906ad408e05e84c120461cea886c2c30d3d442e1d98348a2130ca41e050ad83fa42b286dc05f21b5441e3798352a20b045403881cb02ad440e03380df012e01f4880c7290e65097e1ae825ea1ff0d5c1a1483980e620e287ec2c1074d43ee044825e98030dc41ba8c00a1f3019c07381ab03ae051c87bd0b30ee143d603780532115322e0378053191543ce1768220a1e31f843d58738a1df1e1c4038736a1db03dc14a82f28e371c6c3f050eb857e08f2874c0c3019e42e2390c7210fd520e615f8838a1cf0a540d250e58b8a411e82386f49097213442547438e8602f23f9c7f3102a21823f2c8550fc9438e0f583c0a1c31b742d0870ca1bf071c1d5485790b2215c83d47498e92214c39350dd894a036a86dc1fd04411e0e13080bd214e1e0a3c0c8510f0143661b88a8ca1af07dc30982368ef321143bc50d58ee21ca64228728a1a7059c0eb50d180d202f4858814ea19f040c2e881ee8e63214c39850cd90a61e0a865c1eb0785432639d88510e5d431e0288053034543163e1871b817a1c6c3a250c38e7e02f2860c0bd082a1cfc85fc8450f7942f61e58527083542ee22f8a32a173014c04050b7812642d624f80da8f231e4405e50b3908a1d4a858c753108a1cfa3c8c741206e051a38bc7170f2142be3368a848e9f21443a75093817a424c39250ad859601cc194823c8ecf20cc3b350ab8362051a3b1c8530ec51ee642887b8a1531d8c853c8530e7942963b681d8a147424c3b650a181860bca84fc0f301011dee08a81568eab1d54419877aa13b1d3c4288724a1371dbc84cc8530e911df638b877ca12f216c412c8551049425607781d684571df405e87170e85088e11180210455424e428873aa123030c06283aaa11f01cc165883983fa08f238fc71f1071423601180370441422e07d8080a113133c34f43a58da6156437a43a3874a03541d150878d9e0fe42895085840e082436446f98d96161c37c50838a0642063f586f50e431c84427507fa0de1c8e3918856a0fb0294243507b8da61c323cbc8550f2d1c8e39188470de941e63319004a0ef1bac365834b0df941d636986f4a0e7080c01c50718b8a139440787e70a0541be36f870c8f4321643d0506d86ea2a0a835c4b50d3d41a60a1831ea0cf1ba436585810df1210642086b28fcf21343f3475d8e421d72832c3b30d49418e08082f2a0c31b2c37c505f83d6176a38ec71d0f4a0c7a82ec52920b71f8c3f7c8590fdd41661b4836b062209ba3ccc84d0f31415e1e0905585e20ba406d5053814a07a40d0505183ce02940d0504f8dca158c0a1852aa09b1adc382504b858a09ba824c5c3208f212c426880ea08b1b3428950438dbe0e1418e504189ca140281fc20103fe0db281ec36906da02440ff82c704dd323e0378c8b81fa0202644cc89191618c431e8c90991732543198c8e991332346458637191140ee0048005000212342918413029240e63df903790661d5281ac0cd01a600e2101c20104061b22819c0750df21b9c3748428a0631a7c35382c3205f12c406d4edd9dc23ab42918edc8dff1b9c37f502d81f640ae03780808fff21443ff47018b121c02814c6cb0e01409e1dc82faa04b12f43dc902390a21f622aac2c30d0d153e2aa86bf0a9d408636c856d0de9407e35c8704a03b0b24138501b8cb61c1280cc6c70d7e07140e38342a02f132426d80daa02b1c2c809c8472023216442b500f8dae159437a500d8d861afc3158625059a08f2805c6d90de913c627784f10071402610282c50489) (ReplayFast.packedGroup 6 0x258c2c9925a90c713ac28a45938ad6222a041c08321064902041c97b0b2626343829227123e218c0418087010a23941ba8379127e22cc92e818d1ab6165c6918397072a16bc05180daa10725ec4db86d3011602244d586630c9a208c42f87090b3e165c31e899d0cb24924459497b825226dc36984e309da13cc4b1897b0aba420a92fc9ab0c9b198c326525d86f606341b486bb0e0948ae0f583be8b2704a42c989630ace022c044925d136e164c4b1856720e9411641087d08b2713b42c989b70da62394445856d0dea213c40983710b86247c7fdc59f1e6306342cb45938b2615b44454e8187fe41122c9d25f12c626dc04292611e62167c2d085bf12f6164c27685970a2206640ca8e808b27021c04585790b253cc625a89b70da648ac37a45939ff63cc42c98512a4c3497c4b183df24c2498e2768512a4c3497c4b184b5136e1b4c2bc888b12f61684807922b9092211c41290110e12197c34689ad24561a7a92fc567136e1b4c37a81290116022492ec8490fca209428186ad0c9e26aa92dd075136d496616383a6a4af1e543ed46a9901a203c3f2884b0a061aa437a525583aa1722929c1370a3149462f585e90071493e27685948f7b0b9c3de524d8d6a1c12925c1e903c6036a924c373031a247a923c5830ba5491617683c0a4870bb43515241935a48fe32a9234a47b0b2491dc1ff04dd48e60458085246548de0458089245148d6459837911c948ce25c8464a46307441df522f90961bd2916c4a309be036a915c08b011219444ce89ab24531784327522786e22392912c2c706c6437a911c08b092e2052910c08d01ea036a90fc01f04410e461ae8390a43b017c113521b8e621eea8b0c1c30206458290cc0690a4e211481c814ea42f011403480e1012e20f43a7872ea42b1b34113521380861054908d1532245483e2528682a41b16cc905c4f30b29121632d8484a413031c0628684a37f025c8df81d8a40f07140ab5205836e0c640a3520389e616b42ca520181ca0124231809aa3ff06fc1db81eea3f30b0c8fc51fd806a046408d842923f7185c30e86c8a3f31a6c17d51f78d9e1c128fac08d034547ce1ec83d70d9147c604482b32221454614c9150a3df0de409851ed895a10a28f5c48f102947a603881cb01b5479e2e781eea3cb00f423191e3a24647868808098a3bf07340ab51dd803e40aa8edc1cb05820ecc19583a0a3b30b0c179517980e245e28ebc69d0e09475615a90c2a3a7194c38251d186ba06cc0c151cf874e0ea48e6c30b06d9472e1cb80daa3930b040e79162a38f073c81751c58af213ac84351c38b8212f28e0c3c7082546460e58071232146fe398876e802f005c20a51bd86760cd4364502f859e40ba8ddc74b0e6546e686a81d8a36b1d2c39891b4a36f118c04c51b582620de404b51b3806e089a8d8c5c103b146be3aa8236a35b1b2c38251ab8a4e053a852c815214946a627f8132a34f05248d2d11b02fd468e1e68428a3430d641d0519f8a3a1814214429b85361c128cec6cb06a1466e02a902aa2ff0c5c1a651658c1a45761e38414a2b31284214515188f602ba8a6c4af01b544e626886a6a26b0b3c1d4504d87f6195c82685fa87a703e423c80ae87a30f4c1e886c8a25f016c14d847d015d44b60da8814a24b014c815511d9026170a881c34702b1435e1b88130868f1bc41a0433f867e1b041a3473f80e61cfa85ec08522b942e60789158a067124c8a8425f8112097a42cc0eb09792156247911c90a7022c896485181164532426c06d21ad211624a90bc9087021488148418d9640ca41ec1ab22fd20ee03a9164906f06ac8974835891a44d2419c08522711c0636587008137021404d4261811209820bfc08702fd060e0438182882f01b420b441580da105204bc085012d113e045844e882701b4209441b80da106a20cc06d083106060438180846f01ac11b414f80d2053a0a4c0690291052e034814a829b01a40a6414780d2051a226c08b089902660428098813b021404e426581120992228c08b08a1098e0448262905f01c485c4829909a210240fc84d103d1fc642687f08f4b21343d24817909a205a3e9c8550fa51c5642287148ff321143fc474b908a1d2a40ac85122491c4642887108f8b214441747af90a21f123cfc7af0f3d1e2e3d7878a8ebf1ebc3af4813902a204a3f5c8150fd51f5e40a87d6904720ec41447d590761f5240cc83b10311c6642c87189043216441147ab8f5620da404c7ab10111ff63d587fc8fc31eac3f047b78f561eda403c807106920164038820861320cc18447fb906620123d9c8330ff51dce41987728e27214c389479590a61eca359c8430d651c6641e86b286131e5418440198e32006238ac71500311c4e38980188e231c4400c519986ba06cc159838ea157043c03490aaa32f06a40be50eb80e643aa8cac6e70df1412e048904a8dff1b2c37f40af811a02ba2fec6cd0bf908f6039823c88b3024c22c424580e60912120c073048108fe039823e848701cc1214275812209d2136c09104d909be048826e84e302441384273812209ca28ac6cf0a29055e038815682bb01c40ae415f80e2057a0adc07102b5056603881588bf71b342fd46038d9a180a2ffc6cd0bfd180636686008a371b3c28d45178d9e145a289c6cf0a25146636785188df71b2c37d46fd8d96)) (q (ReplayFast.packedGroup 6 0x34c2c085b71fa6400c2c3855900de009c00d9383270a0d2c9be8139028637944ab812d11a94e1606780d30b6e03040378027003607bc7038161027237929c1c2511d9b01cc038806f004e006c7148f0902c604e4766500381a6034403a80730c0a1a1c7d6cffd1f3e18247d64ffd8c1a182c8014fa580ea01cc7fe860d1f494e064a4837511f14df603a8073120a240c48789070dba18b42e1865f24d749ac405537780ea3f8a7e9c55901a6033c440889b26ee26b443886fb0d821ba42db8fd306f64df27e9cfd3071221cc9bfc18d06d14df688e906ea6f7447438653779136220437b855926d621dc1a588710dbe4ddc9bcc709223b4474430537780ea01cc32f862d11122236336888ca6eb06340cf5361a6c2413a9b9c23511114dc66fe824f1bfd4dbe12882591e79237e1b88872915f237c44e8215043222ba48ac915118a04b44394eaf80e601bc75782511ba54db66ec82511d894dae1ba886ca1e723241b88910a0b714ac82d85009eaf006c01490f30699384e7ab82511c253d1e03a807100de3c4c71f81671e8d4da612682491ec14d9e03a807326cb179c3154fbb80ea01bc71f824d1f754d8e00d8029044d4d863f7880aa6bf13949ae905b209d4d760969260a6b740ac9acc021047944c639587bf2262104a9abc27526ab0c2c1b45353838a14ec0ac53518a2604e29a7c48b08ba1f2622683e70f6a1f228a4c0d7018e07ba87dc2cb22911f3606380c50d111e1e842823c8ed3113c33b88070f99001e1ae827b000e060c002801321f5001e3b487670f0e1cd412f8007012d43ee15490faa69b06c4087814ea6970ed41b3534987ba1b229a3c2b1046d4c2e030840b0a22111a3c4c1210a86057a170c1b7029d0b6e045864703ee0b6c1308789219a1eac39e82e10ced0b6e16e82db261619da9a2c37516754d0e25583dd08b14d0692585d6a67f05641a448df842e085446f4ebf9d7e3b042918e9ea67b01c40ac802d01b54cee039823f005e036a99cc4eb266f1bc43645159888a456422453358b0e421a999c1c125314cc632490970e114cbe0d0819f00b202ba996c5e70bf54cae3eb881aa6531bc42a653278cb602b4150517d87e6100c01c48c7803e45f2451cf831f26191c7cd48a19142231c45153258fc61fbc29553238b024bb2990c093011e166298fc6e70df54c760a18f16a63700bc11e48a186e6228298cc4cf0bb54c5e35987eb0a014c563f586b291430dc44505313811a0074048802f044e0a8a988c5830a254c26046808f2611231e1bc88c6a2e31bb48b8530f8aee218a986c6792617201c3a1530983d60682983c13903454c16049808f25f941a63729068a60713942af8502a603023497fc08f03414bf6276859aa5f700740178220a5f3218440985c6a5ef485415152f585464bce00e802f044d1c7638e885ca51b0f2c94652f18126023c8c15101807a448c8808832a5df00b40648156a5db1ba437e52eb90522172974c2c5040a08fa973d11f25cb42740a352e3857e4b62970c05d015d4b7e105820d0d914b76364820d06d94b6e04482a90e854b660fe823ea5af16dc06184e08837124c1e5841b2296114296ac5cd0b6d4b4e08284e0a5a304041dc82f2a59f184c20c52cd821e1cea965c08b092a2052964c2b70376430a963c059258b03dc14580aea5871b6c38552c182024afe0e080daa57b11c438252bb82024ae60e180daa56f0af413752b5857a0a24959c1ff04d9215e42b88468d5701c435552b189e63cc2957c5e10bed4aae94c80db011e0db21aac3550dd207049555211a422104a956ce7102d6395a955c1ef0afe4aa61a686fc8d5701d42a74323820603d4737431b86361aac191517f876a45fa953c03d08be026287dc27b21f54a9602f8138a1f7025c87790faa547188412252a1818a07ba94fc1b1021e060a94ec2c105e54a6e075848b0e7546a602691a8a533024416380daa52f0b2c11e529589fe15ba3a4c4ff0e92448a949c36107454a46085810f1cb11d263a48132a51f11ec057865509c14a3638987268e7701a439d528b80c600e2944c5ed250f1bbc36452858936182420a5283838a04740af5281857e0bda93fc3a706c2473a93ec29905fb03dc05742f585fa031417a527b87260c2c1b3507f871241fa93cc0ad034949d693a92778c8618fc5ca5275974e19045c9527385820eaa934d269078549c62ad8fa8a4df49842d0926d8fc649ae8088708956b2cfc1bc8ab4a4630dec9185269a392176a933c2351f1949962ad9070a4c313942ad8502936313944d8525f8ab648fe2d090e1246b17144dbc81310c126c62ad90e10a061f9e3f3885c935b1bac37d49ab89e6165a4cec6630e15254627690868107020c4d886cb12a21c124b1c2c7075125464a8899d0cb248d24a8d23f135a26dc0458089246a196c4d589510c9a20ac3eb8962931b16bc22c4963810626c404580852472119c4c683df07c6258c2c49262a4bb1614913523f810626c4365923f0e09496e32886a6a49303e40575241a0c21af42fe522789da1452041c0830c822672841c4e50fca1402041c083109220946ad89b701160224328925f1359356e36687049a470ed41b4497b815a24fe0c681a2923f1bc42ab48b38de20d0a2c9d0450c99020e04188b30b2623961ff851a91670e944db488b8202174c0e190308b27) (q (ReplayFast.packedGroup 6 0x144c46dc6bf20c1232e475942d113e232c32188f49197022c0428089119623ec416882b0f161f5c143821711c2195c4678465247212d446d81eb0b12176a47dc08b0112193447d48cb86ee232aa16c6590caa238431f88f0a8570afc12154298066007c113407d80fa000c0089210a84f0c9c120542583fa0902a11c8150022104aa10c6ef068a507e362862aa83b1b1c1a24355876a0d52a0dc3b90d0150661e384168d0712ac1648682a68f07dc9a349e586e20dbc4f2541787c64abaa0ac10502021762a09c6ef0bce1892a08c0fd05f5503e3788547068940be03780f3205d50362e084c0a81713b42cb54098bde00e2a03cb95280b0dc461353e187921174226504b840a412a9d6d3ad049a4f82a01c04f0bea0fa2a00c2f30caa0bea340c10105e64f4417d467f8cfe036434053ff857e08fa9fed11b0305408e15680f10d26408a92bc4630092039424683c724ae47043dd90bf0f2a1f741f385690979495e231804901ca157c2b183e724ae12f29fdc55f0ac6159465453f9a17e104a9fbd3f512b215844ab53f58ace15744ba53f3910201d4038855b0ace21f444b854f0b3e219a9f8c6b90d6a155a9f7c7230e114fb60d580ed0e754fae4338896a7d3204c3d653e78d8e0d229f2c31912054f8e0dc852702914f861248f62a7bf038404c53dd88c202627abc04501c23d5a9edc07500e61bb431553d98dda155a9ebc28301354f5603a80710d861af42ab53d38dae1bd29e8c6550e094f3e0b481ab03b94f36013801b0d9e04e29aac18d26a907ee1b8892483f307ec0fc8718a7971efc85f9037218600340a453c98bce17f29e3c6c30d7a154a9e2d2230e4918b63e387768c5318b435e8628a787033c06081eea6cf1bb49b353c18da61c229dfc65b015a121a9dbc7052717034c0158e06a59b0f2c22649a183624b3210dc8b911e6086c4d0537d909e07448ddc8130b893e9606780c103de416a7abc099237604ca703c65308b125869b5887690f3161c09c4867a76e16049db85871c0e21e44b0816302ce033c43380c103de009c00d81391d5d381e4b080cf10ce030443c81ef276e034c0388e070b6e3bb2703c07300e2009c00d816d0b0e04e41288ea092c3033c43380c103de034c0378e0710f24edc2c3937c90f34edc7d286cb1102161c03a806f096a110c43c83fb110a474c31f889290f300ac00d8879081612e444986510e09219e9db85591f4a12d403a806f0056006c4b0938b069622044368871060216042c3844310fa21ec1ef84e50dca14043f187e5101a219c43c840b0972224c32886a71eae17f42ee871890cf009c00d813910da0de42e2886703a249e29c5c9610df61b9c9c8888926ee01cc3068f98a71319442fd50e78086448c1f487950e4d429e17683c2a0b701c4037938a9dcb486c04c4961a76e3e9425a86cb00ea01bc013801b277a16042c3844307be258409c905b214e0964039807121ce3a8477f816d07723b92873c07302ce058c75783b91d89429e039806f004e006c09c80710052375c6f581611bfa0ee43828e1d04aa38242fc8226a0b74ef49db85810b0e01d40378fa5096a110c1ef89610dee0944127824b004e006c09c807500de00a482d90a71bb2377c6ea83b30c1a089c6ee93670632241a853d05b01a6033c0b090a70b6e4e22853c0d3019e01bc1dc8e078b6e381a82dc027003604e4038806f005237b46f483b921ce0882766c079214d25869db85590df61b44373939126ee3b34306890712c225e4272814320b54ef6375834b0df54eee11393b98cb21c129dbcfa5096a4ed603a806f088d4ece0968508a76301cc038816b02e63b929d7c5231ddd484e1e39212a75b3d541298f86a7571ba49cf53a986ea234247fc37511fd4e9e12382491c694e5606980cf00ea01c49ca85b6a74b09340b88ebaa74737b40b28dd8a74301cc038806f274237ac0b88ea0a74301cc037816b02ca375a9cfc07500e213ac2a9539b92c208d4480539181a6033c37485b69f4b4e447d280d3019e16dc03880750dd24e562798552a7233e949ca93911bf201cc1288fa8a72b3e949c8939527354e763ca83e6a73737e4038807304a23c229ccc905046a262a9b9d37310e14e569c885231f4a37e4039807504a23e7a6fcc07500e201bc7298df90a4639329c8cfa527224e5403880750a9e4e641a58903046a464c4bc539980e23e9403a854f125e4e5e1ba88d4a72b01c403a854f00e601bc7d48e291e1205ac43e53919f4a4e4403880750a9e01cc7f78fe31e2e3e6429186fd0dce1bac9c9c979046a240a9c8c0d3019e4bb42db538f9c8605a46f7538b9d624e2c6ed807100de4e360b08deea71701c4758806f1c013ac6758816702da3a92758ceb102c63b9a9c1c2370eaa053a801c027003604e27e9c1671e953796038806f1bf237947034fa59fa6034c06780c10b02161c2db8ecd1f4a4df480181ef07724e0c9c4c06f049e38da9bec0cf01a616dc013801b027201c403793831bf237960b08de4a00701bc9c18e069f4b400c7e98587019e034c2c085b71d9a1b2c03a89ad263e4df47d28ffd270f1a5c38253859c8a3c5c0b18ed8a6fb033c06985b700e24e12801cfd3019e034c2c085b700e2400c9be89ad263e4e16483931d12f14df606780d30b0216dc7e985871d9a01bc038937d04a237e29bec6f7019e) (ReplayFast.packedGroup 6 0x3f44c15493861649ec1c986eb0696412c1a0428587c60a12a48c3771681523e1cf9298a8db168438451198fae1f52886d10d0d4d180688c86a6880f51b4229818d0faa165c36186c7207a0da430082c708e6101c13781a1014a00a4999548d8616522e3778344a9131ba4830548789e64ca2a42c37916a1520e585948186f22e8aa3fc379157d4c1e1bb8b4c814b0294983547d89aa175aa3dc6ed084a1532a3cc4d10d3d42be8578a8ca657119c99585f6a8ef16248305349a0822dea1edc3db269151d69e486290d4a504c41c46498aba159c65f45e58bca19b43244ab9820a0bca447c4d90d3d20ae1ba837915711f5e44788950fa206349834285904e20ac40b87d7282e0a1423354738956036aa38c30b07260da2561c3791585223e0198035111d41ae32f906aa8df45f42fd546d89f651ae0c98596a8d3127c22c50718b4241c2a33ccd90ab6332aa32c3e3208150c6a188ba4a8c70f542538458a8c31b1c1b4545f887e015c22352c1831a4b02469c8d30a9d5176373862ea8b71bb43175459812613c42898515079e04d401c545781ae0ea2202c40524a548be369922ea8ab0dc46015453838e0e9aa28cb3306de2d1aa27c371180951361b88c06a89705ec0d0544986ea317aa23c12d14dd51161808314a88713542e9544186ae35e2a1fc6df070a1c2aa1ec035004604e2a1dc185034150e63f5881aa86f1bb431254358d861af42a6543387f64cb2a18c385164550be3588502a85b12ac34254278bce4f5a9f0c6db0cca1c229efc10505f54f5e373862499bb198c3368cdca757198c3368b9aa6b713dc364535389ee054c48f534f80c6089a99cc0f122654bde0118226a5af0bb43535081a102142296ac4d1277d4b3e1b78b3e90af215c37a52c98b12174a960d01f0b2d4a8e0318486a51f1c8c870464d8c9a198c940c82310be1c2a937c829104d48e633292c2a46f06f406d521985da252a903c2bd05f547fe10282c504e947f62188628a3e30d4c1df51e58ac228e2269c4d307fa121a8dfc2c90d0946de2b3855b16fd1da624b8768800f0ab4003507f8dbe41fa8c6c0e1237d45460d991f0a27303aca0651358e064bda898c0eb226143ee1e4934ea06701ac964502f81ce4632796c6dd24dd3cae25192d6937f06e490c439185660e424dcc4af23f9269e24890b8933f03ac819499b811a40ba4c7c10123fd262602393d693070afc9ad497f836a060a4bec6cf267125c607c928e92cf126c967496581ca46da4adc2c12581254e0e192d4929f011404b494b8ca644e24a0c0e523c9097e159825e90ab03bc42a4853892e214a428c49310a1213615a884c908b01b44224843807a210a103c207284d24ee24593e0926b01149ef4931837e0562490c1cb21f523c608e9352917f03f494048b7859a4a8a45ac38520dd22c60e791349157047490348a981f2454241ec069107920ce06f8832914b15ec9d547d18fa22254057489f88b213b41e78518912b0084011888f84de036422c4869831a16623eac18d0b2e1b1c1b647d1818a031c137803708b10a1e3e887d5050d204625882c901b51f561bc87d5113e022c0428811116e19444589237104e20ac42587d708ce0f7c1f188a909da144c43485790b0e22ac80788ba9023227c04580850cb219544cf9237104e20ac42587d708ce0f7c1f1896709da144c44a85790b0e25fc80789c28fab26e432a88b48fa30a1c44f80870116022445288bf0b3e248444787d10faa4044408837911e222d40c68931131e12e42e381d103420a4c05180a91e563cb4254928e9263167c2d681eb137e25f40d086dd05321c341bd90e2925b12e42e1488f914a022c490889f010a48e4232898f096a223c82f48bf850e22fc490c8a506ea250245fc287114a227c45f898f24721f4480888f1031a4ac42cb86c706d20dec4be90e1137d23c61b8892091970b4c1e048bf850e223c456c1eb0ba9223e452858312ca16242be89bb111e25f4453c78b0e42403a452c89f011602141bc8375114a196445f882b0fae48e4233846507be12d445688f107c6232c470895b24c6229c31e8996919724d4923892c915b227c1bc8375114a196445f882b0fae48e4411885f0b3e22b44a586630e1224d436e85ad126122fe0458089246e19344d348ad913e0de41ba88a50cb2022c042882b10461f5c42f923908ce119425a88bf0cc622b44cd48bf917e18fc4c448bf8b3e22b438493c10dba22fc453905e917f16b44c148ad91960f8c0f589710b06176a452c08b010a022445f88a50cc6193441588230fae217c91c8465115a12d40f585db0bae16242cf93c1117523c649d898911c307ac2eb48d7831a502a467c1fd0479232e45f8659134d229e2c4898907c6161c4ad489f913e196432b88a6913f227c4a7865b06f222c244fc63f113e232c3298379116d232e44f88a786f2229a44fc6550cb6254a410c30b06811e2e0969302850f1e2c47882871042233c32d889e904350b446b88e10116021423287d11042232aa16c2870f161a4c47848d78f1623c41438659113f0b7444f48d3a652462a465d23711d520b62bc85128f1723ac32888e1246e20ac3eb808b010a194c467846707c6234c1ef8827109613b428985590b0e15e447a93d311ad0a1e0428089119623c432a8651113e23ac4709237105a1e2c10b828691f7)))) (q (q (ReplayFast.packedGroup 6 0xdd4a814ac5958a2d3a935c6dd0cc649ac2e255058dba1b7c5e854f1833e53b406a81c120b14a0694092a18bc2192a91cd0e115d248e4572513d86ea318a3e8c6cb031a44f43e886e9256213cc2d9859b25ba11641898023079e549ca6d8138a27b0634365913d0dd24bc495884f30b6a167c2cd886708aa4b7418594f301562b2495081a0a5bb4b74a5f513d831a44f436394bf004213ec27695168fa31f44a7347d7831a1f5c2cc54e7831a3cc42cd94d72a251f4627687d0a27b06342cd8f3108a6535c2db43f587ea53ca562c37915891316262913ca29b01d48a6547f880e41b297ec18d25f941b6836947f169153960c694fe95872b0c983506d86ee41b2a70c34d264552ce3539169088547ce8f98428a93f00840198a7aa933067ca4bc1a1264b016409c4acf859a1e1a391c4e52649101e826840688cb031c2db4407831a541420394d708ca1c8c5674465aa0a101c232818d2a321b34a4b86e909e616cc364859b06262a72a4bc18d29ae16dc06680d9018e12a482c932f0b360ed435f86faa7832c4c4d88aeaa02b405437a53618242056a97cd3610b8541ae06b84e09613203442d8b0899c313d43644befa1321eea584c6dd0b4241aa57ac5a127c11f460c687d08e47063423295052a320c2c39194b2959f258c36383130b3612a454ec459004629ee09c952692c70db44b183689097100c2ff482b84220f7c30147d18d8e1c8e27d94bf0042545a2e3c66119c111960c69505209a536423285c7174e2e2c5b084b917462a2c5d584070cc6167c3919471164e2b4c42f871f05ba1a52391c465293e171e2e39505031a4134a6c8465080e167c3e894711056159c4258a7b0e462d8c59484b90db24122391c6d30e46539a53dd47116be2fbca92484b831a54645d486d30e462e8483d94a327820dec5678b9a9057190c5b747d18b3e1f440e89499260e29eca8184b925f2539a3e8d4d703424cbc04680c5018e41648e787d12309171ea82846516ce525c0c6882b0b8e2174425846528e2402c58f482b88ca52722e3d50529b211945c48b87080e54e45c64465a09a5414a6c818d105651c4203859f153a53941bc8adf16162b445898b0f153e12e4569885b10c21f4c40985c30b8e156c0e88aeb034213cc04a859b08961192569c6630dbe1c22567c36b06d2197c82586c70d8218bca31859a953b54140c6882b080e167ca38904d29b22bd41bc94f10ace2b3c54e8b090db21bd4423884f2022204ca7385c309722b4a584ca9329c22a8254ecacf2a322a7458886d90dea211c808906f2782528c1bd865f16060dac1b4904b0d82189a567cbef16122b3ca92c4b9209153c63218adc95eb53641bc864315e920ae41594a095930ea482c4ab789521162415c18d209a5414203859f2a4a2af4a78837b1056159c564907b06ea0de44308ab7158a204c49654f1831a535c1b5836901221b1ca78859aaa4b546432893892a4a100c1f986c706220c4c81a84590b35101e0c684070b3154ee2cf92b0aa73167ca7355298dda54a2a9bc56913bd54d62128446aa671c443d883e8aa63179c2ff552f884a50daa96c651279154ae3288602aa5310943154acb86f22b2a824d0490de9549e0cf81a301ea02baa92d519207a17f2943c6cd0bce4a1aa91c37b29815486a50949eaa3f20aca8a54b1a9622dc2a8ec31106cd546e18086d90639546636285eb297d545e09c94feaa2b29f41bb8b42a95318eca5454d78192535aa89c4a90b6d0096047802529f55446a798366aa1f00a4107826b01b554362d0935eaa17023c01794be8dab1b4c36c86d517d554260ac833eaa0b0ffca82549186ee29d253dd49114f5541e53f837716895416276930511ae0634289859b29ae12a42bc85b6aa0301bc03a80c101a65402a81ca8906ee2d3aa80c4e1088553fea7683690382067aa7ec6430c762e6aa7dc36906d60244a7954f9811e02441b554f7817e03240f79300a9eb0624a5f54f386220c4c01c51f5811e47d294dc08b253553c682c836b018a1f440f781a0a9df036406382f6a9db067c0d180f503dd53ae12d836aa9c3198c25c94e0a9d30f3c22c54e78cc64f02a72c37915ed538e2c388faa9c344749e0482d89d620b2a6fc1e70781537632891ac8a171afc2859060a67f0e4c185933ea9b713ac2bd8512a9b319446ad54d781aa073c82c54d5859a18aaa19c65728652af61bc83751579534e1668684a9a31bac185836706d2412c0c28189267d533e0d1819f0fa2114c91054cd8252532e0e8819ea0e3156c83844078faa1f5c32b840697df1b4c36c8bee95870dd456154c98ca646b2a63c38521c1527ea4f8b50a98b1bbc2f786c8a987075487254c1a0960d9aa5fc36d06d20b1c13754bd8ca647daa5dc30b12f9446646b9118a973136492354b78ca24cb2a5ac30b073a0d9a961c4ed00c6017c28c45e58cda179484b92c2a9671b2c18586eb0d9152c61bc8adea487195492154018d3e500435254af8bca425ca515307a60e2a1aa56c8070f8152ae1bc8af8a9532d2c1bb8a84a94f1b0411e862ea94b04b4281506b8e1241ac2e14b0d974a0de458654a186ea5282a4ed49d168d528e33686db0e1152861bc8ac6a93f0ddc545549d86ee2a02a4dd49915930dd41bc8ac8a9332a341bb8b52a92f15ac4f654958d6a1adc3125119a582195432991189307) (ReplayFast.packedGroup 6 0x29483d8455212d2f5e96e8ae317ad4bc616083a8a5bb1c3c31e8ac5aa2e2b12947c6ef0c4d2b2656481a08e1f02943878313251e548495ec1eb23030634a4c4ac98e0a11ec2eb445586160c4c35d86c7014a0d640c68f310b3616c4049845502be2b2406894f306a2526401d80ab0b9a173c74c92bd1fd63c547978fdb12ca460494f528f814a1b04a3b526f869a1bea54ec3130d8e02940c68f310b3616bc54e522f803a04e48fa51f18d821624954516b8afa456a387c0a520f61c3a84bc65d0e0941ee2d692b0a07b07ac8b5457f8dd215fc830470f8e1e2f5a673c58922b52f5e0c68b6097571baca3b4b61a93e52fa387c70f0fa65482593c18529ad2c4e36e87f30e112b8e32980a5031a2b8c01494be96171b7436f8bd695c70634960836906da414c2d785b125312b463e387da913f1b9ca3b470f814a1c3c414c1eb0b124c623e9c18d06d20e541cb84068e1f0fd426bd4d1073a0e7c203d50b014a0634a5f90530052036c22985af10d10fd638780a5031a258c0f19498841b135c26380da814b02941068407105108363e98ae3080e2eac106830b06221b043638b61014a0fd40c692b10b36167c2d9889f026e2c4c568923495c7101c5b080a519ce101c0528b61041a48d43e992b10b3e1b4c37a818d06262c9a3e9cb0b041b08343e98baa841b2eac1068407014a2d8481e818d06d20dec91a86d320f60de49478ae2a0f72da49378b76a0a327641bc89ee99cf159c6734a3d8ada28f281ec64919bb158464d4bab814a51fa5b0c407014a0fd46614b27909e204c2e281d129312c4e2ac939f28b12c3e82a83c2814b19040524285884e189213ed1c50cb90296142827d014a0c4436383f511ae06342cd85b3113e04dc589837911722c3a589c8f3161f15e4a2c4b0b8d8e539a44fc519034611cc44f4af38dda1b24575c5ed28111f4e10687d295a71b740a188b50fe71fcc2954ad18da62a7e37a88f7908e213c808881320f617141bd81d123e1215e3698856814b029410682848faf4384917885c814b1f5c14286f1014a1b3c27588f6814b0a143eb870f031a13cc9588369297e166c2da85b3073a0084014803708b202949554a9b8ac2159c56a47d78fae22f60c688bd25611f5e3e9818d29ce0da41b689630d72535c0e085990fae068423a8704850b1f4c142420daa16063481e94bf06da412c10648f7831a4b7245ec5b512c51f4e27694e688cf15e443142858c8209f666e83f515e60fd454d828504fa23dc36386bb0d821b141858a9f07ea2c2c2f088bd16260634a738f310b36167ca6b85b3089652bc582846720b20dac164825b20962b4c3178b0f23a6518a233c8bd11720dec1ca906f01b6216c82881e70fa62b440d083e3012a119a47bc3f5117a06341b4836d207a52fc1bd904b11ee08360c6836d041a00dc1b48397256213cc2d9859b2a1e414422c48f796264f0457581292996497a13ec2851536425c18586bb0d8e0fd45d5837907ea2c9c1fa8ba30bc20634a738f310b36167ca6b85b3089623dc13e8b6091ef23cc47b905123a6036c5d3839529d62b4a84bc28507ea425a91cc65328f1425e5d594810bc20de40c6836d209652fc81e950b293e0634a388b2706da083412d8369072e4144a8784530b3621a435c859f23a62b4c5d34bab86f22eaa327c425087d0a161fa864f05092b4e3318ad3212e192a673cad906f22da266ec3f5080e330e57e837917292f7e87884bc8c9f0ddc1fa9484850b528454542818f5e1cba13ec3e3050a193c13e828095e72bdc1bc8b8a957b0de45b34a9b87ea52c253dc56b0aba291a359c6e506021aca42fd4df01b5177ea1c941687eb101c2ef83f510532bbc1bc8b8282ef09240bb43f58bbe0fd45798379170d208e98a85068fa302f43fd85a685030a04995479986165304410470f806653d22e3cabd29390fd62ef86cb031a171c37492f1256213cc96e859f0b6616d48c282ff06160c4c433844b07ea1c140ab8a7b2992414423a80db03460e54094836b04b648a441388230f32217c387821906291c3e58f8b8d15a62e221fad2b10d9613cc0c686e925ba0c4c18585b30b6a46149788ac9018a53c40ab870f07ea29ea387c1ef2931171e0c685e10bbe1b2c20387d129261c1454d94e70cba138c36186c720a2542c1b4836d297e0dec1cb839504b6412c01480db08a621a42cf84b1095a51742e3870f25422f7c6618b8d1052209a2e3ccdd0b8e339a54dc18d29ce1b1ca5f84ed2992527a414c3010dca20a22efd0670bbd29ee374946308b2154c011857b14f5177e20385df246a101c3e894932a0a539c35f86c709da13ec0c694bf005200841b48395072e0dec1b69499153604e40e886fd299e1564434859f162148d657f8379172d2c4691a870c9603085c10c8a8c95370da4a5f83b500665262452c55b28c9177e3e8818d29ce138c36186c709da542c1b68369297e00a4a4f839706f6412c12d818d29264144a64929908a621a42cf91c7095a51744528b11299a0de45738a9b24722c0436e830110b6177c41f54cd96f62db4937d25f299a26c2588c70f0cc619b49d58b0d86f22c0a387d2a1212e1c3a452cb11114a2c32588cba906f22c42452c5e1114a0de45838aa10dc61984180926f254122963188b9e87eb1ba436584eb29b6229409b83f525b954660b18f0eaa2f)) (q (ReplayFast.packedGroup 6 0x156c4ca535785924b7c9ab55958c425282898c48d22610e460d98390ab230584ac8499b815a12124c4c1cf1335038e0718988929f03844a7421d8cb20872ac9c11512611e460348790a79701a49e553a584924e92ac8c1ab2a7d48460b39131206e20dc00a80052421268604389a0ab1f0154839558d85d60b9406d558b8b061752ac4c10321b9561e133836aab0b0b0c95d46018c021a7aac1ced71c86058c78a5581a4f60e4c14483c0aaff0174030819caafb035406b8684aaf7023c049859aaaf3054c1a254cba962532a8e7c67d0d49032e35f86c1024d009604780910192032c8e78024aaef03cc05743f78bd20fdc2fd400781c6001aabac16d02c237b2ab9c6c50d7a0d0aab8c7630e4d187e30f86c8aadf07ac0d249fb870227eaab6c1cf074d55ae2ca859b241a072406d55698dde18aaa73d4f329ce00e210ec5eb043a17f2ab3c67d04e955960d281a1022e4a9261bcc3718dd558e1b78385162955861ba8b1a99c31bc4670555f8382258a198c3310d9155761b78a76a71b16b44d54eb19d6238049c68ddaaab71c1c7b4535b8dda4d6aaacc1c1299e07baaabc08f01220db2a4fc6510bf91f363e686a49f5f024ca4f4e91839e0da2747ce8f1f5e3a4413f8f649d1f555c13c82831d1d555e744827b1ebd5556a589336aaa7460c2cc9551894616daaa7c37706ea29da5fcc37117f1553605f80cb05e51da61e586470c261da2aa5c37d1651425e0c59096a66f13cc99b5549a30a1662aa2c0d92a8952461ba9490aa8f07140ac50a181aa428294ed4cf253947663e691d8aa8b031c17949658092259290fc1ff04e53f26019921e9f8b394c7d4824d1f913e867d08e4f049a3f12a4fc3cf0071411e3699046a1b30de4a4f4eb586e643626f1d5391d6a378c0b38eaaaa870524aa0c00d102954fe0858148aa7b0bb415255399c0a37dc0b68eea9c0b05840b18e04aa4f0b1c13a42618c8e0982a92c3450682072c0ac544da89a0dd49675517aa26166aa87c2cf0d11542e29389a0986f30dc1be8bf2a207440c19f55059fa23fbc3838ff0aa0713ec0c594f129eb2adc2cd54f18b2a165c22c818b206953ae0c38596a9cf04d40c494fe9c93392476d4bc18dde52c43644bb7976e2f02a6dc03f22454da632387689c6338c470793691ea5304662283811821535e1a294d182421b22a67c0c501860e9aa66c6f120a5532e378935aa9630c34a5854c180e603448f843d380ba0f4aa4fc371155543e608590f89c63527c71854b1861e00e27c5c6890d4938de71b8f8b04b238a271bc24f04a238daa50c2cd047d4056369901485b70ae416d53ef8da64fba5e0cc0507122f02a4fc253048e387aa4ed02908ab1bac1a64407880e1152a49c4f1007204d428a548f815a120a78ec6c7068139267248f1ca90b3f447df83af1e9152061be8a1c9c93058c7244e319f0a4da4718407d80da01f2a27c06102712d465a8837506de2cf25a8d44f16a12ede1c28381176d51fe0aa891ea89b51345a954798f4a2172a2cc6eb28b1517608c811b0d912c2e3698b0aa8b30c3c1a05409838616da9e0c1c1074d313e6278f8504a238c2995c35706814c661818301175d4c561b8891ca5bb18ec4c552bd8c7624f248cc9190b42245a955c3751291410e11a9042a553045c0d051f180e2033c1d3833ea397028c0d0509789f6165a829c3572a113dc61b88c32989f093c12c8e1e95c72c5c1c48b2a95ab0e548e549d581460bac150445588aa3112203c4070aba101c2b58a2089af006c015806f00ea102c22241e3814a086c2ac81e303d64c62114c2bd05ed078e10d855903c608a2263c4ad088d078e18580a5031a078c829836d297e0da42638029291d101e61d8565143d078e0c6836d297e078c135840688ab313c2af8a28845308a48e986bb15c508a610d855912a208a410d845509ae15ac31e89dc89af18f456e4455845218f41bc950287eb0fd42ae856b13a90fd656a856513a508a61149520862311b438241e3814a535c0f185d88453086c2ac80a5235a08a418886bf0d82145428984d725550c462ac92a8845302948f883f48437029422a86cf04361c14114865d0b06029413ec1eb22b508a60528583014a1b3c38281eb0bb611dc931421b88aa086c13e80a50d8e08a428985150de60c2c1a88311026e0fe4189835907e240d422c8fe91ee21a2c26c915b1fd606540cd918b09163cbc74c8f15253e039422f876b0fc212fa7b8c6cf212d334e2a991df0a992636223945f205509f622a898d04f92b2636986d719a51616319863d173509f622a86cf212e2b2422a422988aa160c052421b88aa161413e86c70d820c441858515026e4aa411483511ee2086ca2c8b27831a166a13ec27d08aa263636791d3131909f613e9520931b0294276818d297e00dc4c64ac9814a063446b8369297e0db48298b270b5e00a494c44d783c606544b1427d8b0a09f4360830b255109f68d6865d08aa2b2426b827d23594aae23b85da959311548d6865d0d9e0634564498d91ae26342cd507b86ae0cfa5ebc0c501860ea2564c0a512c6535c0f18ac896c30d5c1a24a9d899a137c9554585814a11542c295208fa713642234455814a11543e9831325791f4e3e984549197133c47047d3831a1f4c5b0470f86f6232a22acbd708aa1aec8e98a9c88ab2f5c35d870f0de6) (q (ReplayFast.packedGroup 6 0x6c368813890cb21947cc46d19102034c06785b709da165c47e8867119237e436888f30ac201c47928195120621b2368cdf910ce13b42cb888100e2237c36881951e4a225c481c1671e9d237e6fc856109da165c0388f251e6206547a7816711bd232627688c891fb13b406980cf0b6e22042d088c991aa0d461b88f0280cb2204032835111921bcc43386e90a6a08bc2b19396919322041a888c90ada019443b888106a223242b6936a9193019429a83510d821b444c086f1117a0dbc49246d19102158c44b435180ca0d4429a86d110ce22361ba88f28da301941a8853511020344067807500e6167c368888d0dd61b9c37483a911a225e44c2838511923fdc3068f9c91931ba40328881019e0304013801b0b0e1bdc09c81ef20b608ba446c98713011b4636883511102147447b46d180ca0d4429a86eb11021684487851d019e030403881ef045e07540a18ee70dee3baa29ac881128a219c374894908db1684497435180ca0d4429a859f0d7e23241b88f3112210d461ba853511021bcc032846d11f2230c44080d1019e03041c283a903de21b41a881d51e8911b6378846d11a913a608584e90a5514d63798065019e01cc01386d110ae0deca6688fd11021b44032888d10ae030406781ef0de601cc013801b06a23d1c82d813912061bb429a81d5127a15e43068f968a6b3d2c29a8f48920724bc1c2890291fb019444680c1019e07bc37980d300e201bc28e85b711fa0d444accf171fa6391247ec51d0da2033c03286f300e6009c42b837b20a52236368806510ee215c1c2888d10e11b4603288810da22524a61889a911b1bbc444888d27dd2316770888080cb220403288c51dc2034c46280cf0b6e256435f88fd1c6d248e03980711f520c6479248fd80ca248c6ef88571d9a019437988c501a6033c2db8ddf00e223f41c4891710e60d4c98e48fd9e3e23f2766c0d3118a033c2db8ecc9247034c46280cf0b6e1afc03286d10dde1bd442390111e62034c46280cf0b6e1afc2ca8ddf0d6a3c7c48e93e112453c7e1b889589e073cc448b41138226042c28149778c6625da770c5610ada21f26efc959118a3c0c4c28ee11bbd3c0e44085a112b23934770c59f1d9b1afc7984e4d86e224a271bc3711e6224a26efc37112312656272852892b3220446288d501a6033c03a807300e201bc2db88f90b4225647908e4d1f3e21b49bb81671e9a0ee41268fc292b3220446288d511f2168406980cf0b6e01942b0807300e2256478488d511f216842b0886d0286230c9f786ef0c12238a4acc07500e6183447186290cbe4fba432c07106323c5a032c8c51102019447988d50d13219c236c5a111f1104607381d721aa448a032c8c500ca104444088f701a6033c2db898127ee25ac013801b112e04e42c5812d1dc1104635f802b003600a49c88595235a104423894f088234e2c03a806f088611b4a80422f9136168443e40658d7e01949c893350d7e034c015813d88b21652032c8c501a6033c0398071130210440328f010b6e2562032c411112e2314038806f00ca01ee1288dee80cb2604432888101a6033c03a806f00ca050c09e814112161bbc4d785b711ee08bc1198e4500f63f8a208c8c5132a220406980cf00e601bc20888970b6e23dc71481671c6e0ee47a14411918a220406980d1019e01d41a986ef135e16dc47b86891ff901ee207841100f63b3254fc31706a526561a9888101a6033c03a807300e21bbc4d785b711ee3c243068f20923701d403980711e3e3c0c3098f1a91ef27142d0898091a3240c2d0890e918b1ba446288d111e61ba435f80d3005647141b888f71249234646286e90dda1bc435f80d30056234448d91c506e223dc48e491b918a1ba437888d10af2471493183ff0c661afc069802b06e2246c47bc459164d234644088f9118621b42b690210af21aac2cf88f6918b1ba4368888100e201bc013801b118a1aac2cf899511e623442b3886d0272378c0e88f04932b231444089951bbe1aac2cf86f10dd21b4443d889b0ace2a7a782c56721c9377e4408995118a1aac2cf86d100e201bc013801b0ada04e437a937d1bc5265646286f10dd21b0444080c100e201bc4b59003112e04b42b48de303f63b5c1aa937e918b1ba429a88c5130f23cc95881fa918b14d437686f10dd203440678073130e230c47c88e325620eac462838906a6499a4c3c5350dda261c31b85350d6a1afc958859506e2248e9db8922930f0dc4958891c92eb15e49cf495980ea01cc7c885271f31241603980710d8a1af41a248d981d603bc0bc4881819e03040398071004e006c4c3899510ce419c4ba8905277a1bac46c86f9110207bc4ac8139025a3abc6ef899993323a826efc07500de149c0b38dde933301c403792dc920b24144c3899520ce25d4433807500e601c4440814327ea465437c93991332147c78253f5930e26548338975120a22040a1807300e201bc013801b12b2236409c812d1d424b761288dd09333261c4ca807300e21b9c9cc8f010dee3c1a4c5c65505da1a824c3d2dd13161904acd898712b226649b385e727124fd44ba83df2b3f41d48418848ab3b01d4039807113231bbcab486c50691262e4c580d301a21a124c5c9912b3a18e44c5559d80e601d4314559b8c8619044c889872b331944acbc3ff26594fde28e93f712d6) (ReplayFast.packedGroup 6 0x1842727c1691c69224670a81691bd12216121823f065e4212441c03d012d15d6087814883bf499c1d685b901c2077c3b88729236207448d585110bb63f0c04a808507fe10ac87284fd0b720eb40ef87710ff207448ad90bf0eda17542ed93090342072444188931122297480b82a71c9619042ba4883a61213f42dc81d10bb64aac4428883202e0a9c72586430ae9392e6fb8e4b1c9e06ac2498814a55718f431885751c9643dc727526783a246ac28885d5012a47c62c881a0a3c7043c0bf51b1a35614440e885d5039a04542d68158a35f4b7c13651ab812a55ba883c1ab02ce104287bc3cb09261052872c03d2245435624f94e8a16b0dc45585059839a0572368c6d12aea37627ffc339065a0eea7fec1ab21ee051a7fbc1611cc93f0e0e88fc29fc710e42ed4fd39f220c647e74fc3887210ec2ed4fa98f6e1ce27cfc055044e088432c85fa9f3b27b44f585a113f13d3e07791b09e9b0814162823c9e97045487481569e8b233c02a8f43818a40aa792d4ed1e4306fc0cf4f1f823a551a784c05302713c0e66a8cab0ace33aa776c4a707aa10a2775caf70b36165c2ff8ee1879e2ada76ed4ad0ced3b6e32a829e9d9b04540ad4eb7859a090a757c1cb02b93ab63f2878a9d53122c25f47d78ac21f5a751c5ed084e18aa57bc6c30b2e166c1ee8ab693af4bac38649d39d46275c2b389d295bf2b7ca9b8af69d4715b42b58ad69003169c0bf8763100139e627885128b47168c05e4e4d80c63eba71bc55d2b3d37e61b486bb06d60244382865b20b137968b084a10a99378613380a49bbf06f404781032169370e4cc86b90b2d266634c8704930f00fc08680e7124705fcab89122922f1174a014911840e10a48f98037065e0902483c1b90a4254fa481c499238123fe2468523238123f604882c501b523de24983cb0825238e08681a902fd231623091e290f316f40d7902e8e9300fc3a44865837246aa37ec4ff07cd1b460b681671d451a266e182511cf118460b38efc8a4b3e5c18c8fd086a3167c2e241fb83aa17120fcc065110201d4039807103f215640fd835127a6211c808852511f2168487093ef06f6197c30888c306921b1431788e3294623a2308c5251102034c06785b703f207ec1a888f90ab24f4c42390110da21a22292c52500ca07e40fd83510c22156444093d3108e404437980cf00ea01cc038802706ae0d4c99f8e4d0b4243849f7837b0cbe0d24362862f2629149603281f903f60d4430888810de6034c06785b700e6009c1ab8353267e39342ac93d3108e404436b807500e601c42d090e127de0dec32f834905fe3ff4292460f8e56448a292c07500e601c47cf8f090c1e149438c46d183f60c5c88346118ab222049e9884720221bcc06980cf0b6e184434488fd0b1518462ac86111102034c06785b700e6009c368890f267e3932368d3d3108e404403a807300e2168487093ef1fc63e641bd865f0c1a0cfc31489068c23034c06785b70c2223fc44093d3108e4044955868980e6168443290e08c23034403980710dfa47c21a8c1f903f6235437980d3019e16dc2c584ed06a107ee0fc81fb13021844013801b10f118460fd887d03f6260446a81f90c2204b42c389568c2307ec4c080650df607ec46a806501a6033c2db89810d12184446a834d0da20ed41b883511192245a368c8671102034c037801b1d5e16fc0b38de1235a25c40d246899102033c0608689069624bc0f781d51d5d1a260398071068a1b1c1a8461180e601c44cc41fb910207ec34488f283f707ec36881f900ca220403a807300e223143728301028623dc43385a10b0e25bc272812d26ba3aa475087e30e321774308862b136923de36888c50286034c06785b7110201c447b8a9f1e2d23160fd86d103f2034c06785b700ca220446288f71216240c4c3807300e2248c1da89110691261e0388de5130e3adc0b38eac930f058c0b68eec9207220406780c100e207bc4a28de503aa3adc0b18eec918b033c44080c110ce168446888c503de25240ea8eaf0b0e04b44b748c59102219c2d0834b120507ee0fc8881004e006c09c81fb0b0e23da0fdc6d101a6033c2db806510ce23cc4918a9f121607ec0678073004e4cfc462471d8dba1c74870492380e2248c98e890a924723cc0398071068a244618581fa920701cc038834506163932462c37512891bf618583448da3244444041f981a6033c2db8065110201c403786d103f2231437e89031223225c11788669207158cac146fd8dfa2602462c07100de231443e856d2b052316038806f0ac2560c1178fee83f31b4406980cf0b6e220403a807300e2240c48886d3118a41d44239011130e16848708df91ffe3ea47928edd12460adc292860d021606dc0b1814703f246ba4c3c9111206231483a88490fca1b4406980cf0b6e2354913895710fa04b41b8850309c63c0a462c8c5122322044818911130e16842b193ea930f244444086d1244e255c2b493f29223240c36880d3019e16dc038806f122223544c0922712ae21f40968eab1bc6033c060807310fa07bc09683b506963b6c9f28eca9223220403a80710b42219c6fc8f251dba058c44b49038da2019447c89851102226c2b19061138a4f4c42487e526ba489c4b746d181a6033c2db86d111f2400c47ec37111ae24a246fcf3111930634a3046d1804e))))) (q (q (q (ReplayFast.packedGroup 6 0x4bd40d38d8904a2365a6c4cd9104a2363c6948d891b260ad41e4846126d136460338d910c1610c46ca8d291b12364c0b990e5056a4f128bbc69b0d9a1adc35a82e709a210ac3129177047e4d3cae5c2511ae545de36686cf004245da97ac6cd05de19543de90b1011a4bd2ae4c76702fd53b6a7682ed0d960d5c366942904ae35e2ae3c1bf219d571636583571a8d56fe07584c1224e448aaa3cdbf12b953b600f82ef05da57026dfc6cb0d9e36fca76855b0ac22dc2a76cdbf0d9656fca764dbf8d9a1b2c6df94ed0aba086466c4dbf8d9a1b2c367855b0ac2551a6c8cd910c1618346df4d919b2e18246c855c38d960d3c68955c1a05656eaadfc55d171556f687884beab771b2c1ab8d12ab7311bca315135806e008c89a55b78e764f2cadac01508254dc69b882510496383a9b8cf5304ae387a745c36d038e0d9a6e5ce8b1b96093c6e34e8b84a2096474549fb93f627f29b7d36f26e1569621e8e08aa933d449b6cf3304a237ea7a8c257049637f270ed54901b538369b695a5049e375a704ce1d1ea2382470e8f511c19387612a825704963872704c24f1c1156ce03095b1822a04e2ad7c42b0bf54c4e32a9312aa370deca8d55ad89721722ad5c4e50aba140aad4c58322b5569e1ff882c91cb160c472522f805a4c149175549819a0324049808f2a91569612882591d89568e36086c50c493b4e0b18ed29d93058c7644f5184a2096412b8f509b933724ad18dc504f2372aad1c27b04fe3832a0fc6c1283d568672e85f51cd14736048808f239915de27585770aa5453e03680e5218138ae3e191b09c170e1471d4845908a453c4bf4dc99b92382c1418e2a8caf195c2fd559f8caa46b2229c4530b5e1652acdc65b05ca5634106845309054ee636693b8aa031b34a80558594ae12e451a5577895e45e22c2c585171e18dc5c95575821606e40a4555783fa5652450c6bb005e024400e808d2aae44d44505571a28a189a0a5c10b0295551e10c8cb0aa6f2e0c10b8a8095df086410a8aeeaa030a5411154f18f721fdaa76c6cd0d9e328c10c8b66a9ab0634a38485fab1a217a8a9d15311ed53362dc84e0a9971ee43d85025a04a23daa61c0e511ee117c7724d6b836e54fa6b0c0eb223d1da66b58d711ac635843b48d6ca9471c0c34f910d14ce1ad435c903101b612bc2a64cb781ae1c0c251903099571b3436586cf196d28f62ac86cd147a15aca51888b1956296ca56c63714b9528e2b5856728c218cc5284a3d8ab21b343678b7f111632943198a3d19453296652856d147d51862b3856b14a532ae5bf863d0c6632aaa23c5670ad6295265bccb1197618c465b4cab8ad629925bfc6cd0d9e2dfc31b863d19552dfe36686cf195e18cc65a4a678d6a1ae403880750aa5222e381888a92db4e4434f495d92ba25b2445c4d922aa222c8ad496d92da1b2c3679461194125b636686cb12da2dfc0968a4e92db19042b58a4892bf1374353495d8ab2257436686cb12be18d4320863f14ce25b4a23927492db1ad435b84250c4a1ae42a684b10aa60734381867d295a25b2533c6cb14ce04b45ce539f8cfa56228fac67d0d41257e2ac895d0d9a1b2c4af8b95025a297a4afc55912ba159c31d86430ad6257c2ac895d0ad618ec366842514b5257e35c86b50ab215342a981cd0d9a1adc4af91f5094625b49cf86cd0d961b3c78184d919d147d626e84db19ad25b6038812923ea036a4afc6cd088e517c81685db14a1257636686b70d6a1b2c36787030d7225b44af8cb112ba18ec3218cab2946530c657496d8d6e1ad436586cf0e061ae431a86410c7e32dc4b5896d19761094a61c5530c4a15340e684b10cfa036ca56c4dd0d4e03f422354a38d9a1b3c2128caaa8c31b3436786411935500e3778348a7ef1094a2d4eb79d6e50ac35053f5a8ba00e29f5c6cf06820d140e594d712fa05629f2c33502ad4ede134836ca73f535431253998cb217f29cbd4cb00714e4625895849d230724748538f8d9a1c1423e865925c14e2e2c1840a9beb019c034806d1be948762df81da8fe707f490e470d8dba1fcc386537d89ca1b7487085a10ab61fca9bbc0512aed4cd602d9248a63b0184289505da082139482e464b8cc6192a98dc4b105214c5632b8602a5d7045c08d8596a5bb024416495889f9f3f3c3068f8c9e3b1afc78e52ab98ce2ffc1c48bbea3f30ee48fc51b1835a03bc3a24f61859209d2725ce4b04aa092c7c24e4b9ec2093c7a94ce999d2392a8d5c215042e2e527e1cfc31642085454b4fc38432085c53a4ce98c7619043218ce89c97392c678863919d5392e31a8e1b8c7e33e2448d31b01b5077e020912280f3074436780951f8646ac28885d52362077c72781a10e0a164403c86111c360ecc12a88909c3703847e191ab0a2246c40ef81d10d9e1c142ea80950342164403c8611008e176c23b83ad0b720f048eb83ff04ae197413b80970e6a1dcc0ed81ad035637c203cc1d10bf201e41e08297044501e672781d10bb603841d685b9076642b44488e4b00f2076c0d5926702e609347834291859e1a1203cc29104ee2244070876f0e6201e404b82a9055600f470d4e4b8bf211dc8ad865c80f31dbc398876d112203840428277012e000403c842b1c9605a4933c24f1bd5393e9c7817302ce3c52448c89102e6059c78748919c9e37b2308c89102e6) (ReplayFast.packedGroup 6 0x398c732864505863484a0d46459b6239c421d8e69078e39d43c68609250a1a3473187c122d22014ad086450de6443c7324db1881a12d42ac843f00ae40b2341c0f10d261302164c2c909561a0c22c803727a209ba6cbc32d1cc9365636386bf1a42181430491f31cd5364e1948e6488d711ac86a4d918b2239b26c4c6211afb093c72f47c588b6518a3c4c15f0f12047c8fd4793a5d239823c7c2531cb91e36157869101e212340368259049e09546e08e651cbe39748b690ad1cb6399c0d6878d250a0f1400883cb204644cc73685bf08b635f23c6c78d0f1e095472e82591b8239948b68e5b049e397c8568e67035a1a4407882af05c609dc246806d217e430c044904b1cc11e3e12c824f04aa37047328e5f1cba45b48568e5b075e399a3c6c609055e1a44078848d0f1e1e343c990bf0f8a1f8494284190cf242e426083c50796168422d8e6d1afb2adc7394bd7834e35f472d9187023a057472c81b31cce0ed45eb83549afb06a44558e589adf04248c34d6d849645a472e4d69a69a446c94f4d3b8ca64cba69bc5c10b763cea617c56b0ada328a5decaa306e60ddc595437da55630bc1be8bea97672f94630837d185115162a28bbd07122ff22a2c38507022ec229cd2ab070a0e045d9452f8a7214bc364453f8a7e15148424a0793f6520451549fb93f6281a61bcf491c0205ac7734bb7976e30da69ac16b02e205cc74e4d279b0635f42318d2695bf039c869427995be09fc13c8e7c95bf39dc13d8ef293a7274c56f4aa386ea0de41b88aa29a632794504837513c5135e26b8edf08c239ba26bc46308ba39b20a6c16702990e0e01b8209293e102a177c0ef00d205a42e084c10fba1f643ef90b3102a1dcc8558383279d012e17684d72b76012c36582ed05de0d3c6b3898322da1e0c1258d8c85df1b2c176835705de1b3436782ed0caa351c8b48d791a6a36d421d843d213e34a46988db3090e17d42318c75145e04b45ad4d3585de351c0258d6700de53b44ae851d1262012c6b386b50d76354c1a185230a4207046d78db7095a4bd2177d4ed1a6d012e26b94ed0d9e0bb402583172b863c241774d2f878e4a12177c2ed00960c5c26b8d692b85012e26b82ed2b7653b43678f091a5e36241768d351a7635bc1778f4d21d6354c6bc8d471b3607c4034810b107a012c0448751086a10ec3898daf078e36b2177cd2f1b120bb469d8d6f1ada01cc26b86b50d760bbc1738655068657040108051047e0a8c34f867b2ace0e7c97a4d8980aa361a6b7c4d705de0bb46b795ba9adb34d4218869b1a5e135c35b86b505de0b9c1768625047e0084ae04d3583a253b41768d350d9e3c246b64d81895e36026c3c6cd22e93606aca8621006e10a2697c4d705da56ec69782ef1adf20bc6b44d6d8d960d5c8b495c51b6a456caa38d789ad307446b1d09f034934ee36583569a7306ac291814c9a6f1b3c7844d3589ae0bb4add4d33891a5032697cd330d960bb41ab84d729da1ad435d86cf05da09dc1a295c31a5e354c90b8f091a8d34ce26b86b50d760bb46998345213e570a699c6cb05da0d5a695c10b0f21135e12b8d3905da135c69449a980c6102a26bc9a91a7235bc14491350d9a4bcc26b94ed05de0b9c17682770d1634cc69584631a631b2c6984d2b81d61b2c367910110661ce41ab92a51a5534ce07586cd0d961b3c031840b08b64404419873906ae513c695d5c50fc2058c25f8d53091245e24d4cd391ade0a2489a84d729da1b3436782ed04ee358c4d480630816116c2688d371a4b037c88049a99a7235bc144913509ae349469b89a91a6a1344a3449a98d3634ec14486b71a561b3497986b505ce191c6b4883b1a66189430489a909964bd26b4c6b9037a070c2cb4d2585da53b426b8d6f1ac609dc06f8d252201358e36586cf06ae4a94ae28db302e2058c6da95c71aa5349669c82ed1a4a34a636583571a5d349622d8d391ade0a2489a86cb05da349469484611a630d5c6d64d298d960d5c6d84d258d9651a41ab8db28ed311746b886470fb61f1c22744b3a23212ca26bc2e705da135c07380df1abe43b469244d789ae53b417682771a721e0c3b48d691ada34c23b4c6cb05da1da43668063044e07f4a7682ed1ac609dc42182511a5135be176878289af135c69cc2ed052a1e0e365944089af0bb426b8783008653b43458d6f1a6e349c6b191230e5a1f8442a8d391ae247c469a4d7188ba3aa26b7d4ed05da09dc36594411adb210c6b1c6cf02da4a94ae247838d961da61ab8d6689af019c35b86b505ce0bb4345869b22ee1e0c6af8d691ae243b414480431a4a44d46b182b509ae35bc268843128d218946b692e308c21da226bc69b1ae20ad46928d690ab21a6c6b886cd0d9e09dc26884cb28d2135c97a8d6d034e125c23090bc8f0745dc34d86b70d6a0b9c17682770f06189c312807309424bd42688421086236046be8dbd21da05cc4218d309b03069c03380431b120a2c14a8d751b0e361415a95b902e636049e291229b131b2c6c481fd242a017ca3483572b8a36c4697816d118b010c4624d8984ee3614693817310851e0e03382e71b1201cc971823f25d200dc0f88d750d36361c15a808904ee1344265946925ea36040d38647092e1e0a6c4d5cb1b1200a400d92149b131a6c8bb95cb05120bb417390ed226a1a2c26884cb08b2)) (q (ReplayFast.packedGroup 6 0xac473082b71cce02ec084835906c639644bf8765217e3b7a2aacdc10b76485c73186790aaa077c72e825125c6397a2aac4a7091e19e439687e109821a2c3468554abaf01f40ac55d5835e44a2ae9c6471cc15746248849b092e39bc7358e6d012620eaae6c2b31cc11e4e0db80690cf2059cae695cf0e4a1ca43dc874f029a051c28e800d002a572c73a8d811cd6123441a91010c0a1e4aae7c679224557360db80690cf2000c00480050082051c72e875921664b8c3e18605106a39ac3108e752b97124415d90c2a68712d422143318f8639a433c807d1a4247e4735848d1a6623fc8e091c30d22395c28e851f08b639d4739934302b24164732830f02420cc28fcc5c10cf21a4c8fc44d78cf212d473684d7091612f2ae1c4af00fa0b0c917911aab830b3cad0c07d2b2b0ecc1d450dd85864372abbc0e72a8f05cc8914261856a09829e5d3cb0825534624881ab00d219e42e0868d22561302a50d11f1cd147e63e284c2a2cb05a473850ab9cbe5344813467981d603bc33c502784a2370279dc43b22ca39a26cad0b30ee23d3a03ec07d1cbe36546e094a100fa35f22aac5551ce9365603e888584a2397a418c27506b2060a3d5c0ed01d219e672d86451b81081e6c98e66810312643d5407d80fa395c06180d50102370481580211b2e08f2040c07d1cae035473293c5065a233a03ec0d50cf20c5c0408dc100fa081c0b38e751cb64f140de81c303fa4b649488e732b2a181473588650a4e12643ac87c3083119e606180d5047a00840fe902b278a3702040c081018608e409d82ef1cc609548cd8e5c8103030c06a8081047d01f66e081a701aa095c12c8e5d1cca398c467832d06520c5c72b8e6700fa396c0de92d11cb24a4414490ab1cc21d441ae852f8ec6060a104c68b0aa9081e1048e5b037e4ab41038e64841305cc7328e71040f197c06a82511cbe081c72b832d047a090c8fc82090a7650da103c1671cb6070c739849d1cca04ec95680690cf203ac73782070a5e20c485f87ab086239aa3d5c527083119e60e08e670576070c739849d037a396404381a70e8a1eac297c1c11cce0aec0e18e730e0e127406180d5040e19e4345868f204e398a103c0d701aa34843028609047e081c4428e6b041214bc6ca407d9b82039c73381a701aa033c0648d211e7639d4aa082571cba39940fe88cf25c6551c1978327062e186473586c900fa39cc0e4929125ce39a427d90b8aa8350646e0478f9b82233c3c74f3b9b823ceca0cc2591cc53cee6e080e7283239640e48e73093a3cec73381a701aa033c06480671a42095c72e8e6503fa233c03e92e3062e0cbc1938e6b0c361b2409290b91cd2447c97395410e49551e06a862125b101f607381a701860354293849900fa484415d82ad056639bc73a8e631cc21a6ca40c28905ed506679d8dc1290239ac24d9547283152066e094812a8f07f49e25481821e3cec6e09419092239bc9e281a701aa3704467831725ce10ac7345419821e021c0d380d50e7d3cee6e082b505760abc7308e671cc63cec9e2c2571cb94ad618b823c9e7720e41cf92b49a7340ac6e04887895e10a20afc1cb02bd1fee0db910085df03f415f823f2056395c3228e5b278a008c01d805500ae5684a988e650652399c69c8e691cde191472d80fd057e0bbc21a8e6b091a0f1c79d87bb0f7e1e543fd83e908b6135c55b8e730b7e149c2d342ef9cde396c91780731ce210fc2e081690c42108c52888871cea036c2ec84910d1a07241778e589a73015c73486050c8a396c18b843d1ce205a42198e6b0a4634e481c9418a3f308f4019815a9b6304048bc475389160f2422746459cca1d4c72b95471cd65344a408e67245e03ec037916d205a36c472e95a1004209543228e631cde0afc4c191f9087a458411f8e751ce2153c73994130a461c1c6665547a9a239948b68e5d086a0954731898307720cbc83083568ea753446cb8752aa870b34abb54ed8d2635c26d8c43b1ce210e42178e6f1b6239aaa68ce5f049e52866b68e62a93f10cc73754819cca0b2c19493592059245e1e48916a5b71814a208e6f058a398404482bf1cc60b3473a8069054e4b6c40a88070eda52043478678a903036406a87071ce616dc2dc85cf0b96396c73883af02d20772a20c2c51cc2022415f8e63059a39d403482a701e2124434887450e7a1eac3b186770cf2191c3838e6d1ce6164472c9291281b0d740c15383836e01a418c800f218643443bc8013046d003e006800f27054ce6348933885b7125c16d53c5835606b472b83391ccd4da606380c3018a02fc12b8dc12236095473150d5823e53423c4c0fd1b82041473780c31a42122c246848f092239b47358e731cea151c77690d50f114d361d988b0a5eb059c0ab8e56a557151c7395129891e44a2945ce6f01fe485e12c8dc0a3e74b7c13a517786c647fa89ac0fd1cc6093c12a8e5f226739948568e5ca2571f743ec90b32a85446e03780fd01b5443e0d682ad1029440604482b321853626246848b091e12447358e6d1ce639d40498eed2722362473150ed894a172c2db50d58492434e732832d1cbd42e61e8928aa04739941968e569e77105494286050c1a39d472f808129413b9e0e681589dbf183420a4ea981f63a761298dc09cfb124473a4dbd87723992402c1bf2255191612b82551b82) (q (ReplayFast.packedGroup 6 0x424013802d00fa037433c80db1cde128c24f8e73137e39b2065c0330196049c3d593ff1cc5049e0bd80cb024e183c16282cb1cc20cc4733460f81962482093c1471cd607dc019849b1cea0b34122830f09f6049a27bcd9304790cc60fb8e57010e06c408480bb00d24442065c1f7028e05ec06582cd0c3200d400f8027005a00cc69084fb178208f2065c0cb2b4618943618126828f07dc72b814709ee397c73283191cce0cc46e0831700fa183c31187cbab2a398a311c3312151183e160824d1cc513de1988dc1028e0c5c01990eb28310cc61988605028e0c5c0fb8e570066191472d81ab0c1e13dc733460f8662009c016807d084644d406d82c1059635f473144f78632397c11e9441293d135e0fb8e57004e00b403e87ca866307dc72b8109006a0cc4214851d09ae39bc21884331b824ab427b80b9016a052484e862289ef0cc426b8e6f086637040fb8e57004e00b403e84f71ce606e430780dd01d2036c45bce63057e221227bc4d71cde0cc40a381f71cae009c016807d09ee398c3e5d1c9020a399c8a283191cbd13de26b8e6f0866485a26bc33103ee395c013802d09ae13dc0d581b71cb6399c4ad954089ef00d4198842909ee39cc29981f709ae370495686790a3a395c05d81090c1e4a6c73688b71109135e01a8331085213dc73985331ce214740fb8e5701760424322842f1a72396c73481ab0b8253440a48e750eb2570c3f08e6323f2135a27bc679096a00d4198842909ee14740fb8e5700d202ec084859f0372123c3078dc10c8a10d469c8e5b1ce215442ec873b225621542de86e9010618dc4cb460f806a0cc4214851d03ee395c05d81090f960524307873a8f97051c18b81f71cae059c7328e5b0f96397c18c917f1ccd1f2e01982408663051c18b81f71cae02ec084803301b2122425684a7094209147398e6d1cde397c0dc808b0cf20cc439d8e571a72409a198c4a11cde19e40fb8e5700d212242568e73037202ec2538e6d01162054392814702861484738842d086a39a488f8dc0828f07dc72b8069017604240a38489095a129c25084af1ce639b47378e750372022c33c874521a21f842908e71085a39a43468d70828f051c6e083311cbe1f2ca0c4623886210ac31148b783ee00cc248848f1cea39cc45b830f0b22163409347cb806601f43e582bf17ad0cc68138147828e1d643f08645086610bc21a8e5b1cde39a473885c109ae0cc473187cb2b8639f2311d2ad2941051e0fb8e571ada399c0a380b903561f2c72d8e630c8a370419e82cb0c45051e6b68e6703ee395c0848027005a051c69c8dc102ce396c4ad94189adb07dc72b8109004e06dc17081470a3a34e46e092ad02ce10c472d8e6f1b121f2ca0c4d398c8a10d48b28e5a8f9707dc72b80690176042401a8d3905860afc16082bd1cea397c7338e61036e02243e590c30cf239bc218860b268e1df421987571b824ab490247558eaa4d1a69cc1f71cae02ec0848027005a01f406d911b01ba04046e08e5b02ce06ac0a387910c1f40dc001860e8c4707dc72b80331a4206e40d88e731cb2163c0918623047d2f5eae88e750c4208fa418c2bf00664ad23e5d0b30ef2053c8cf93468eef093469c452f8a5e1dda2cec24f1cc507de0fb859d1cc60afc72f8d6d204d167690b81f7018a477219ec24d1cbd07de01681f7067a09963e58e5e83ef07dc733833d1cbe047408f859d04ca093c7318e6506da476a2cec11d024219e473784a3093e1672132c1f71cce0994732832b17ad0996244833d1cbe01ac08e8e59010e02ec05e8767021200cc41841f783ee1d9c08e8e5906f6047c019826503660424a0647cb80fa093c1288e63223637020fbc1f70f0a047472c81b3067a397c03580870242047c05d8027005a01f469080bd0912036c3e58e7326ae12342458e6b1cda151c8fd8eeca6af07dc08e8e590366021c05d833d1cbe01ac3c280bd005a009c03e848901b61f2c7398e6f22c603fc945ce63215309346e047cb891e39bc082928b1cc51e16013802d00fa037433c80db094a39ba0fbc11d1cb206cc1bd811f0212009c016803300fa39d40fb80dd0cf2036c73784a1093e39ac73695c90f962144132cedf1cc107de73a811d1cb206cc1bd833d1cbe01ac043811f017604240198edf1cc207dc1ae878504ca191c73690a9006a009c016807d0912124422c84c51cdd1e1608487850ece060a76fc36904e90cf66cb833c8c47186c31186c892ff0d6413a4921806608fa19ec033047902ee76f82a7006608f476f80bb1cea0aec10340bb9dbe0a9c084803326d212bc25884ab1cd639cc73680bb048a0c5c19e8e570a4e219481c88f6867b00cc76f82a701760914690811d02420cf419c8e6726ae573205dd369095e39ac2558e6d079612c47398edf0176042401a801f004e00b46908605082a1eec3b1892106b253cc4bf861f024a3962490d3690c0a12ac73684b11ce612bc7358edf054e0424019807d04ea39841598e670756248418b89bf1cad4da676f82a7004e00b4019807d01b6576c13a8e610566399c9b49132abb700b415380271dbe00d400f80331a4253cc27d95d9847e187e30c861e9dbf0a9c013802d006601f472f82b905560ac473a8e631cc23b7c13787bd0d093b7e72f82b11cc20a9c0198275057239d42558e6d095e39ac1e584b11ce6) (ReplayFast.packedGroup 6 0x153c293887d202d06263d58e6301ce36f472d414f81ce396c3d58e630cf239bc03e92ad1b7a433a0a3cdc10f5622da0a0c1af2595049e08290dc802f370400b80bb80e6221200bd22f00fa005c1619162802f396c6e08e6302ce02d405c824d1cbe02ec73383af024e0c5c00b85b90b963ff40ee8e71000a032e3b887292aed005e18b8e5b075e370400b80b9091201f469085b70196147437884f3252239640a690850ea21d5c3b187a90306466419841279b82005c3c740cb891201f469081270b6d02ee72d8dc1049a397c244807d002e348406585b70176049e2c88e6d092639ac310853f047d02ee03e80172522396405d83591b260eaa065c07d202d02ee05c84890b6e14749fe8836802f0b3419e400f828e39ac0658e59001e12642498d911ce5003e0658e5903ee395c05d8109004e00b403e800f1ce6005c0a781891cea08dc25880db024e39bc191917b01fe396c7318dc102ce4fb2093c1891cea050472f800f1ce6009c01681271cb619149c8928a824f053c11b800f1ce6049c00b81411cbe051c73581f71cae01a405d81090356484439d90c31b8205a485f82748313003c739814f024e005c0658e59028e39ac0fb8e57003e009c0c48e6322f639bc1038e5b2422323c6e04207829e003c73980270312398c00b81f71cae050472f81270176051c73586132706399c016864525760edc0808dc10952551417d8967049239b434587c11cba201c14495d30ced06260a08d7c829f005c0a08e5f001e39cc0658e5903ee395c05d81090b2239b4045814f031239d41678e67036e44fa0c4c14f019639640078e730b2239b400b81411cbe051c73581f71cae02ec30993830836399c32382c71cc1053e06c8017001e39cc0fb8e57021202c433c87ab1cde398c26b82c3057a053c73a8e610ea21f1c0c440178282397c0078e73028e39ac00b86790f56049c7378e6301b2135c16182bd1cea398430993470c5a062200bc1471cd607dc72b85231ce214740a08e5f001e39cc013802d002e06ac0db8e5b1cce19142e68dc1040e093473192bb076e4522103c0d912a5005e0a08e5f040e399c00b82c10b39005e0a08e5f002e399418b82071cce01f412787ca802f051c7358141002e397a103c1471cd607dc72b81411cbe0c6400bc207046e18340fb8e57017601a48618779217e050472f8147002e39aa103c2071cc603140a08e5f003e1dda103c1411cbe051c73581f71cae01a405d82c3057a39d47308613011208ac9a34141801e39cc0a082c51cc20b3473a808901760afc73187ab03ee395c03482cb1cce06dc3a287cf0313032c72c81471cd616444288e6c828305040a38e6b03ee395c08480331242181420c87bf206e08f418b82e1040d05060c4800f1ce6032c72c81471cd607dc72b80bb006609140a083a11cea0bbc6e085911cda14bc4cf43a181963964092812300663484aec42458312003c739812701963964092812303ee395c05d8109006634841d08dc10c8a396c0d582ef1cea187c11b8245062e1e42177c1471cd607dc019823d05de1e3473143a183ee395c0078e73024e02ec084803307421cfc0db8e67006613da307c4b112a50e860078e73019639640458d908313003c7398127019639640fb8e5701760424013802d006601f473791610946396c06d81ab01fe37040b385911cda022c39f4127804e00b403e80dd0cf2036c2518e6e801f00cc0078e5f03120b2c95a800f1cbe062416581f71cae06e40a38e6b0a4e032c72c80bb0212049c868808922ee3982093c033024d06260078e5f0066399c0c483a10f56398c15f8127824e14be302823e8743399c0a38e6b021207dc72b818910ca42cc0078e5f0372149c03480bb21a2440473082c5046d06260078e5f1062398c3d5831703ee395c0dc81470b3e032c72c81250066090411e93d925b5003e0fb8e57001e0c642978e66801f093c73181471cd6062473a8613074207dc72b81b90a4e02ec0848127001e4342297c24f1cc6051c73581891cea184c1d0807d062e565473243a1828e39ac0fb8e5702120af41608e611cce0c643aa88648313093c73181f71cae06e40a38e6b0a4e032c72c80bb021201f41618785046e434429783170632396c73383b703120e8211bc0cb1cb200cc04482371cc114be1278e6305861e140fb8e570372051c73585270176042439d90d11fee0c5c18c95c11ccd09d679d8e70846f064c13a40cb8196397c2ce82371cea032c72f81f71cae06c404381471cd602ec0848027005a01f416187850a5e036c88d8101020a370472d8e6f02ce1234732950b0f2239cc18b8319269a399a297c2371cea07dc72b81b1010e051c73580690176122425584b10e8a39b473987c30796149c209433192fe398211bc0cb1cbe167411b81471cd6032c72f81f71cae06c408482bd05823984733835d063214bc4264237828e39ac0658e5f0c2607dc72b8109004e00b403e82370662037433c87ab024e036c7378e630632128c24f8e671cca39cc73683b323422112198c0cb1cbe16740fb8e570196397c1988e650632399c11b95a08663051c735849b03ee395c0d880bb010e01a43a287c30e861df40658e5f0c26005a11bc1471cd6126c0658e5f0c2607dc72b81b1010e01a405d8317024e1d0c3a2877d0f86005e00b8236824f051c73581f71cae)))) (q (q (ReplayFast.packedGroup 6 0x33e43368cfe9b2f198c3328cf68cc333f468186611a01364e37685529b23440c0ab4d898b6a53aa4b6c4d90b1521964b686a684f3219413c8e7a9afb04040f74d6d8aa604546694d3b82860c821d0c343068a0b2c1d04d399e7e3c040b38e1e9a430dd44e54ab386e22aca66dc48d097d330602483e71f520262652c56d20e932660968ad88f1f01b43c74c378466189a587c56127a52b7e5bd8b4d16720e048704a3b8446089c32a9114940f3d4c7b483191de9261e29b8f1e92ff12c40e781a1130e069456f897f140e4c6c04790550d9e045c78484dd020d28262588684940f0b3c0e781a114762b7c4bf81cf0342261c0d28117011e12c42c78a090e0a1bbc50386c9064a2c3c98d4bdd9ee22e9a56fcadf03492f5e2c1813895bf01d4037802b059e12c434293cd0e0a1a5c328865314f74c2c2214a3b831a0eaa504c4b12a1d281e575920900a61a5c34c810693f7059c0b48dce937f1234908499f835607624c3c2cf039e06840c683a692ff4bfc8e3496782de46a2490c16d130d22de29b9058910b0fec98a4865812a09e477882831e152146072803d1dca44da3fcc66325410bbe14482ee816b15bc3fb87f90f721dc420980b9016a0762426c4990b7a147c20994f10add212e3dd8727082602d489140cb819621e2422c16f1e9e426c8d44749821a1d22418c4950899201e0d08059033d1f3e02f805b03451f2e8b7950f06cd1f0632a91f68f5716c4a7547938f261eac6ff82491e791eae12982471bf91e4e79a8dfb049a3cca3c7cd2f093643123c6c6551a751e2636e946d16263cb4430816123751e163c2936d0f1216fc70947899eb6094470b47859ea2095c1258e290b7e38923bec65525ad1de62f3884a850b17b41424777884a4d923b5c65b05491d5e32a86a68cf34fec33c856b0ada32623aac09300e60b34a39473fa8c2329239dc09309524ae233cd3fb19824fec2b48ca08c5b18b452b8a430ab6293a33bc0e725cd1916ac186451d4a05c46f7464582d605946ed462d8c5a29ec51d462d8ace4792311c2ed077916ae5cc8637174116767278c368aab0c2c191453f8d7e3a02297c74b026513de08791a689af0f7c71b441b87be0844957433d86e62cca191cf31164e3a44a8942e18c82336a155c1cf0b6d09d632d80a484cb196ca4742338d8a1af41a0422b891e06ec40a4207859e4afa0c4c9fb140e0e141c48a088177123c072845f02fe1dac3b387cf0e6a1134004809880fb0b0c34d82f8808303bc8f5401780ba3eba007c1a501760404731800f055a399c1558e5f1d5244ca007c0410176031c06280bf04ca02ec1708dc100fa3974119800f1cd60b846e0848f092239cc73a86210455003e0078e5701760b84246849b093239bc1918e75002e39ca03ec1fd017603141708dc1047e506405d80c500fa0414ae88e6f1cea12343108e6a8083010427b8e5f1b260b846e0908f278901061708dc1110a081c73181891cce0b846e088391cba010405d800f1cae040472d8167020a39bc0db80dd00ce3d3473091010e52573a103c2e11b820cf40c480bb018a233c1038e5c8313399c27b81891cbd08ce737810504a6398a103c2e11d3906260c4800d00060c5c0078e57036e02ec06e82e11b82106c73181011cb6059c97291228313003c72b81b7017603741708dc100ce20543b6820703125062103c00f1cae06dc05d82e11b8239bc19181051cb6398c1d78ade831302ec1708dc1020206220fbc72b223d053e2c08356801f02ec06e82e11b82019c007807d04ea147426b81011cb6053c3dc823303ee4bd40b982071cca39c472f832b0a76399c73581ad056e508a119c0bb09ae04147378275091a123c9558e6a83ef07dc85542318b7e16aa0fbcd9709ae09d405d82e11b8208c472f81f70dda14ba118c0bb09ae040472d82750a7e39ac2a38e73035e0414737848f0a7639c42e082e11b8250540a780dd00ce08cc2128bdd010608c440a42338176135c0808e5b020a39bc13a853f1cd614ec73885471ce6053c06e82e11b82019c30285551cda08cc0a0453f829e1ee405d84d7020a39bc13a851d091a183420c452f829e1ee405d84d704ea147406282e11b8234840fb88390c0a39743c385431cd61e2420c414f8176135c13a82e11b82348427b8e5f03ee1bb40a78e710a62421487584f721a5053e13a80bb05c2370426b84f71cbe07dc37687250202396c06e80c1017e003c6908173029e447c72e8e69107207f419b90b889ef0b8481344d79cc635f4007807d1b2e055a05dc0bb08370b8490b40bb8176398a198c2bd29010cbe7a68839054506260c48e5a817702ec3028330828f0b0c8a640bb85c2370405d922f05c23704007807d1a42094412b83311cbe39747329145057e20e40fe832f065a12241938147217239a42118e6b2426081ca0d8e5a8743421411f433185c2370412882571cbe4b8c72e432980ae40aa177c05522250b8632281a4848b12340d581690a46091400895b6848b05a412242c589560b0c88d4275801e575a122c1ab0a464f2a11bc48d22b908ae03e84ad28320afc0fb933a840f059c81141f7a856040472d81051cde06267328317065a0ca472b87931ccd053e02095771cb6094c0808e62828f053c72b922f0f56398c33c8e6f00fa01dc0a3883b1cd6039c72d80dd0312479c0f790cf1ce6) (q (ReplayFast.packedGroup 6 0x5ac7534dd182d23742731c5fb24a2087c3014e61843a51ba72dc075088d3966aa58b3e9c9f1b14187946e99cb33942b48cba9847308c1b78c58856f0adc1598f8297670e0442b45458a8a2eca714c6c10d761b1c8f9415f823e057a702c6c50d821b1c96f91ff1ec2189a5ecc6d90da62f626e7c37503f527ce0d489f28c03040c300492183522482065c043019537060e790ec848b03bc122414d83560532699c0ef1a6536ee36e946c967300cc59c41e38be6078a10dc5f30435363e2c18950800f06cc0034cab89264b323a9c45d0ea52ef624691c0850b1bb414242c581260b125d2c277177901f6082807c974702348a34b7f96fe32aa5d0c0df21c92e661768eda97231bb47514b87895646fa483c165120d240e28f890291fb01cc47e4025806200925bdc6552a792db6037958e96bf13ccab54b4d861e535a59cc01f2a050b6e2ac93f280d701ac16d4b2382ca3812012c01d00492b0e1ff94e289a70c34a6240a18142134a543c05f20e527ce07081d88aeb06c42ba48e7892a11742df893b15a22162441c27b11051d0e03481b70e8520860e39298901f1afca0e470d83761c1c98644e98996194433d842328e90e9609b813515d50c8e165824283f707ec5d183a5170e0c8c5a68ba51c5239840fd8ba3074a2e1c7278ba509d20e945c385c503f6411c5d144e986462d341d2870d170d07ee6e7880f17322e9436d84e906462d341d28b870b4207ec4108ba10cfe199457a900710c2161c4098b6d1c4a27ca410c3a52b3e2a1a407c3a5150e203cacf8ba0901f396459c470d83aa27ca2d5c5a126f513a62d58dce86470e945c38ac316f60c8c2748ba1174a1c345d183a5170e2b0c5bd85a10dba2084473470d96462e945618b7b09d22e841d28b870b421c345af84b90b86202c8088af51732203c3f889f3209e139459cd19516d91c364f9870d16472c8c83b8ac316f62e9436e83a5170e1684410470d95862dec38684e511d62db2386cac316f6050c36583a5170e2e942d0870d07122ce413ac2750e092b0e6e084e91585257e178865112bd23a60a18ade89d323a45bd83a5170e396c1d28a870caa46b45d187c116da23a45bd83ad09d22e1a476c65505da28eca9e48e9a0ce2e8c1d28a870caa0bb447488ed1cc62e444c5877d1296129426e8b5f1c5213cc3e0920b29d62db4a31846b0e0a036c3aa83e31b7619f46c7860d1731398e1d28a870caa356a730c5a116f60dbc9588b389cb339644f94e5f8dce509c9b293c91cbb0b344674e599b9e0e945c38e591cb716845d24e5989ca0e945c385690c7e2e44a198b5f0972170c406880f0fca1fc4820904f07be2c8c99693bd0cb24c1a274c4e50dae159c37a8f051092211c42787e50fde204cad590410a5613a42e1804d0356058409880ef0e96463a72bc0a3020d38a62cf8ba50da607ea6fec4492346111a475c58712a116ae1d28b870647158c4f941fb874a16ac28e8ba511d223b441081fb1742239c5d188eb16da13b4913926312a201841ff83f117222adc2cd86310392045c5cc85b715d612c425693d683f716ac1d2851d10422e1c4f98ba503f62e8c83086bf0d821bac591814315be0c8c59c4adf87120c1438e41fb874a2e1c2b1900f15be213c5a6881303f520861d28b8713e6158c28e8ba5104213b42c38ba3201e1f5c42390111bfa2e8456f8e289bfb0e945c38563201e213c40983a5170e170c25a84b916be0fe49df8a8695bf0e945d293ef0cbe37f2410c3a5170e27cc2b1851d174a2db42c588eb1742208427283a5170e27cc2b18b4d03aa2b4c92f907116460e040948b3906165392475c4e5074a2e1c4f985630a3a23ac2e1880d101e202c3f287f120224984827852915ea51b40948b23081a2e6432f93bd2b46539456f48eb874a2e1c25c8b5f235a0e9432d8a8691cf0e945c3856127a6213c40985c3074a2e1c2b093d3108e1fbc9f7866b0cca19a43eb88e711d612e45af895116da139471b8f050a5246c43e182369c532d3456f8555286116ae2d589f29bfb262c5434821950e262c3be865f096a4de22d5c5ab074a2e1c5d288211bfa19544c5877d0cbe12d438491f710c22db440985690b8537f61d28a8690432dec6fe8b9120ce2d341d28b8703aa2e945d183570ada3c1442b8b6d06f650c41c084eb0de22ce41858821250e4ba41b34dfda0ce19045d145ab96f637f45c89067174638a42d54e4f8ada27ca714c6ed084a37fe2f393651bfe1892712c1d50ad217126ffc2cd141137f631f8ba0874b37fc5d183a5174237f46ff94771745385e934922a9c27196c8fb4dff874a2b0a6fec6e70c722e6222ad02908aa41826edd26308d6493a6e7d06716f537068338ba29587190c5d04601894a081a1d2cdc1174613643008ac30ca2194ca5c83a50ba62e445af8b6d109215642be83e30fca4d22561c4d90c0223a447691550d3e443456185d70202036c255901f0b29370626c860125910e9632a8a87174a180426c83a50ba536f626c85d69587035c06a860111d223b426c93408c031364561869f0c022e8c2cf865f1b7a15649f78ba49b7b2b0c47488ed10ca176a300c58923262b0c26c869f09621802561cac31b7a37046738ba29b832dec5d2865316be19445c8915b0b062db41f18e369b7b45ac561c65503d62b0a543ca8706e6029459c4d979b2e) (ReplayFast.packedGroup 6 0x190c48446d180e601bc75c8dd5049a3aea273c0d101820bdc039807100de006c014886d0442139c36887928d573b146ec82491d75139e47782dd113901ee54f807a827f01d4039865f0cca516c4d7407b80e601c403789610afa160c44984e7027e01ec4c0413f8b0615f42ac807300e201bc805813f00f7050c03d8f0089cf009c00d85cd0272416a09fc84f0eba21243f285b900ea01c44ab896312b204fc2738f1306321aaa09fc13f1e2e06bc0ba4959829e01c4037812903d63ac2273c5b9029e01c403784e703d62562355c14f1e8e1aac1db8fba92c701d4039807100de3c047c88e1f1f3204fc0b184e78932139a449c893112d25864b189611127190c44949778b9e111a4b1c89712c3053c038806f03d616724a4c14f0182006cab793d123a602ba49ed39b12ae24f4480494580e64e84765493d829e01cc03881431e0e07ac039807100de050c9d88dea8fa7157c820402b80de01d426c84430fa600ac00d894b24b64e2a49cd5191da124be6f582471bd124a61248efe8c8b3724747816b04f1053e014801b029e01cc03780c101a20bcc1acc2211c1107be039806f2a91053e0f7814f00964f420a7c1ef0caa45540a741ef81a20304039806f05f638241ac9362829f25840a780cf018201cc037888103de07549b7435986b201bc06080d300ea0d5c1a688670dd6111422394770c892416246841289cf169c40190bf2382104c2738504918702bc0ce47d380ea01bc3e9476b815a1daa446c6592359203e9f483b08c8b0fec27045778162448a292d09d0ae90d660a7835926d5135e0d781d886b3135c0a780cf00ea01c4037802700360d6427e81390c8a3ac47d290cf0b9a15f429288f3130204b47528ed50a4e3b62292c07100de006c01384fd027219142be8eb10b9a14941ba807109fa01cc46188d5101e403c42487e506de56ac79889148a4b01c4037801b004e13f409c86450afa156403a900b10921f941ba88d520820f7c221435989ae053c446814f00e201bc9d483590b3a15e42c181f886b3034406780c100e601c40f7858306b20c5c1d485770a4a3c522bbc0d1019e0d6418b83a9018201c403781ef0b0619140ca814f00ea01cc2b289050aee1b044b1892902d638ec18c8e1e920b01c403789851c160e140b58f1086b3053c1ac837511850d6606780c100e201bc0f785830c8a0654039833f101e2414a60837b0a260d64a5d948d07fe24bc2b2897712f124be03a80711fc23c547978d690a4e215c9c0492b80ea01cc038880f123d24a6038836f1e220e1449448778a22513a355c07500e601c435548678b0216240fc46ab9fa63c6a29ac2271c61135e380932303f1053e26b814f01a20304039806f05f6313a26bc6ab127a219c4a48535003600a4113959926ce52dc49584d7125d219e0a7807300de4dc2355c605257a14d64a2814f0e0214d437d446d80e601bc7e2414f929211b443386ab1fee053c49746ab83f201d403886ab278e4e5443b853490cf219c236893906ad250e1298e2692731a2c06980d100ea01cc44f8589127a1a1c33290010c1a3eaa433c46d0ab224e4433892e927301d403893c710ee15fc4a24877a7b618dc49e486788da396c4a2889f127a21dc2af892b158618c449c446d9286219c2364e5b8aca21da433ce5b06ad11b64a1846d128a22047fe8ff7125e4ed42bc93c320064dd4879446d9102419c23688669ffb12d43698ffd1256159c824859f0b4224bc35593d5086e4f6c9c4893d0c6624e27fec6d31ffa41242cf85a1125e15e43554ffd8ada21da72dc4d900de162472d4ff78a3a07e27dbc1e723950d963648365235d2b3e36286c10d8e18ac56795a29c530b1c714465787f6195a570d0610d7a17fa2f5c5eb03fa17f254dca9b15c2157456b4aef95de54da7d4c7030d3d3e7e34686931f953dc604792369eb70dc45534f5188c601241e3823729960fa27a2c49b08311d4e32387529e871bc42a993c70d8e33823a8c7510f2a0fa264acc950c7e32325ecc6d717b1026e245845f097a43c404d4f3d8caa455279dc4f10a31338667093968c5b19e43164f3580da126c86047a789fe21321c8c1b307220d743d38763030130161ae8c049e6713fc02683ea9de31b2476dc4fb09f200e2727c0552056031496c8e4f03fa3b6c30c8f9e9db73bc47a280552056031476d92d89de3015481580c525b2393c0fe861b1f3d3b6e0fe9413044d3a06044808b1f6d31ae62e864118d5393e02a81fd044e393c02a80bf2055393e2fc8edb059a233c0fe805500de393c1f982cd1d013b6e02a81fd1e8a3b6c7784f0b89221a442604ef19e8608fa76dc6ef1de210ec217805528263b6c31291730cb61b0c2f6851508153bc67a28ef102360c3c0fe80552056031478592d89de30154815805503fa01bc05f8ef09e174a1c1134ef1a2fa089a76dcedb00aa45d276dd413085e4cb2769c101076e0be2754c5db0386174a753c05b044d3a8e7698e3a9d3b1b0ca1a94630b293a060398039047e08f427d92869cfb12ac22c4e7b81e253b273acbbd24364802408c091102139ce043912c9ce3402c809943e9cdf01bc02993f49cdb015c2054e6b89224ce2734d0050d1e3f1a681ccfd1a0618c467a4d9781120aa486146619b2e1982733ccab229623da731c6591cc608748be4e658d821b143134ddd9bba))) (q (ReplayFast.packedGroup 6 0x2c3a00dc01b1e75204600d88109357006c7b8498580363d0a4c0c01b1de125e600d8eda92eb006c670496f80362a1a4b5c01b1cc5258e00d8e60874b006c1d2460180361802410c01b1041258600d8e1690cb006c432473b80361cea4adc01b2681256600d8aea92af006c57949498036415a4a2c01b216d005e00d8016927b006c72641278036049a103c01b040d24ae00d959a90bf006c42f492580362f0248fc01b24a1247600d8e1c9237006c65b4919803639e248ac01b273d243e00d92dc9217006ca88488b8036222a448c01b1121242600d8a3c9203006cac648f980365622479c01b1bbd23be00d8de491ab006c9c848d180362d7a464c01b29cd22e600d8fae915f006caaa489b80362b5244bc01b2925083600d820c9127006c54e4889803652c2262c01b0989220600d94f290fb006ca7d487b803645f2439c01b266521c600d90b090db006c95d486780364a623e9c01b12b51ef600d87bc8f27006c91047098036492a368c01b24591aa600d91608d13006c8e3453580364722278c01b22c5139e00d905488db006c81840db8036036a220c01b202d00e600d803886b3006c27843518036403216dcf1f0685078e80d81e284bf166427c9468845f0cac75741f98cb646b20f7c65b015a0a8a0a7c37103f504fe4648b2681a71b1c59340d1831a0daa067d43928c901d600d87d51e6209a476d4073808e09fc0f9809721de097a038c3b70d0101be0809206805708e49474029822a0562013d0d502b1006e067802b0afe033c014802b029e01cc038806f01a60d2c00d887d113e4dcc01380750a463bbc12b8dea80eb053c01580d30696006c067889f26e60344014807300de389c12b8f58804f00a403a807300de3d5412b8e22803703440a7802b01a60d2c06780270036418437381ef027224f409f88d5272604b44a241ef805603440a790610d7e033c014807300e201bc00d8513235a07ac2ed8e0903de22a403c89fb0d1104fe068814f019e01c40378027003613f42af813903d6378a069c0d1205200aa068c8670055033e015906703f101ee1e383e680cb0c1c41f402b80f600ac032897503f10306a6c822280f700ac03d80d10182033c0a781d111024ac42cf818d28e224044858441121d033e01581f8818300ac0fc80c101a201ec0e8802b1102271436c896f2a763c12060c0d100f607440158881045e0b6c4b5856901824ac436f88810b3e1714588818d10160dec80883690e1223cc35d86c5027e0de44e093d111710306440814f01a6033c2c585b7130203042d083b908d90b6e015888100f60744068822f204215b4427881306a20b6c0fc435183a20d4444042dba5620342117c6df112e21ec782859f256208ba068c07b03a200ac44082db01a221ec44d84410b3e08bc279835888831b4c78240d185b601ec0e8802b110215b4220896f194a213c40985c5088200ac03d896f0a6a034448044418056220416d807b03a201d403884410d521b4c782859f0a6a139c46846a9910215b40e8890f0a6a1714354812d11f114d60a7807500e601c42cf81f912561bc448f83b527cd1106015888105b615b403d81d10db2402c7828849109e1f9440985c9096a034429a807500de162c4c2844107be1f4a29ac59f00ea01c427985570dda18ec4da40d18056167c03a807101a20e2448c84e789e601942ab40d1805622042cf80d1019e0c5c1d582db0ada01ec03a807300de405432f84e7123226ac9ea819528b6247411a891b1d923882273c02b11020b6c2b690150cbe402c42387a10b3e0344067831707561b6403d806f060a0c7c54f95051d46162c0ca89aa85b7053c03d82db077225ac44b8027003604e401488f3025a14d216dc14f00f601cc038806f05b6242c19f83b7005238c216dc925138a0344067807300de0c5c1c483ab1f1a094471d40c192d6220444b8569138a034c067858b0b6e26042d08fee80f700ac013801b00f607e409c835320b6225c43d887105b6030444d4029803600a43c9822086b301d403885570dda18ec44440c180ea01c49ba84f310e618ec83f88890b3e4f6203dc02b01a6009c00d81f90272069403d89710182299c38240c1834a006c0698971018201cc014835909a2536438280af044e012cad2435981a60344060807300de006c01484e124f20bdc1ac407b8036009c09c802b00ca0c5c03d84e70f260694039806f1c12053c039807105321c1435d910b10d9139e0a7801b004e04e406880c100520bdc11084e70a6a0f040a78393112501ee0a781a5075a0304038806f003600a4a6c822700f622bc05786530e0a35046af8d0d21f2353a03dc77d029d00ae0a7807b09b21df403d807300de006c014802b06a608849b8453580e601bc36885351bae091c6ec45358492094c762402b829e01cc0388027003607acad4813912921aec35a886d06920ecc015407b80f614d2449c371122914d6039806f0052006c11080d101820bdc704407b80f6053c29a807300e201bc3c988930e0a1aec35a83490766382244ec16702c2341a449c14f00f614d432c88930766567467448938f2601cc0378e088f27006c0149215277514d603d807300de006c014886d11261c1432c87930a69224e06880c100e601bc00d802905ee0884718486d80e601c435d86b506891e4e039806f052e4dc203dc07b1216) (q (ReplayFast.packedGroup 6 0xcdc1998fb31e2a3f4404482b3036e17246c0844728be3f8484f88891d320f148a745c9aa0a51321cecca50a5a08e46da86ef245e0e746c0945f13010e763778db5194a14b436484e304723fac7f7868b062e48bc31286a5081a10841ce83390fa63c547a488550fba42cc41e8ed728ba39bca2784488a5b186c30c844728be323c35244d584661bcc142858b06ae01ac3168feb1b6a3fbc65286ef0c0a1a2c18b8f9709aa189c5a6867d17820c2c7028fb3268e1dfc3f088551e924f0419f81bf20a5135637786c30d8a0d1478f8596873b1b5c37783432a0a04ec296898480d7329414286d704661bcc31686f5109e204c2c583571fde137426884b50dde1a2c917839d00d6135411d91ff01b63ecc38d869b1b023efc7f088b3066e0ccc78a8fd10a4e26144ab8381075e172460948b38de618b42c583571b6a1b2480c825e8e373fc431294631fd2191c60081fa89ab1bbc31395690d3610cc627406b8c0a1b142f694691fd2125403591ff0c3618647d98fe11fe20ad43238edd21ed01ae377860506820d147cb8f1f0396464479790fd24b23fc40da8fbf00d63eca1cec6ef073a08ec16d839f01b50e761858341068a0e748f44285994a0a14259c0d9018e132c33d9400850b1094377871b050a1b1c19b8556850b1c6c11c8ca509660a1430c86f306ae08ec21284d5116613cc11c956704761bbc345922f28fe155c1d380db01ba25d46d8861f1b5636dc6d78db31b36359c5d1c1bb00da0224159912892eb187c47ec7030d4d22ce2ac865f0de60d5c652922f09ba036c0aa88b306f61e6680a944c89ab1094917947b0a9e1ae40aa897509aa036a142c71b047208ec652842526a61bbc9178285286e00e43618e9728fe036c26e807f0d4a110c6d88ba3289e069238dcca5084a4d4ca0f88fc8967109438d84cb0cf612ca38dc71b061610949a986ef0de60d5c47e8e5b0f320ce427985568f3308ec18586ef245e22cc0aa853101b6187c26e87030d4e012c3cc4e5b84761094377922f286e1b0c74b947f0672036c26e86a50f7a1e6247ec6f306ae1bbc91786292ad20d041a2867d12b247a403f84dd0886018c9b8471b86161094917947b0a9e50d435c81551cb60ce41b3823911fa25d426ac4dd28bd08ce65284d5046619f433d865f09b216e4377868b0de60d5c76c82391b02186476d859f1d9215642e693ef1de2559cab6871b13323cf4a4d471b9ace36ac6d78db31b3606b403680ef091a130404482b30e353bc618582db039e3bc45d1897e9de3136479e86a704de1c0c364858f06d93b2626c922f088e517c81580c31d911b5e36986d69db7329491782330cf619f426c895a9db31bcc1ab8ca5046619f426a8ed906160c3c76d956d067e07348294edb994a08cc26c84d50cfa1bcc1ab8ed906160c3c2eb93c112620cfa76cc6f306ae3294119867d0cf61354377922f06820d1478f81cb02b200d4a1481211db2166c55b894b22364dc276cc4d9245e256a5d9c7bd297d255e3208c48911719046304233994a223c32a84d90d4a55148508fa924721bbc917823304762e8c340911b1116189422185ed26160692445cca5111e13647d486550d4a08cc11d86810bae167c8ad855904721354377861b11160c2c4ab8aa30c822d224abc95729351b5e36b89858c8233324abcbb32a9d222e85080270de60d5c3648343253a163ca5f4233994a223c32a86f306ae136435295451f521354377922f1cca189c11983451bb201c478f91e909eb03dc0d044d589b248bc212857d088e10fc445945f09aa39b44638037172213d44c2833712ad3b562db8ed18392166a764c6d101b607a42ed4ec586ae0d0c0e6802685b70c2c16d4519853e3a9c1504405880a04dc28c805d034a493c75dd14908b13a9602590a09d470e7c3de80a49d2f1b0c30d85569d2b194c84448658d9e13ac74a835710c93a5631086191b260cdc99b4865a45e21940e783a7244e0e94a5d4e7984720a14275922f02a6398e56a80389cc318a4732940e95ab4c7428a48658dde0d0419f8547283d1356917865309aa510c4328ad49cb71b0c2a195689c9b25bc28c4e218aba15ac4f54e1d8cf6108c3144e17839e036a705c37129aa30aa652c6411949338680889f50aca1b5c3778ce117520dec38588570cbe167c31386c31e61372625882c301b531ae3798dc918d5379636388891bbf10049294c29972e0dc46144dd98dde0b041618c3689a7160c26983f124c50b6e16d83689b930dd493a44d38b061b3c2768cb709a635a609b889699c30c2c670836888a716bc2ca845311c2115ca344ce19e3e0d22652c64317260dd46528c5c915f48bc367882d08ce10041f883a5115d32de36784ed09a6146420083f907e22ce401c4ca586e25354612401b826a006a342c6ef0c4e55a4211868497832d34a924b5f8736036a588c5a10ac24fba587c4f512ad2bce0f5937495d7194c8a14ad589aa176a54fc1eb219648ac8539273039e071c470947d0342201c9244a9d86a62582543c0ad03411c760a1871c92c307ac984896111591aa6354886494cf1f04052427984f205ac6e44a3d837e05724fdc05d24f9184630889fb1e7205ac77149fb8c2237ea4e2c9c513f6117c22e8e9293f73f5c2318e94938b3a5c7f384611fb127061a990ca936b03dc17d49af84064d3a390d35d0e42) (ReplayFast.packedGroup 6 0x1bcc1ce858b09e61bbc21285570276041c221909f00ee1564652806b0efa1814345920b034a07448168023112a1164244867b1c3a1a7c19c832d0566088c14384050bea05e43699234880b3da47b78f731eea3db474281bb05760f1c8a741798dea213c3ae817920a10ace7ee8e931faa3f7c7d88fcd1fb2021403682b301ca1c32083cca500d6101408381eda45e174c75485db0b5e07b406d84e7239d041e652806b080a10ec377922f11c217342d885af09ce1a9447e83c107861a24192810707a201749c54405873a01ac652922f080a134c296842509e654d42d985b5131a364c73684e701f63ffc5c8452d88ca26342108423081616dc0e181c92afd1196061846489a710142698425290d134e202839d194a01ac91784d30842108c217840b00ba14b41cd839909ce036c0f381068aab51c40c8933e8a5b0e7420284d3084614b4210840b28c6231c2aa8f1f02b206fcabf45558dde0d2436385948a5b32940359463245e360435284e7030e1662269c4471cda13e41e78594880b1bcc1ce858b09e610b44638ca500d648bc20291170b6616d4273832706662e44a10840b076a01740d2433386661722193c991077a0c9c2e44405994a01ac379839d0b1613cc21d842d0efa088c377855724160f3c22c867b1c3a0ce419682db080a134c3838e4704ae3dd2269ce3b04ae3da2202cf7304ae39121d3c4e7073208ec33e82d0805717bc015439f83da0edc34486a4873b48bc65b402b847200ac80e820e868b1bbc1a2435987360e643c8434586820d0c11d815126790b6e320923480d71bcc652806b0dae48bc202867b05b60d640e7806b194a101437986d705b648bc33d8359039a0d5c3778345067e0d0c6c0922f1bca32dc1f890e908850d6626985b6868b329403584050d2e47da16dcca500d6101433e867b0cbe1b3c377922f05b60dec2aa8345073a08e430c8333074e0e7c30f835928be15643cc43a78d9e48bc06d86c906b2100403f8442873b0d149178ca500d61bcc36b84050cf619f42aa895b05b60d5cab494210bde17b40e58159074e007c4644345a45e3294377806b0de61b5c202867b0cfa0b6c1ab84211b02185c1ce94cf23d237941a2439d86164faa16dc06b09da53ac3798ca500d61b5c20286ef06ae14b416d865f0c3236042aa84ed0c3615641ce940b245e19ec33e895b0472559c34580db0d02037465b8195289a088c80a93ef16222bbc2ce4681a45e1ef43bf461b8d9e48bc21f945f07e224922aacca5080a19f4035922f0f2213b4a75452d8de601ac1ab86ef245e0d04a0f84211bc910163798357194a01ac36b86cf0dde101438d86a50a5a073c16086812b52186c31286c3039e155487e461b884616da296c6f3194a01ac36b8357080a1c6c37788650c36568c31283430d8614b478f81cd0b06545a38dc6ef245e136426582ab0e3616dc11c84ed039a55cc1a18625061e10842188e62880b329420280d9018e132ca0044058de6329403586d706ae48bc2028807047625d44ad8957194a1a949178ea3074d25d62028ca500d61bcc36b8357100e08ec917879112af071ca0548078dde48bc31386291cca1b0c2f783451e3e072c0ac8115100e1a945d990fc900f47f42158516880b1bcc652806b0dae0d5c377922f10ca08ec202895b0c36568c31283431e3e0e94792461b8de60d5c432806b245e08e4210861b0dde1bcc65286d706ae201a459c6cf06b22492403c6cf1bca1b241a183591e3e009c0df8806880b1bcc1ab8865047208ec652806b0dde48bc26c87911166568c31283430d8617b40a88405007122ce379922f06ae219411c806b084210c42158d690a3521963778c368daf13ac2bc835728f61b5c33e88648daf13ac2bc947b084a364c73c8e6085c31b5c25a84d904664fbc82482e09117393c22147918996137406d4677a106216a2e4c9750d4916767b68f5d1e6e2e8c7b7423384661904259ccdd19450cde1b78b2e850b2e9454d42338c821922035cca5096601ac2cf82330dde32943798317245e1724142862d0b1622cc3628337064e0ccc78a85b70186070c0e48f2f010e043c33b8feb131a0c9c7a480ef06663f4419b8f15036e0c5c2108d8111123fc424882bb0f2216740b080531dad19de7e88f15036e19dc312865f0d364fbca42888a8cef3d2478a84330856390c2ce86771fb522ce11986f3050a162c31685c900d63294459852d06ae36d415586ef1d8922ce11986f3050a172411d806b0dde329491784dd0556036c0e690fe850b1724035859f084a0a14363830b066e568c6c9865f0ab24fbca26477f8caa1462142c4250b9201ac11986ef194a1dfc142862512ae08ec37786f3245e0d5c1a184f3116625d24abc23b245e05542a0853701b625d407e9534850b01ac91785c9047632943bf86190d4a0a1411986ef0de60d5c1a188b39d4655b23bfc5c9047601ac3778ca50de648bc26e80db02aa073c87f45c980d608cc37985c905561c6e2db81cd20f5172665286ef0de648bc21286292ad2507c33e85b501b613745b08285884a48bc0a9853728be2562035c2330dde329437982850b1601ac265867b08463874296862489ab112484f8486873b26144ab90150702190460a406b850a1b5c11986f30c5a1bd442387ef0b160d5c7f7806b1fd6123c6da8605245e13541ce830b1c0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d3c59d927b20963382092c643080a04941bc8adc824b00ac20283fd0aaa04941088601159217ec096837913b90496202802b07fa155430085e70d9a48bca98877907be0fcc2968889124a04b414884e30472141443d87eb024a213ca5f837120ea30d2301cd5b005514b62968e3714e1155637784250aaa504c9b284c929a517ee37a88490fca1e5ca1783148a131bd442487e50bf60f7c28442918bce1bbc36693650c4e108c14846018aba15ac296411b8236513a2ffc659161917f631d8b028b9319644b1459d81aa030c17b43fd87fa1014321863b09be382c5cd4557857e041417b44df8c8618ec210d13d1735102606280d909c10ff6202802b0dde179c1fe83ff0bfe155c015840508120ff42f383ff0bfe155437786cd0886108c210859d0c4e0a44363830f09bd167601583fd07fe102422184210bce17fc9178239258622ca296c64314990ff6202802b0b3a100c1fe902b085e14b21fec02b0d9a10142f384090aaa48bc2ce840307e62224379858b088e108c1fe86ef0c4e0a46377957d0522009ca0143fd80561b342ce8403245e179c1f988890dde0ff22cec02b080a10242aa85e70dde1bcc2ff858b0892155e02a902b1c9e482431345558bce1bbc917842526ca08e42aa887b1bfe4d4a2aac88b0bfd137e366922f1c99102601585e7080a102426f8659286656bc270852da412504a26fc02b0812179c202943309c20314904810301f21a14a09842b0bfe436c0d2440989421294a09439d803e10241ce83f70d9a48bc2fd86c30d7a393226ac5670aba31ea266d22f099a25ac269c0351671133655194a888db0dbc5984405a9b200aa1fec23913010e9e5fc8b44873f221c34f439da45e180c2fe8409123d0ce6853922f13161df43008622864f0dbc1ba8b3483db0fc444b402b8c8218ec0158ca503da0c9c19c84d906ee0e749e88af8873b3ea447e804b23b107b6015864103da0e7c19983a726aa0dec3eb88572a760e721d3c3270056190431d8c22873f19041cf856d03d90e9632081ed0b420e721acc6410de607b4824863b1e050ce631d8c58844b00dc01182248667190419943278056329419384d906710c9e652922f064e00ac1ac439f8c76296a193c02b194a0ce40158327194a1a5c34d84d105a249140f0890f0efe0a8401b819728d2554a1acc35906710e7631d8cc486731df416843338c7633b2193c02b194a262c168c6410c7652ac5c741ed8c7633520c9c1e1030e4cba0bcc4f31b11041e31d873e80d707841df402b994a01ac015810709b249eca38839306161bbc3be904b02f20d22083c02b194a1364652806b005623840f5905f0b3e156408380c303921e34447865f27de1904614410780d63294015810703da064ca1e82d1287a064c0f588e1245e0c9c27386a516724c944bf4327a45e031c256846d0666045c3c642d183d6238491790e31292322c2568a7a83db329401584d90056329403581ed03ca56a20f6c06b194a00ac0f6922f2b520e7c92341ed994a01ac015922f11c207ac2d78948832748bc74a8aeb0cf6139a015c06b194a00ac1c981ed014a48bc4c59245032624520f6c77d014900ae65281ed09a200aa0c9c39b03c24912015cca503da194c03586a70d3e0bc433d82b30736266435d802b02aa500c3108192805701ac652877d03da194c34f867b0d4e0bc415994bd0736088c379802a83db01ac08381ed05a20784a1e8b39030e525a168c1ed05a201ac1cd8ca50d9e07848eb83c085a3041c0f690e905a210944578443118e0cca168c10703da43a437982d10b160c9c463844885a301ac652877d03da030c08381e1026e02bc0c381a083db329403581ed099613741688655056507b608381ed084a22bca1e8b390667513c784844283db041c37981ed0b160c9c08b88c70892427c87a81a0864f513c784844883db041c65286ef245e07b42db867b08460e9431241ed994a01ac08386ef245e13b4975924f02b2518c1d291f70c4a55a434c8333064d041e652810709a207b2159d22f09ce47d406d41ed994a041c329806b245e4434353869f05e219ec06d81ed03ca16c42eb41ed80d632940838653221a1a9c178922f0d3e19ec06d81ed032251c20f6c06b194a041c32986a705e21bcc1ce877d0d3e088c33d910d245e036c1cd802b084a064a015c6ef245e162c4c684211b0213541fe888900560d240a88038820f01ac3778ca5020e0acc185839328e249ec0f684df099a0ce482583491e3e2e44a34920283db0acc083806b194a02941c9922f03d90ce6917898b0cfa036c1cd81e524890b46917835905a20ce2159cca500d6041c15983a703c20b46917835909961bbc3c884e7122a08ec16886270bde09ca1d3cca500d6041c91783590672061c0cf4339899648bc4a442b3a45e0d640f6c98b248a078448a419389e616d4a3f41799e3e16b488c9202820f05e4035903d194a01ac0bc81ed0efa088c9178107086a108c47085b109ce1a946c08e08820f01ac0bc81070886427cab74179820e3294035877d0dde05e4159947124f6064c825864f0aa90ace652806b056605e408384490846427c0d2909f0efa48bc07d902b004209cc0d181e1074e26aa159c179020e10fa0bcc107194a01ac1ce86f3245e162c21284f30886427c0bc85370b6616d427386a5064e1a2407d81a482f3) (ReplayFast.packedGroup 6 0x15b61af8e2882bf0cd40af456b89161da22b3c2af1cd5033606688ee8abb06d4400454588be214229cc1710e911416076910e808306bc0204231835e08c205dc1b50175137e07a938e87ef48bc484439d891a470a170c1af243908ce066891a845b0de4548422780c2102a050c5590bb618b200dc0a1045a08cc10e865909be53f400d8643044e1b6428282e1025a15ac2fd882b0a71006e91783ff07ee0e7400d80388a73190c113850505c21b642b5908089bf08b41198659245e14e21d2cb6f06e2303a119c4df045a028401586f3074a08cca7e83790a890e9632186168467029411983530749151632185fc89bf08b4050922f09be02843218ac489bf196426f85398bce50cc996896307e62ce2277cf9f1cd10e8e0f592a92add0df61ac8a7d06e62cba1acc3791eb508b6050822d0c8613bc379802b04660d6493a835306fa2584453857d074513be050864318d513a6513837513e908ce2c18a9c845b02841168643046504960528124866751e44ce422d81421bcc67486d901421bcc93a830106e2190c1be83332042211c3d084e907461c840a1906906b20c841bd822d0c820284612818d027e4dfc46b836b095246fc73244e9a042211c3d088490f2e1b64015842504be0fbc1ac856d025a3094a22937f0496546a092c1250c0513360528554896712cca2a8b4e89670dbc9a2440794460dd44f74327864e2ff41b88b4887fb198c6dd43eb99e618cc67d43a5a86607ac86583a527921de493e81a50342045c09c43a5aaca13bc17ec29505f90e8e3208cc88707057475781bf077d0df63208a5c86b3190465743338c82335a170c63b14c9006600c87b707d50a262b3855d16e9063e44d818e844f00ac1134233805619045f042278c762f9a0c9c3f1110222f2050c0a10f8202840c984d1044e012c8e942278eae02820c9c0a10caa064c0258704832702843ab80a100561bcc30084d90142064c01586f3069e08cc11381070056028410e8241245e25ac34d86f300560d3c26584dd014248bca87818f0c76313c1be843d1fa1089e91780a10996064c4b5822700561bcc1a78233043a090417084cd06260a22170d52b08724dc2119c21d0d9a195401585e7296e54b4ad78439159e0d44119869b0c3e313a119c655005617fa0c9c0a100561bcc30084cb09b212d4050922f032608cc3de802b0daa0ccc1ac8179074908ce26c8193020e089c32f84cb014219548b7950f0466547428c42278142195435041938142064c02591d68327028426584dd245e089c32f867d01b605e40c9859f05c108ce2a28798844f136432a802b044e08cc2128382844f195401586f3069e101c1fe82270a8a0e8c7dc82591c75089e1fe84cb09ba136432a84b3044e07f48fe8fbf04b2390a259c0210f9e13bc28c8de11355101e015829f1e9a392a201c37106ea2ffa1fec4331c9e18a20c8c19107fa16643638e9087fb06442cd42898f7a0a24745418f806a007c485887d04ce063c06d43f5a23216621bec53906f90fbe35d8ace870750dc31485ef1e9a1462168c6331491088632484b28143536416880a1044213642c195a9244e363c0f481950b06263487a94630892143c2cd42f3814a1a1216dceb515690a16142837306e229d2142ca8f06f22c5212fc6ed084a15e42758d6d08cd088605280a12b321a920c9c791030e097ca7540a1a9b2064c26c80a10ab2456c82f81e90ab21bcc4c6842507ea0ddc20340a1832600ac37983530446028411083fd043641b2110c4d9245e432c11084231c3a43ac4c180210705028601586f306a6136491786531d2a252c886865f0cf6256c2cf822121420bcc1d493ef20fa02841f7944d11024dfa110d22b153e0bc444d41938326029416d83fd0ca252dca968403044217ac30d828485b7064c052802b07fa0b6ca9688390c362f6437a884720222a8c34c8ba5289a171ca8394c714f10b6e0c980a500560ff432894b72a5a100c11085eb0d02197c5518699174a51347388a7883270b6c052802b245e0eac369865109d2064c15946d3814a1a921c1c38308851a9632085558aaa2cd41b98a828757031406180c703ce0eac4a446998d320ddc1b78a8e8d332eb41b98a908d0b2a8c5d2955d14f10b6e16d9433014a0ff65518ba50c822a0a16dd22f247219ec4a584e703c20bc432f943309a200ac379835307fa0efc1bd901505b51a0632885e70c5256bc3524625a8c64c2a24ec49d0e19188602f80388a8b00ac320854487fb15641fe82328c371bb43bb43fd884a2632148c29107f918661a9922a8c2f180c1bc90b48c072a241b98b3a8bff1a8441c85fe8c030d4c19c45ff8d3e10ac314456d825a15ac37a85fb109217d43f293b28aab0dc41bc8aac8a5b07ac0524509822a3b9a282c63b196913be02d805f03490ff65428373014a2cda148c37906e202945574239a88e329c2b68a40824b0de41b880a5156100ae01583fd024a08e414888e507fe160c98884ef22b2101687a85db09b64492148c02b080a04941fe82390a0a196447283ff262254c436390db05211416acb802a8473569c0154125880a00ac321863b024a32d45cd8cfb0bfe1b4c31d8643173600ac532856b025a0dc428485fb18561b0c108818d110a3baa092c64307fa101401586030cb204945b78ba91512155471086d316fa1bd4423837706e6)) (q (ReplayFast.packedGroup 6 0x386c6758cf7133a216c41287d504b6193432585dd089626cc26289d589a617223eacc29185a2c1432c89b313aa036c3ea8c330d8e06341b647d589521f52619cc29164e30b2262c4c504c91ab62fb87eb0d592e76a6a8c2918592c165828b9c98572e748718c2b05da2c12615cc2b160b0de45824c2ba1c607ac0d082991ab633a2614c37117391c367f9870d1e31258e4b18222984b006c5db4a599f463f1c1268e50916722cc3ab4a018b4244746dd49ff940227fc25c8a02946f28dc53884b914b1308e028883191521c12140c3c908c220c414080989803128c70b4bff8abe156c4f64a8195022e525fec08923a925fe4c4897e97f31a24046897e97eb1a3425f4afd824e12c42eb47bd8f7a46ac10c8a8a8f7b46ac57e43ef80620fbc3de4bd9839e219a5e0c89b031a3eda18ec6df063a51e48374bb3a65a2e962168e5e86671b7c199831c97470d343758356801f003c8914b9b956e165a241c48318f12e465c88259049e388a5c8ce3304a23e1a2f4d463271217a4a348442971f01b4045849321852da60d281a1022e3c2230bc6171692085455f4ad98b0224a24c2c53b02b522b656c821516d11d468e689848db70294138439f873e110a2bec0a5243d11a61f1941704221df44c58b9916f612d432f825b012a4a8482284688a5315f4456440f89ca1b6c2d0855b1b7619dc589885b10ba21843f287f11026498429485c5009a20f420787508f13156c2d084e50f112dc64ef825d14352d9e568893a85370a6c99a4b4d8916117442c4b398e9e1ee429384992b6a4f8a591c043224635840738f409253056c0ae801f018640aa459c92916462cdc12388b30a4637aa59bce110a4637a2591d3ad04a609349d74b1582e24e940b58ea0961f03545874ac59bc634d45628b2302de379a562cd351ba2374a494cac50a463bcc4948dec9623149c7294b0f81860bea586cecf1c5a058c7864b0381b244ea57dc3db28d12be67248ddd02e205946f84aaf834a2abc0d14aeb9afa035456447499c1a1d240b2817124ce37b23a4c7491c4e093c71a4acfaabe0da2564c10105f52b164598f62956b019c0368e3e9107160c4414a9d8d7e2a723a0c4b10e812ace7c884991f312ac6ac28a6e87431bc444483a100712abe0de8d7c861f1bc4187492b92564efa556ceed249d26de2e189b727c126463778990951331344d88c6c85b30b7c16c8a889547085c10c89ca861f0c3cabc4a918af22a4254fd4592a110e6e78f880080d70e6c0354a9d8d861b1c5e04a9b8bbe141a548cad503d92a065d38631173929f653e8a8b06e62cf253ec379156519de33b8dba94f331941ba8b9c944f2e2c8db8b70937f325c1f18cbc8ac334dc7bf44d589aa15824c8d48b022a54924c2c30b0db126069d581fa923309a4a8e41ed83da2462055c0ab2545250e93a8379128524ae056927911970684163c117289d083646581eb015a06840e4865b261224ac2c8932721c60b1c1064975806e4bda4b1c29b2ac9188e1a9862292b71684496450787c6141a19ed0d90679109e0188426868b0c3c1a2449d857612724acc0ef2ba915ae1e4856a80e30b0403845ab8dba16aa4abd5010e0925260c681a08f5715649314453a612114c3d545b79d2216da16dc0a505b5250e320864315f524e67158412924b0c8c1e0491f84860b2c1de43a182a60e8204dc0e501351cfe39f85da92370dbc5a0491583d64cba485cee124c50cf619e8a809213072406d48efa56e0ecc1b348e5818641aa464c2dd1ec917c687a8446805f00bc01885f0918b427c8b482a09187015c8168fe2917b162c4c648b3a75a388c1238e32914f50ac1e04895996218fc65d42fd80b60bf2447cc330c7e309a445ceaf02ba06fc9224883898e491a241c483190d2196a338cb090571e4492144838ab6320a21fc43f088a127c415420d841a120a263c4c71bf9215e658856919b11eae3d580da90a30d9c74583a88cbb11dc32e484f94da29bc3318a7290934c844bc8596908f0364a2b4839a292254a415c0ff09c10be616182f8900f3ddc2fa8ff487d70fac68146378c6229ba1f5c3eb0c6e18f46764801aa2e165a3ebcce514dd109e0bc878d11a10fbe21383ee8f9f118473347bda6b62c3c01c47999baa091c6eb479794da29bc83c8a728f1b115c06d477f85820bda3bbcf9702d63c023b4c7690c1618347f247699f2218247cd475da1d64a5c1e047578eae4e9c70a824d1ec91d5e7c489431eb11d263a4824d12711d2676581631e0d0ae607090a285630ac415c8e2e84ff3d4c746827f1f05003e01f803d001d1cfe25185d48e434dbc03c8dca8e37240414e470d8a4e3f9237ac10309c11bb67f2860d1f351a662768699079e166a36cd28912b2249236bd56117711ab635685068dab063457b46d386e22fd22b0cc730ac231c2352c0eb22450a261448b650ac22d9a34cc4ed29ea502a342c37516391a065a28379157508b6a48822d162d19f61bb8d208cf7294c25c8a3083df1dac03781ee8c93134c8c0461fa77e22e4132461b86f2276230bc219042e29e2301c15d25063b3479045ff82ba4a0c76680c3037e230a066c0d9019917f606f88c48bf70afc6ec4075a64201d2078c0f11e1517ae06f88828463123c118439d81de0e72170c0ef05c1143e07389be8237143c08d45c785823b4a119c0c70465) (q (ReplayFast.packedGroup 6 0x3740408f91051e3a3422680fd1f0a18847c7846300921a4c66d87db0e620b4a310c43b089b0a3c0408f910002031c06280bf1c3e03c479f886d14f10e8605f80c7018a21b47c280ff1f2a037441982dd19b61f7485f89530a3a2ef216ac45f1f26118c7708f8e81e33a3470f803d03a203c407187330eca1dc416a433b90563ca216ac0ff1f2a0374169845f1f26164479481a903ae0dbc0c042d381ba0262147c0f301ee107a104c51d0a6e143c78040e39e7e26cc70f408181023a34079809d81ee313a040c0c7000210b47c7853301fe3e5406e846301023e1408080fd1c3e02741018f9b01c63bb47c982091ae1080e2488bf481c73e3c07f8f9508c6000406e8d8d23f616347c9848b097a16e4232409d9e7e1f743ed87290e6225cc311408185a610d4627400180023e6407f8f950b7e004679f80fb1c3e040453c400181fe3e547cc80011f220044746809d1e7e03ec0808e1f1f0a00f40408f9307420b5404d408181f6387c0808f85010203fc7ca848f01ba038c25e87db1c621cc4419827704f630aa071c0ff1f2a031c22d846329d23e3a04ec08500da03fc7ca848f01ba06bc04e8959218603c470f80fd0d263e1204ec08101fe3e5424782311c3e03f47c282a91f06193c3ed87c70e6202747c983cb08be113204ec0ff1f2a0374062820301c63d4c91d82770139080e22d8463040508c604080ff1f2a123c06e80f10fba12f422d845f08c63e4c101cf8f079e39f2078c03d00ee074407f8f95018642fc3948ba12aee34e40b68f971d8e0454014851d177a02de43b8f8e81033e6c05b8f8501fa387c0808f3f00da03fc7ca80c301e2080c42a87dd0fb21ca404087ff174219d41188d3902da14743ea4203816e3e140808f3f035e03f470f80ff1f2a123c333866b0102200c2d44081818642fc3948f4501022e8428e8f0102da1f52078cf3f1f36021407f8f950d1a256205bc08500da03fc7ca848f01ba030c6c682d3055e1a4407889590fb61f6479f8731102a08ac73980fb1c6206e47c68f291c3e0e84780803d1f26047404c846302ae3c7c7c7833b09e6080c49e401180023e447cc80111f323e4c04580f51e7e03dc7c2806d01fe3e5405b8f8305521a4c4ac40b781ee03cc0628e31051e48ea053ce7d1f35004607b8f8501fe3e54247868301ea3cfc0798e1f00da03fc7ca848f01ba1f743ec90bf014e01043e88e73002234e479484130a3a3c7a053c0f71f0a03cc70f80ff1f2a031c15782a91f363e0c0538459006e0f147b088350c0a1f2a053c0f71f0a0aa47c182af1f3603cc05340019f32000443f8f9307aa02dc74680f301ee3e1415782a91f363e0c73e80a7814e48f471840b79f3203fc7ca848f016e1ccc39c87290fc2193c7c2810101fa3cfc70f8ba112e605b476340b79f32000443f8f9307aa02fc05b8e1f01fa03ec7c28f3f055e0aa47cd8f831cfa116c07189351ea63b1c97581ff0c4102de43f8f93016e03746198f8502023cfc4c98ec702da30d68dc8ba098670f541578f9b1cfa116c16a8832932703fc7ca848f01ba3cfc4b9872b0e5a1dcc3f084bd08c63e3c21688791f2d25ce79f803d00ee030c4c98ba090ff03fc7ca848f018621fc3ee87db0e521f1c39889731f0a03dc08080fd1d1a3cfc70f845f126a00f45d08ec7132755dc69c8f970a7600a24b9c0ff1f2a24ec7c7892984b223c62178e1e90ff03fc7ca80dd097a117c74680f70d063e12000c0ff1f2a3e6424780011d1a03cc07b80f51f0a193c70f80671e7e03fc7ca848f01ba1f643e88e7302e634e479488f11f2d1f4603387dd0fb21ca402080032245193e07f86831f29000607f8f951f32123c06e808500023c0403481b9102a1d143ec8809097a118c7c785a70a42150e2168f968003031c06280bf00023cfc07d8db1083f29e470f43a19c3e00f40338f85010a03fc7ca848f01ba031422f809b097a09dc13d87d91c623e0c739822b25663ca41b18f8c8003021407f8f951f32123c06281d10742147420f804100ce000470f80fd1f0a150c7c9809b0a9709dc141827b1ea648ec7c1454380ce387c07f8eed086a176449486ff0056264a20fc0ff1f2a037439287d9097a118c7c7842d1f2e10bc70f803d2a8d0e867cc81af010a03fc7ca848f01ba1f440e880ff017e36340338e1f01fa10d4217807f1f2e176443f897302de392c327841f0a96150c763820307423d2a616c0691e0130ae91e8f8281ff03fc0828c4e985306bc0d681ab1f323e3478085371b812fa62ba8b9d8b223ca2582c0291e0129e612c8f84936734e40b685370a123b1a4cec09908c220ae2c88f928fab00a4763464b8a6e3c02311c9351d8d131679f8e1f1a7205b43bd8ec683bb1f643b680e90b82077416f9138868f22241a340d194f2188c5828c29185a03442628655173a26cc1a990a703ce1a249604623960a30a461680d1098a0e5c1ca89b31055131658280d1173a188a18cc267054103462628c29185a2c1418c826701a10c662628cf9185230b4582867f0c96030c06b818503c230ac66f8a871922138425c83188c9713145ce86190c950c666148c2d098a06141b58b9d20120da43638be90cc23e9c7fc83191e460734798464b898a30a46168b0513664dfc0c686c71f6e200479885b301b5131667c8c29185a2c145ce8be906f60e541cb8cfd0dbe) (ReplayFast.packedGroup 6 0x2760018f99035e03fc7ca85bf091e1db43ba87ff0fc216a442a87070d1648247cd4047823e4f92001c1e7008e000c07981a0801310d47c84003808e3ca40048f8f0002000c0f38f3f01e203fc7ca8e1f04122c8c02189410e4a1044746876101ee3e141d78f8d02be02060bf810f1e01011e0048f8f0002000c0f38f3f01e21b1436086c701fe3e5406e80c51b1a011c70f820900ce2c8c4a087291d1a03dc0518f8506ca16447c18f930916365a023c0091f1e000400181e71e7e03c436286c101fe3e5406e80c31b1a03f40798f851d1a01242318965013a1cd439b87390ee61c5c3f089a71f3625fc7c683af055a076c17184b7004e30b485e40098012387c16a80810012387c0798e8d0002000c0f38f3f01e203fc7ca8f4f0eea1f8408c8047079a0f3c7c88f9308be0e7208cc0ff1f2a02040f38f3f0002000c0788f4f0ede1cc42e080091c3e03cc74680fd1f0a03748c680990402117c1e78f9281e306b40d58f8d02be3c02023c0f31d1a000436086c7017e363402380451ea63b1c08c8b6c8103079c79f800300021b1436080c31b1a05a40138f008013079c79f80ff1f2a01dc10482b91e0206ac0788f970b82002404042d39d8e048e4908f2881e3079c79f82b91e0206ac03b820900ce000407f8f9501ba10b47c8848d01e203dc7c283610e52365c7c1820b05a6022c0438f931e52048c00b42d3800201dc0f38f3f085a3e4407880f71f0a019c15c8f01035603fc7ca848d01ba08241b087291b2e3e0c169856d1f190d8603b808085a701dc0f38f3f085a3e4407880f71f0a03fc7ca848d0412019c282872501010ae60018001023e3b9a104c1e70006000436286c1018636340138d3883cf000c00086c50d82031c0618d8d01f6387c0f3802712a61dda0f3c1e71f1e031c06280c30f263a3407d8e1f01fe3e5431182088403000406280bf04ee0a0c13d8f531f060804031888104d908265d087270e6200f416941e7818e031406187931d1a03ec70f80ff1f2a25040f38f290186031406387931d1a03fc7ca8463010a03ec70f8067017e21b47c2800300021b143608d8d004e3c043bb81b10ace183c7cd41e78186031406387931d1a03fc7ca8463017e21b47c280fb1c3e0274419872f0f5e08220a6c2b91f2d027600086c50d821b1c0628d8d04ee09ec0f3400381fe3e5428e809d1f1e000c0a68e1f1ac21c943dc874f0f5e2ef47c885471e0215d479482098b2224ec7c9414d800602747c780ff1f2a037407980fb029a3a3479f8f910a66151c7cb8f010b82082439a8773133d082607f89651f29000e00180fb1e7e05347c885330a8e3e5c0b48f00829b02747c780f31d1a012407f8f9508c614745de87bb0e621882001c09d1f1e000407f8f951c3e05347c8848d0412047c29b91df1f2e0cd492b8f8d00063a32104c51d013a3e3c07f8f951c3e05347c88bbd0f761cc400086c10d8e031c06180c50aa634e43c98e8d08c60e820a6c5330a8e1dda04ec51d01fe3e5404e848d09163e447c9842d0a8e3c042178e1f0eee05320f3c3651f05053604087250e9e2fa2040ce1f1742020204ec51d000203fc7ca8209013a3e5c29985371f223c040a6843b1c3e07748988f3f206e17342ba8f2906c2079caac414d8876000470f81631d8e046443b409d841200042ac814d1c3e02740b9877702e23cfc19a918b1d8d05362ac80010d821b1c0a6842f0aa5053600086c10d8e0cd408f854719a5027610480011c3e02741dd8f00813b03fc7ca83d11e7e06ac6ca83d11e7e06ac28e800101fe3e5406e814d106e15d418b80051e524a4c1d6809c87a3147400080c7018603143c98e8d17421c943a783d11e0215d4794836103ce514a1e8c00107770cd408f91de8413031c06280bf04123cfc07d886d083d0ae60b881951d8d08267c681d10412387c07e805707760ae416ac43b1f2d0ae61048e1f01fa3e141d782ad035a000c74680850a3a000407f8f95018602fc2e082b902de05a47638f010a8e1dec7c8888900da0f1449c42b9810a21d415c4209835a000c74680ff1f2a00f40ee8f970b8203d6abb80098e561dcc817400381fe3e5406e80f301ee03d470f8f851e7e0ebc0d681dd1f2e0274001800883bb14cc1048f90813b17040b991412aed00260b98067035a14140ee400180120004040c09d1d1900060048e1f01023e5c00080ff1f2a030c1e88f8f05aa1ddc0b892571d8e3e442a3802885ab0b5405f80c7000203142618f3f10da3e1400485491c3d0f4616a80bf018e000406284c31e7e21b47c280091c3e0f442a4c54b1a4915062458f9287a302fc0638001018a130c79f886d0012387c0408f97018636343bb81711d8e00a408a85490a820f444b78e3085ab000407f8f9508b60b52327cd8d0e09130e0048e1f007a02047cb800101fe3e542e0957702e61c9c39587310ee627cc79482d308be20aa004c0f31d1a03fc7ca80091f1e118c0408f9701f63cfc2e080fd1f0a03744b287390fc21a4c2614009801211362178f90801303cc74680811f2e000407f8f95089a3e3c004862388b6117c7708f92801303fc7ca848d01f63cfc0798e8d01023e5c061839d0fba1f6c85f8731126a3b1c3108009082614742918b048c4303cc1698e8c889b03ec79f80f31d1a03fc7ca80dd08c601241ce87db0e620262040c0ff1f2a)))) (q (q (ReplayFast.packedGroup 6 0x324013806901ca02146c6811903c245444cc806f1f0505660718f8f01770004194402d80063c040bd80e31f1e3a340088f3f005a02ec7cb87771c3e10bc0ac8f8d05820edc1d441599f22148c917802700d2039404281b702b23e6446a8f9b0ed2572c85f8f4482b33e4407280850b7604641628f9308be409208ccf9b0ed21a3424e40bb81c63e3c0bd80031e0201a474680e500223cfc6c6843b1c3e058c763806100e23e3408c8d7d032a173479487051f32043c24780bb22a23e4c7c183cf057a0a3443e8270823336340088f3f02f601c4915817b00223cfc0018f011b1a038c7c7843b1c3e058c76380711f1a06dc0348e8d01ca06543828f29021e04647cc848f22a23e0c15e828d0db504660728085000210b47c8848d22a23e0c15e88110e763e6c7c982bb21924a9a016c0111e7e3634038833e8007000c08c802d1c3d04660088f3f037e056400f804e805b04647c880111e7e000cac98ec71d1a05ec0df8159005a009c022815d000200ac0c08f9303b61da431480d10e02263c54f418188be151431c80fe8233004479f80032b263b1c0718f8f085a0602001c0111e7e06fc0718f8f00061dec76381190a7606067cb817111e1046674680111e7e06fc001817b02ae00b401380e51f2201b40088f3f037e1dec763804511563ca40ab8109006a007c01981811f1a06cc8a88f83057a21f408c4181837e055c01683b7108e1f4a001c17b00223cfc6c68071245e3a340718f8f03023b1c022830f0a3a004479f81bf1b220c340f383cd00060d1c7cb805702e2387a0f3cf9129863e4c45c893d00ae4dc20edc2c3095645e20c0c0e31f1e0184187817b00223cfc6c6922f030200dc0b481ed289d06060308071068d05ee00080e31f1e0ca420f4169822a21da04dc2770135057e11c90290fad047e11c87d681ff0394ade809881c73a3423183df096a004479f8d8d01c603fc0af8071023d057e0088f3f004e387c033846301ca3634038815f04ee480439c87e110b212fc2dc868b15d60b940088f3f04ee48043978f8d004e36340f0890102d20adc146870482d33e3407280850002205411581b703663e647808f290952234478f415f80223cfc6c680711f1a009c70f806708c60394042800112ca1cbc39c87af0fc212fc34582f7054e0af4161881504563e0c7cd81b31f321d4c19d411f9f1a023c048809329f23ca47c1848106ba244a07fc41f01c73a34027801d003e01540298f531d8e17d472584630092038c07f8f910f6a10d41f684ff1f2d03fe399896481c7118c02480111e7e10341e38f5107d21da43d888d50f723e645de85270a3a03764988f00804f12442478f9b11aa3e62008c0010022387c0138f0102c24494763404f800240aa00cd169258a3d4c7c1804f0bea07cc00c409d88c63302013c0111c3e00040138ec702de02747cb40b7800202768ee843b1f1e445c7cc843d086a3e5455980ef0b7e03c4023d09f1d19009e0088e1f000220ba008c1d100ee05b40b98d391d8e3e5c08a80e31f320044013853b130a05644c880d723463bb47c78f930862239c7ca4027802201dc0e881731f2e038c0b68ec71a72011c01381cb01aa3e640d7811501ce02740ad8f1d29d502767c68f291566019c6c6851d0a6214f406e92df1dbd009e023807703a205cc7cb80e302da3b1c69c811502b2009c74685792649009e7948ab31f223e640d780e7007a04540ac851d010e019c00088771f1e470414087bb217e009c7c9404780ee07440b98f9701c62acc7cc81af02da3b1c69c80e703323a3478f851d1f22045401e80471f2621dc7c788f708c23b92023c0851e3e14740e2811500ce000443b8f8f23821eec85f80278e62430c4b282a7128a3e52008c07703a205cc7cb80e31f3206bc0b68ec71a72045407380670002363436386c10d8a00447468085007a02dc18b833506160c347c688771f1e03fc7c88ab3004e011c794808f038a3c7c9058427128a147408c896f1f2a09fc73a40479f3206bc0738046804f035415380272186147485f91c0808f05ec7c6803d1f32019c04e81191f060adc0234119810a09b47b082771f36025c15d90c881ff04546c6853b02b23c7c0648f2905023e4c1ea8eed12de189c7a98f6100e63e0a05bc0111d1a01dc0e881731f2e038c7cc81af02da3b1c69c811501ce131488288ab1d9a261406a851d1f222acc04ec0b71f1a00f40428067000247043dd90bf0e62430c04b82ad057609dc7c28f9b1b860bda008c07703a205cc7cb80e31f3206bc0b68ec71a72045407380670022072c0e28f29013a3b344c28ab31f2214740438f8d01aa016404680dd041600e41e28413217e430c1568f8501e70a2c13740dd9f223e0c8a89101002a4fe204ec1c500b20c34424404786ba021c0c083910ece168a008c059011a1b1436080e31a7236342628027066a0c2c18683470a3a14ec7c68199078a3e445598f29010e104c85f910121863e0c15d8f611f35000e08f853b12610006008828f1d1a03fc7ca80031f32123c00080dd018607442df81af013a3e340238f0101e23e3c07985a710121dd40ec8d3902d20b52079c0031f32149c29085431f2103c62318bdf12c902760018f99035e03fc7ca85bf03a20a3c746800101ba030c04e81d905c20ebc7c280fd1c3e34e443c811f02b23e5c29d82311f21) (q (ReplayFast.packedGroup 6 0x5a428e9408827712340138f9112523e12002c0771f1e3e5401680052b663c0409d848d09163e447c9842f0126009c627413b80223e64002803d1f2e04ec28e85231f2212b4a04413b800a05a47c8813b036205220b4c0111f32070c03b8f8f1f2a000c000842f095a387c91780eb01b60a9c4d08149832a3ca209dc03d1f2e3e54001903b01761c9409d86a51c3d04ee87a800580ee3e3c01e8f971f2a000c0008f3f01de001408cc42f105e3e447808523091a09140d582a701761db43ec93cf1a661a0c1d6868b28223e1205dc7b90e9e104c00a8148800b387c7ca8f3f00223e6404080051d190206077800317421c9c39587310ee64a9c4f9833a800b387c01e8f971f2a000c0cc8f2903523d3c3b8876f0e521d8cabb800502fd004601680811e02045403b801081033e54247803d1f2e16ec08c8e1f0176020208cc03d1f2e148409d8f950b76167c03b8f8f000610bc2a78a46810314840018080817714840dc87ff0b4d0206075848f0b761f643fb84c10c8615ca03bc0770302387a03bc03d07be01dc224407b9c3e000c0008729017500f67ca8001007a05ec001807b1f1e358439587730e4a1d8479f80ef12823a340cc8f29035207642df8f9903ba1424040407b9e7e01ec0b48f0080f710ec70f8003000201ec39580bb97423a346279371225e255a03dc1ab005a1d9c8f182c71e5100f67ca803d1f1e10ec70f8003033606547468f2917421c943b0887702d2042478081b102fd00f601e90f51c3d00f6001819b12823a32016c07b1f2e00b47ca800324c60ffc05d8119085e06dc01e8423037a17042dd8f3f28123e620dec01b14ad00f67cb80031bfa131c01e80d71f3200a42908f00836f1bfc2638aac823301ec7cb80031f220464814801b149d046628f85231f32142478040bb80f64bb4016811924c60ffc7cb8f95000602ec2239535036e518c7c9845f1d1a066c79f85c114a2294c3198a56817701ec05d9262836f28bc51a8633146104664a8807b805a3e5427e80010a2214347c785790232116c03d817ba24a387a0acc159295a297a0acc6330c6d01ee0018d8d01d6010c6b087270e5a1e543f0807b07ce0fb47c883c507923e4c0498eed040617d47cd8f53137218744b74119823214447c7802d1f2a000c0008579145a291c23184b91d1a29340cd8059015e429c510837513d504662888f8f005a3e5427e800302b23e441e3817b0302387c02181191ac10606000912482f714447c7800108c63a340cd80591e7e0664794817b2056387a0bdc1a901de147400180431ac21044392872b0ec21dcc0ec85bf1f321424780836f253d05662c385111f1e056422e94631f250566001801b146905366b0845d079204669ce8726805b0464016926280bf10cc70f402d805a14342bc814d249d00b6016946902b23e5c21e8e1f023200b4000849f04ae3d4c02f84e10bd246ca0acc7ab023311ac08c414d9da2554208cc02d000210ac7c88f93079614447cb84fd0006006c08c84e1094612947cc8f9b0a3e4a14a788570823336349c390290c521da4071c01b01a103362ba8f28805b00b4931847723ed01ce2918071a2a62e82016c45b09fa000c21e85111c3e3e3c021802d08623e4403d87b70e5a2e840cd8e8c805b3e3c21e8e1f005a3cfa01eca4b05a2293a016c0e70086000c21891231f221c9c3ca807a80334e34ac94003805a000c6274011a89e3e3a001c0031f2a36348eb80111e7e363400c807100063e540088f3f0b9e00b470f803d0eee3e5c0b88ec723163c740a685968033004479f802d1c3e00f43bb8f9702e23b1cac9918b0de204540df80191d1a037c0018f950002263c0ca8f8d1e3a3ca406688710dea3e0c8e28073254a3d4a01ec02d00063e54218843701c600f434d8c4e81830a0c0608f52807b000c7ca84d11f1e3e4400c8e8d005a387c01e80df1f3634bc3dd87310132025c230827726e23e4c2f4822528d1038e0018f95086e3e3c2188f91078e48bc0088f3f0ba20064746802d1c3e037c04280011b1a09647c2937115d601c408c833103c23e3479482b7024e06547cd8ec70f1e058c0dd8f0101c63e6208cd22f1f220064746802d1c3e037c04280031f2a004479f8d8d15d601c40f08f8d024e06cc7cd876905763cd2016c0031f2a10f4016410fa1ea3cfa016c0111e7e00b487a8ec6805b000c7ca843902523e5c0b28f011f1e006474681a311563c7c28e84f308664ca47c885910f9e3e4a00cc0031f2a006423d864e80330064016806f85fa4dc2016cc4f003300b40088f3f032e3ca4043819b1d8e04340018f950002014421c9377087a10cc7c7851b1f2e3e4427f816500da0f1c78080191e4a3e1419c84e102be12943478f9a805b004479f819b1d8e000c7ca85d11f2e05c484f8e1e800700b4001806f01924d0a071c1bf222e14dc090839a81933634382805d000244bc23e927d1c6101be84f8002805b000c84f800300223cfc016819b1d8d00b670f802d1f1e03ac0088f3f02c605c47808f970a7624c401a806f1dda221c7c98f9b08ba24ec568820280df004479f8e1f02c63c040df81711f2e14ec0ae8931000602340008423068a1f4c627402d8006004479f819b1d8e05c42a1400381c63e3c00181591c3e1ddc2168e8d00223cfc01681bd1e52070c7cc80031e02043c0e08f8d02f6) (ReplayFast.packedGroup 6 0x14ecaba8f00846308e4216823084730014431800108e64b8402e83cf0816196432742319f220174239800125c20f3c28e843b086e15e470f8f950816087400b810904623c0429b9096840f1474049800300020214216843b086e3e4470f8ab51f2a03ac5d0848d0e4a1ee42098419002a1da411884ab1e0214dc7cc822b1e7e081c8bc422b8b7e0202103c207054e08ac7c64231800644c481b857527c6089602f8f28821f0014763810d021d082e0028ec71e52387c08680031742043e39287270ec21cc40bf8001036a06cc7cc8f8d095221cc3e9810e8413118c7c780e5000a3b1c794810d008a000c00083291c3e210c89181e78e4e42648f74049809210f470f404983ce3e4407382090e4a1cac3dc8773093e000c00084371f1e082c2708d2f1f361a6c61481ed1f0a25140e380488417000c2dc85cb03b206bc7cc420981ce0014763803f0403000c89141e7887a387c00282d281830014763810d00063e5c0f391a90182387a0efc0051d8e04340d481de83db000c16182cf1f0a071c7c641e7800a248476341df8eca05fa0eec4331f21071e0769156837b0014763810d0932147c2ae41b992062fbc8d44147a45e000426086830d1a3e140a38f9a836f000c0e681c31e02267c79f41818bf6313a0b4cd61224e2d32066c01b148501660219576809f1c943d78caa8093071c7c6401191a61762002c0050b72000c0088e8d00b2066c0cc8f3f1e5206a40248f8f019a3e5407781d90ee21ca46b0804f1c3d033600284cf00223a3402c8d8d1062363414d8e4a80930044746819b1e7e066479481a9000a012406681198872387a066c5b90006039c0ec87710e5203340ef8f52819b11e46c6829a80930044746819b1e7e066479481a9010e00142dc80031f2a03bc0ec87710eea1ca43f080491f2201b424690a5019a387c0ef801909820b5c7a982fd1f0903367ca80491f2212340088e8d03363cfc00285b9000603bc000843b02d23e5a024c8f100223a340cd8f3f03323ca40d480050b72000c7ca80ef03b21dc439480011b1a077c7a9912f0e09006622d84730a8212f2008c0050b72012470f80191e7e00447ca808181be000c5d080810e563e643b984d68023033479480191e7e012470f80111f1e001408c817b886e3e5a08cc08f01be16e4001800117421c9c39587310ee6076443c81ad1f323e3425188210a6a043e7c185eb1f09033600c8095289500660248005032a3ca406680191e01033670f81b100062e84392876123c5012608780cd1f2a00140088f8f0092000421d8f970b72000c08c416981e220bc78040f18356267c29180bb0ed9033600880c188723e3a024c0e5007b10e47ca40118022037c070810f1c3d004600285b900223e5c0248f01007a10f421a8f951f221234078403d8b72000c70f89411f2a174479f803d133d01260088f97000a16e40018001022a445c7cc882f1c3e25047ca85d11e7e06bc61a403d8ee21ca45d04011800200447808049007a3ca400285b900062e84395877313e6006479f404980223c0400081951e7e01242308f93105e387c065805f8b223e62024c04900060004016803d905e387a008c559009200142dc80030022148c2908f911f3200f40ca8f3f133e1dbc398899c807b3ca400289610092000c01e80990e5e1d844f2929e807b012400184631f2a10cc2e78e1f1e7e210c1bb9106802300142ac89610092000c01e87bf0e6a00444b280991f223e542308f9300be3ca40d884f680bf16440ca8f991e7e032c02f403d800a16e400190370ee615d44cf8f29032a3cfa008c3c7009216e40018d8d11fe240c20b841311ee3e547cc86050172126c7c985cf1f363cfc4cf918d0ede09dc398807d01323e1422d827b05923e0a002cd8d000a00f41888010805b2e8406f91e08023001401e80111e7e43d424f800109c236348eb8c4e8023001401e849f000213840668e8d00223e3c00181691f220f1c0168f97087a387c5d088430e4a09dc3dc92851f361a6c0608f84805b00447c78005007a000406681691f22000c2ac8445205220bc7808523035600b42a7859109ee3ca2016c02d0c5905a60e8843108663e5c70f80cb23e23e620a4c289144d0336002803d093e052201ec0111f1e000401e882f1c3e010c7c98003019a3a345d080df08c24782066c03d019a3e5c08a911703321662066c001000a00f441780110ab2111425080cd1d1a052602c89710c9d0336000803d105e004470f8f8f1f26000c2fe4061854e036a01ecf011f2600f40308f96807b0014001843d0862387c7c8803d000a10c47c88493087a387c04580111f1e14742938f99094601dca048f3e80ef128c0218f91245e01a4001800101ce06ac883911f24261c943b48761102a37041538f8d01b60dfc0e4929f1e510186030851d0ab200b4814862c80c33c047c980111f1e0014001806108663e4447b87bb0f7e1cc481b85751e5206540cc8f3f1d1a012407093dc80c33c047c98e1f00223e3c02180030bfa3a340cd81991e7e3ca42929576802300140018437087210ac7cb8e1f1f220044780852308d63e4c01ec07111ee3a343df903703320332008c02d2b65001601680771f1e0184ad8922f1e0200f47cb80111f2a00142e085f11e7d04ee25880da80233e5403b8f8f000a00f47cb85c11e7e04ec0088f99095a))) (q (ReplayFast.packedGroup 6 0x3e642c8873b1e520a9c04381b1218502d60028ec70212042c06e40a7802e3e3c00180a70e4a35840238e1e814f147400b8f8f00161ee43a78bbd1f2214cc11c8f98808f011c007c00b001e027621e8014801f027404a80171f1e002c0018e1f01be003c2998f99047240dc0fb400f9c3e147400b8f8f0016001476380031f22003c39287b90e9e470405c8ab32a7e192a04ec00b013a005421e80930415027600b8f8f000a3b1c00180611e02042c2c88f99002a02747c88ab301010276218800a81034f8c293805f8eb21f0c8e04017802e3a3402f801480c30474498405f886e002a00bc3cf001600147638003046211cc02e805f1c3e00fc21b8f9501d6448c3939099002e102c27e8133021604347808f1f1e51005e000847325c2087400b80610952425a030c47329d1017e21d800b80be0184005800d885e3e3a005c00b1e5200347cc81b5000a3b1c0868f97000646a43a3876102fd01860068f991f2e3e4428f8ab300be0014763800b1e52043400181b91f1e10e47ca85bb0ab9017e0068f9900163ca40538e8d1f2e112c0008d8d1c3e020406680e91f2a3e1424f846f2b723e440de91d72999003600680a71d1a010623a864e801b3b847c7858d000a3b1c0058f29021a3e5c0018d8d23521d1c3b0800d1e7e134c57b817f036206cc7808f8d237a461a006c0051d8e3e5c0058f29021a000c8d4874b03bd002e02f80c11f2a029c7468f970896001476380030b76065c79f81af016a03bc0ec87710eda1dd485987e1120e3c040e2800b1f1e11cc42a809d08b1002e07785bb000606bc0ec87750fc21dc43a5876d0126112c0028ec70002259c42a800b001a02740308040819b387c07580808183029c74685911f3211bc24f8f97032e3cfc22c80b58b7a00147638003078a0f3c1ea8f8f1f2213fc28f80b4814f029c79f80e51f322e740538f3f002a077c3a580c0814f112c06680a71f32043c70f40cd9f2e00147638003002a10e47c784ff2052146c06640e58896029c7cb800301c206bc2de801503b210e43b88f8f217e240c0ee40a79c3e037c040c0811f2502763ff87b9091e16ec7c984a709563e447cd851f1e8a19942d240818102387c7cb8f95000a3b1c001803f22461c943a789071e02026c39687e10b76123c0a384468137001476381bf038a048c79f4081800a3b1c70f803f0006026c89187250f7211ac7cb80811f1d026e6c683108103240ca318f9080af005408c922f002a001476380450006000406f802d1742210c22d87250e5609dc3dc877300ae3e1404084a5024e1a6c17c92d3034e0eb40f281d71e7d02067cd846b1f26020404cc42b1f2102061e5928480af09dc03180fe802b015c627805702be09dc70f809d002a018c0028ec701320434794808f02163c04005810901023e540728045000600040168ba108be1ca47c988b90b2207fc7cc8f83091e08ac79f81db0b8e3e6c7c681bb17f9015e04e801500c60014763809902163c040868f29038a02047ca8045000240b421d8f3f1f2e170402b868d0d263e6c7c282c505863e4c04d82f680af3e5404e801500c610bc7c8843b1f2e40b41128f3e802b020404a80011ea6005413b827f050608a47c240159f2a03940028ec7008a025c39990bf013a029c02b8099021a3ca4047801500060004816843b085e3cfc7cb8f910b8246342468415035a06bc3b48f8d0d123e62053c081014e057e70f8003108502660f38099088e001476380450006081c04c8e1f0f8a00b207fc27b22263e0a053c277012a0004718822904fd026604e842f1f2a02740f38f97040e0014763804500063e4404c845b014e04cc3a687fd1dc23e6428f85bb0add029e7ca808103ce081c04e83cf0132116c07f815f0d1a029a0afcf951f22123407280051d8e011400184c10fba46d43ed40ff89fa3e5c2dc84b902bd02667ca8f91091a079c7cb820701ca001476380450006000404c80ff0e661ce485f874b0fc204cc25e839d0b76156c79f8f9908321cec349876905863e12103c1e71f2a03940028ec7008a000c7c9845f01321ccc3a58133013a000c0028ec7008a3e547cb8f9308be00b470f80e501321ce43f0848b097a156ca61844c83cf081c70f8f9501ca00147638045012a000c00781e71085081e21d809d9f2a3e3c00189411c3e00147638045013a3e5c00489650e661ed485f846304120f1c11b863107d102764b287330e96039427f91a9002a0272040cf9501ca001476380450006081c7cb80811f1e13fc4b2809d0e66005429740818d163e540028ec7008a02047c9845f091603fa040c245040e3e5c3458f95000a3b1c022800301023e642dd848f2b7e23c2040c245040e3e5c7ca826d1e7e170404088f084db0914478810f8126000c5d08591021e3ca2122c2070d163e540028ec7008a3e4424680ff08b6117c7c983cf156e3e547c8848d1f2e1a2c00180011f3216ecadf83291c3d089624680051d8e011407f845f1f26039400185c11a661f7c3b981d913e606bc1124209891a0912103c20700121a2c7ca80051d8e011424682091f1e091623180fe841310ec103c68b1f2a001476380450006387c4a08f8f174200b4392872d08be1d843f08f930126081c2168f9104123e642c88f2911c6043c79f42098006215459c8f3f1e0224c408e82088473001476380030a3a) (q (ReplayFast.packedGroup 6 0x1c9c3ca80b90912000427f83c907ce11847468921011a3ca40e481ed01b5004e0048f93001a124c7c8848b008100360098f9b001a3e340d6800b1f2e3e640048f930116001476380010032387c01f80e72aee00f4393872b055a0adc39887731f0a204402481b703923a342e08f2905163e5429c83d31f1d00660098f9b001a3e340058f971f3200247c980051d8e000402b802d00320ab415b8f8510220bbc0e48f531e52043402c84391f1e17d41e489671e661edc3a64059800a3b1c7cc80131f3600040068f8d00ae00b400c82b710220724794810d039a3c040d6800b1f2e000c7ca85c1108a03c42268f8e805b002c7cb80091f260014763806d1f2201647ca842f1f1e13fc22e802c80b301b40ee40579b1a03bc07080ed1f2a3a346118f848033004c7cd800d1f1a002c7cb81ad00123e4c045873d0e6220543b680491d1a430c3da8003038e3d3c7c28f95087200647c74049835a00147638003002a253c0e381d704ee3e141d6807c807b019c01e4013801a3e3415d81ad00163e5c0048f930116001476380131c3e019c01f80e7007b424cabb401380263e3c0068f8d0576002c7cb842f1f2201b401e81ad00123e4c045800301de17048524013801a3e3415d81ad00163e5c0048f930116001476384ff001e387c009806d1f2200b422e804188663e52016c0091f260f240028ec7009a1f22009c0091f26022c0058f97001a3e340d682bb001e387c00980ef01c203b47ca8e8d1f0a00643d887b91a5e077200cc0091f260f240028ec709fe013479983e70bea116c17e8f52802700247c9808b035a0aec0078e1f0792001476384ff009a000c861873d24461d2c3da90cd0eda0f9c22d84611d1a01449bb8277038e46a47c28013258a09847c1400f80ce039c8498058801b002c7cb8f9900123e4c0028ec70002073c00684a310ce3e0c0078f8f009a13fc1e480191c3e016439287270f5e1e541f384611d1a023434488531f3500660028ec700163e5c0078f8f09fe3e640048f930006000400c8f9b13121a24746808f08c23d5c013c10d1e510066002800f1f32073c000800d0946219c0e880190a6a023c046819c80333e147c182b500123e4c3238f8f0d1e077469786091db9003e006811901ce0014763803f1f32073c000800d0946219c0058f972aee1c9c398800f1d1a025c02b827e801f1c9c84c87250f020014763803f039e000425188671f0600247c98003011a0f4c3448c0104ee3e6c45182a704c2098c00990d6801b002c7cb8f9900123e4c0028ec7000600047ca801501de1704746808d0d123e6c0068e1f007e05a4abb95bf1f1e1c94396869100ba1e043f08f85003202bc96282fd04ee3e0c7a981f304c100360058f971f2a00047cc80151d1a02343448f9b01de00347c880091f260f2c3469285217e1f74699400d800202343448f9b039e00247c984ad01b6219c1608f831f0a1a442b5800c80173e640058f9100123e4c0028ec7005a003c28e853711ee009c780402d80123e4c0058f910796124c03680051d8e000c000843708763e5470f80ef007e448c917807b0e4a1d943dc84150ed21a247c681ad22023e0c40881c9039a3ca4780919706de441a007c0091f26002c7c8849300da022c00180011f1e003c251843d1c3e039c909911f245e1da43928c29102a0a9c06d81cd00ee3c02007c00b1f1e00247c98f9508ba03bc7c8800f1e52072400b8b6719b5005e91780010d261a347c28dc91f35003e91780091f263e5422e80ef000a3b1c02683cb092601b404580030002043400a8e8d002e39ec101800f1f0a3e6c7a982c30d12245c7c687b122a21c447c181f101e5005e0d4810d009a1f743ef874b0ee604c41ba9094801f00247c9845d0002336c73d82030d163e147cd82c3052a0bda005c0091f26000c2168f8f079210c47ca80ef08ba10d470f8d6121ce1cb43f0863f1ae1002600580091d1a005421880091d1a003c79f80051d8e005400b8f8f009a002c001804908b610f40168e1e801301040044027a0725642004c009001e00142c8819e8013003c79f80271f2a03bc0018f99035e16fc0ec80171f1e002c00187710e52358470f80090eda000c00b8f8f0ee21ca46b08e1f1f32003c79f800b1672017e05b8f00808f4f449bb4027801e3cfc00584310091003e00b8f8f0016000c0008d8d001e3a34013849f08de174421884e11f2210f40368e1f008e0a9c9c38f9b23fa1da4697849b0106484c0588e1f217e430c074806f1f09011e0058027093e10c47c880171f1e024c0028ec70006000439d88f322f23e645598f291e02149c086805f27c5009e00b8f8f0126000c0008f95014e011c70f806701d635843928761016a03047c884a71dda0334780802701b61cec4d581a703823e6479492e71f1a123c73983870305009e000800301263e54053804701823e442538eed019a3c0400b8f8f1c3e358439480eb00ce313c06a8001004e0b044388f8d0ff63e0a066c1bf02ba06048bc40c18006005c7c780471c3e358439687e10e4a1ee439480eb00ce029c0078e8d001608dc0608f01126201840df801f1e52021c06681b51f3212a44a940cd891a024c00090c3054e036c2558f9b17fa199c1578f8319b63e1422d92c48183123405380b50006005c7c780471c3e3584392874f0e5203ac033800127c6) (ReplayFast.packedGroup 6 0xf8c36e88a520ba1f8c3f2840d20222c2431495a321c21954a91409d8c7e27ba04dd19513e1026633181fa812f28f475783c0811f092c6e3408d93be0de44fb4083aab63dca040c397078101fe13594b480fb2c0457f8215172d01ee3de8d78804f2a8c01340778e0a1aec1b3407381a60db2038c6dd09ca208a037c5b32561004e15081a104d2004a030c5630b4249aa02fc7230f15016e133839506d501669dc812480af08d4000404fa32a1b9c44f906713d241844f689eb07c6156433b404993960dcc020c0a513c500fe92d91690ca24e24a5983d9073d00f62c28a80805b00f46538abd15ae00b432c863f194500b68d6802c807b00b455e959f15ad00b600d8ca8804f276410a89ee8033250ca90401796d2431c03f89aa802b3bd470781671e6d003e007825904aa3862007ce3904ae3d9a006d37716d1002e1e1877f077d00261a780d1176e3f3a002c00d0c161bb2001c0c5058655c2000c00b1e7e003c22d80151f1e00042158f9500123e4c22f8e8d079a0174001800d1c3e0014763803f01d6448c3939099032e3ca4086813309fa137c205400f8006003470f80051d8e00fc00080151f1e10ac7ca80eb22461cb43f080091f26122c0078f9700163cfc25e84bf0b763e640e18016802b003c7cb80051d8e003470f803f00123e4c0018d8d09fe05347ca82571ea600543938ba11d1a313c8c482fc802b0014763800f1f2e13fc001800d1c3e00247c983c9007e002c79f879521320f9c2308e8d032e009c8d4400f801a387c00080091f26000c218842d1f2a3e3c6b087250f5e24ea006c001085e00347cb800f1f2a00247c980051d8e3e3c02684ff21f5003e219800180163cfc0048f93000a3b1c0018f91092600040078015003210e47c7843d1f2e146c27f91c114721eec9769099148646a40158d6e8033387c0028ec7007e005400780091f263e441e5806d00163cfc04580031b1a01c447b884b1d1a1f0c84c81970e5a3ca4a6d810d01d21c4c0988f8504261c147a9805b115100560058f3f002a3a347ca8001005a03ac00c402d80123e4c0078f9111ee1f0c396800b1e7e00547468001000a3b1c00194db0033422c70f400f8a3a002c79f8001037e00147638003001e387c01f8019126202d403081211e5220042e685d11f323e540da80eb124500667c88f970a3e3e64007851d00163cfc00081bf1b1a00640ae8f1f153a200200cc00b12ee3cfa007c51d00163cfc40280019f223c0400780010a463e5c006d09f013a3a32000c00d1e0200247c98f91000223da009c3632a4d00060028ec7021600247c983cb0926000c00087bb0f7e1f1c81b844f02964f8c2ba8d6b062e3e647948f8d011e1a2491288a2801f3c047c880091f26001476380031c3e00fc007801911ed003e70f800d1e023e4428e85270a463e647cb80051d8e00fc0048f931f22000c0078f9501d6013c891400f80163cfc2e681c32aa100360028ec71e02042c0048f931f22124c0058f3f000600347ca800f1f1e118474680131c3e02047cc81c30b9e00b428e9550805b01348e080198f7e1f0c81b872d0aee54fa009c0051d8e042c0048f930926002c79f8003032e10f47948f970362148c8d480bb0e8d003e780800d1f2a3e440078e8d023200247c98003086e01cc7cb400f9e0200347ca80091f263e44249800b1e7e001476380031b1a065c79481b1001e3e1421c8e1f007e03a40bd8523224602ec392400f80ba20c2006c0091f26002c79f845f08ba3a347c781971e5206c40028ec7021646940d880051d8e3e44001953f0a463e5c21d80c88017002c0078f950b7e03bc0048f93092a0014763800300263e440068f8f009a0f2422e8169097a387c3ee84350f6a1bf47cb400d80263e44007800b1f2a16fc0d780051d8e10b42178f97001a387a009c00f00163e540d780091f26000c1e580191f1e004c7cb851f120a1efc3b98f4e803300247c983cb0016003c7ca85bf01de1254001845d02d212f470f87dd008242fc4824013801e002c7ca85bf01de06bc001843b00f61dc40ec400f801606bc0048f93000a3b1c00180131f1e013400c800f087a10c470f8f9101ce448c3948b8e801f3e5c0048f930116004c7c7800b092a06bc00c800f1c3e001476384ff0792000c219884d1f210066005803d003200b470f40418016147c293805f1f2d00b6219843d1f22147c7cb401981660a9c0028ec700263e3c02680091f26002c24a80030032448c39280411f22484c59c8f01005a026c7c2922f024e1da2020c0051d8e000421884a11f2e241c9178f010136036a01ec0b3007a387c0028ec700263e3c02680091f26002c24a800322461c9439587b90f6647047c884311f2e16f494a403d80123e4c0098f8f0792002c0028ec7000610cc21e8f910f4e3e5a016c001055a0aa41578f8d1f063e6c0489190803340dc39580b3000a3b1c0098f8f009a0802009c0131e52023c00c81c5023200247c9800b092a001476380030002019c01f80e722461c943dc87af02820a9c06d84a509423e6c7c883cb21ee19bc22840198016001476380031e0210e470f803f01ce448c3928b390131004e0028ec712420462006c03f01e9002e0048f93001a124c2458f911f2a002c2158f8e80173e6400580091f26003424b8f9b1f2e001476380131c3e00fcabb872b0ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x60e0d99193001a419c5bc87c1030504ce0998756836f167404041b3a91206ca0dac37913b506ce00681b323262de20d9c1b3001a41843738ccf277218fc66241b3801a4184373818386f22b920acc323114d00360ac800d0306419c1bc863915d106c64928e08835f50f446591588353088c7e4853f254906761da81a48307003483391ad0cb218e431a8cc8830325d44d4915881e7427c8cd82a4801f031406384dd05e23e2a006d06129921afc833860520ee5364301924d2b3e088c0bf80f302f6263434e84d90d2e132c006940903021114704800f25c240240c18e8f04f218d4524418395da19b45734181a056008c7038594801b41dc1e083231c1210e400691250a2d05fe052852d19cd05ee83094d92b3e088c92686bf20ce41dc079817b006e008c20e8241205637f434e8e0882f73bb48f6859482d30dc40864159a91205620afcfab1f96091c1268f8122da39520acc63916fa18d4a6c8b76829b50a4952414ba13e015447641478ac616aa0a0c15914ca296c31e80d08267050458a813302ca24ba0a2cf0f02c638d20a0c6ab0f32094c1268eb882672c549d141319dd2380c0b18eb28247527437c41218ac64be2039c18d00e50476a248b9482330cac1aa822e82274244815410d813604340898ac31425044e04d810d232a18d450a410d8082044c0868a128227044c31f8a188227026c506863520ce28545078a1d0136227c06481132326156450b85e10dba046425a811d0cbe19dc99883df07c6112c505865308fd047634f865500c904662e18a01101a197c3f29239114a282a089c5a11439043e2ad86768137286c04d86431431026e50d802b01360d4c19c8d308137026c4e6410d86f24ee44e6410ba772277207fc01b174d03d6617885681e702fc1d540f18e3a1ac456940e582f24ac42d9818d00b6217a01fc0dd007e03945c480cf0c0203c4067c0dd007e03945c482ed0caa4ef44a59067163e01044458b5916ea1df40a184dd01e62e148c99195176607ec2ac802d1706033c23440f3963e037401f80e517120bb432a8605046a3adc77f863504aa09645c18eef1bd6087c81540f180562e2a072c63f17064ee406e403f807e2e0c072863f171100fe078803f170a037446e85e713a903c60728b89007e2e1431f94331705039606e8655235a006c5c5403f81ba2374072802b171618e431a8b89170625ac2699067007e2212072c0e50b3e514431d8b8b01ba237431a8b8312d649bc35f946a81cb18ec5c58b47163e2e341c286e3116a216c42e87e50f4a207c31c8635046a410c5c48b8306361abc8338ac324de2dd401686bd27120f7c82081fb0a4619b430a40dd814a0cf2069c4eb1521033617383188193033460c80c90c7e307a066c0f116650326064801b1841032606e80c91666419c06691951826307460c8a11005a034c10c812d09ca2a6c60540dd9836039483380c91666039431a8c1901ba2842064c02b18422ccc9de80c881e30de49dc8aaa81cb18ec61040dd975e08d437193191826050c19087a31d5a2b0c01640d3966603244a582ed21b103368c98651174a52da01fc3fb2866134401f40c986ea2fea060c235000202eea15891e816f417c38288a921c502d63318a008167006c2c380410166160c53385590b06161c00d8a6f016a02dc51a857914ae293c536892d101640441fe8a72816f006c2c38041016e297c9dc80b8816f161c2bc858307f202d400d80b7149d02e61bc89de816f295c53685e114de29cc42786dd07fa4cc442d844b104a4bf44cd8b710ff102d600d85870b3e010446b80b386e2286a058c65f1401029e1bc89d0813b0dec9aa409b86f20102032c04106f202944e6404f86ea0102026c371008101265288a49145e29744ad8a60808302c40208049158627ba024c04913ea013431889f0809b4654020c0b1009227d44fc90670c7202cc0204049809227e405880b9008202dc2c4827c809327e402480b10172279c5618587232a27bc02684d92b52220c87a925c809b02e404e804e809323ac058404193d227b44f58f9d17fe1394024804d13de019428087e51612195402082f280cb1a2c27286dd10de21ac1f083e507c6279c32992391612197c3f28dbb14022c4c930885d10c2044c3f88813132a171424680ef097e1f748598715107a178c032404d93d6194458487e520820f7c996952b13e200fc0fd84b50cda2802024c9f5009227a44f58bff1f3a27b431f845b09ca1b74437886b13de50cc32b89f10bba199457a81fb0cee103c589885b295e05143f2883f07924984183804d2a6501264f489eb17fe27b44f384b901322802020c01b13ee010425a877d009101069de89e113d227ac5ff86dd1f3a27b4500937b0cbe0e244c58040809f27ac4f6845b0be6438442d87e5114a27a404d89f5009e029a04ec0b513ee418437589e10be60e2404e89e2813702d404d89f6809f02d44fb86e7009e1be44f4404f816a27dc37389e728ee27bc4f683e3016a27dc8c9855920ce013c4f58f9d0cbe1b74a32905d0fca10344068b0927ae18a42e286550bde074417993bd0eb902e605a906713ed02dea3b8ba30e01026e318809a816b1bcc05840b3913e27c2058c01b13ed02764f7809d014f18d44f8409d93de02744fa864113ee1b9c8c986f9113e419c027855913d227b44f58f9d0cbe) (ReplayFast.packedGroup 6 0x5fc1da83b904e6201c747818315b62a64578950d160d023e00e805d213e00ec5bd817f0aa9017600e86512482003c8cd403b8296088a01ac01d213e010401a800f233600ec5bd861b008b18d40da4035803a02fc03c8007001a147483b803513fe28dc018803b018a119412180450b4201745328a41046a49c202ec6390cf500ee19481da806b02fc0209077001a01e401a8a53147e2994534855b016a298a01ac63914aa280c5208a7109ca156c2d08a010b86181c40986b2806300c431a863914b900c652d863f14c9007600e80bf00f2001c006851d205241dc83086bf006200d40c08e0900763cac969849f0b2900ee83b9029001a14740038079017e007401880350302382401d83b9088e131c22483cd0f0a089c09980448063007403c8007001a14748149077006200d60a282430812111a018c00d0a3a001c03c801d111a00d40679061017e41dc70480310352423497d8fc9008238348ac815b10f607c40ff81130856102479593351bea2e44907805d012e372c0479469025e04ac7d08e81251a2e82089c51d1c1242348ac84471bfa3bb4443805d018e156c9708a5909de3e8485d8dca806b53bc01a40cf911a01e40678371020b029406440978ab628fc52285a11f59023e5888df680bb290431c8a3e808b295431c8a528077007403c8007001a147483b815d012e035c01ad2d31bf900c605f800d0a3a41dca128fc902b64a940d9401da9b202fc003800d0a3a40a483b83ad006a231c0ad944f0302007401b8031079a09042238e0903660ee417482ed004e55241e981051d7e023c0228112803b40a400380bf006a003428e818120c21b04463944f20ee056c03c83ad0816008400e803b00ba09045bd8e0903660ee417480272a920414089842b23da057c477833c8227111c3c881a708222cda01ad0772052003428e8007006a02fc83086c1030245642228037287a051470481b307660bb495b804106ce05a2082ce1504a23d6201ac15b006a456205fc8fb027a41dc830850b0d821af4373851515aa041484f8329191643d41f880bf29be06840ac889702260d8c1074105a0ee003428e8079027a4184373850b0a2a04d456a83f102f604140d8819503c22002082c50b15aa418492686bd0d8204f403c8007205241dc36583b9035e04148eb930109c253bc44b828d041d05ee830924d0dce1af4360813d00f2003428e902920ee37f422380d9018e40d40a2820f1c120a3417b8a6702f504f609e88db0a2617e48d6413d91f625d400391930446003428e80790a1614543e0813d037a3cac26341bda49e376c312413d92ea001c285800d0a3a01e48cd80c708ca04f20d9d029158a0ee43a441afa32650aa0a2c6cb232605120afc5bd0ac102de44d836880f31b2c0f581af00f2258c0f585db035e01e411191ad052e227c83b94250d96001c14d81dd0e42498a03cc1dd035e06cc0af81eb001a147483b9029037a227c365915903be10040ac88b300f20ecc05b4079aa9201e4047c08f1b8a0944741408f84ae023a0efc0070816089c02e956e83bb427c202956e835f07ac2ed84db035e230c0edd19b15c106be00381eb0bb6136c006851d277206cc44f915925c22b0c0d7956e8367057c0f585db09b6008c81581b307e611120d9c1eb0bb6136c011902b20ee227c01b824102be003428e81bd0d9625d44598705115206cc1f8943d2add06ce01181eb0bb6136c815844502bf07ac2ed800d0a3a41dc814889f0d96057c0a28433085600d401183d726a206cc4ba8e090e0a22a4ab741b383d6176c215815f27724234570415f913e003428e80eb085213242e94145848603644884007905200340038041007e158c28e90770d96180c0af8275209a53240fd814503f2001c020800d20ee06cc53b8a7511d22a320d9c1f90446003400380410ac641dc0d986111f8601f410b81d982862b7c59a41b3a052001c02090770772066c3ab8f4d0c89051681481f90446001c020800d20ee2b140d98133076a0ee40a28f4d15f22c340c1825d05ba2cea0afd029213e00340038041007e158c0fc90770d9609d482694c903f607641119193034a0ee4816867f004209cc1208e8f215e057a0ecc95100d1001e4148006837b28f482c85d48087157c2b1802c800f07e4365827502d240a40ec904d20ee003400386cb04ea1474301804303b6088c096802d0ac63bf40de94c902860ee454a88c9179d076e10a82191932009a021c2230a3a010c7608ebf1d3e148476184ad01d60f5c1ea8ed481d712b442040078d9607e40068275000e0cf42b18168800f0764034904d0d9609d400381f9008501a684f90f516d1001e365902903b6003428e90771d9a3bf403491ad03f2532470a8007289e197423e84710066042408b8f7d1ef609cc79381a101d6122c7af83b522a23dda0edd2a520363f220ecc8db210d010e10c8554800f3de4814800d0a3a41dc7668efd075a385402191071e720ed41dc819b032a3ddc3ab8f651d123c9c7a680071ebd007e0ad888b003d075e89281a4838f0a5c8d6401f803e17fa0dec1291ac654e20d9c2231d563b040a18fc281cb039495885b3178104ce56283b90265060e53a8a7707122a32006c1b3299206cc8c9800d20ce2de483b8bd30602292c63f8183193a04b40dc94dd198906e610c83e3062a1e6c3ce88190d59)) (q (ReplayFast.packedGroup 6 0x4ce623812f1886198c620412b825604cc61f889f026a04cc8c98c3e826b311c5dc8b43060200b42c08a1f187623a438e8bf706f606349bf813f06d61b1c1898de11e625264232873a826730f40978631188504be095959f2a3d04ae00d8c44823f246c5964013802634aa08dc0130e85045e00990328227004c3a240bd802602f2083c013102903ae00990c281a7034c6da40e587c608640dc86af0d6217dca1c850681c3177c45240d392ba351a067c3c1233902fe0df890e817309646d3409787aa0f7431740838282047c083809701e900c684f83c305d6075a002c3390df64c7c00393bd0d7a00141e1942b05d600040418ad922d240ac9cc8053049600c479b8ef502c23af2041c01306724c7c9de86fb0dd200141e182eb0706020ca158001000e4dc41288331052a38046e68def0cfe0ac40d580e11c8e02e43468e41086210dc71f878f1c7902e66678be702862992041d42b0002182c128867f1c8d00169de931f000a02ec6278005038e4c7c9de80bb26e1001605c86fb0d821ba49de8007263e1b2c19c827701f610ec1c180bb22da10f43808435019e0b941db901b0e0a0a3433f8367000a020c39d89c5146230345e38c9318fe23a464240838cfe000405f824b140e020c5f540cf81f640ac8b683bd053a489486340cd819a3f043498fec819b1a343478fbc817f1c347ef8e9b1fda39d47f240b98df6022435f86e903c2065c40040b38946242204dc0d5072e0614040819f034237e4963836a812b07acac58bdd03d6063484b9498811b12e405a404d8082013404684ed06e2026c46b8b270166242a038c04d00e201041b88a670135023602694bd019e02e452f404d811a4ee40268095089601040b480ad090a25ec08d8b26809b01c405f804f145202542258ab1009a026c593818d032221a4279805b2aa628242c5862d0f2d02fe52f80bf10361fac0278a29012a112c521807114ae010444c80cd146a229452780e502d103361768655015a1dac242808f269d02fe0278a2905da02542258a4314da11a451a80ad0ed6106c2424095817e29bc04a825b011a290c536804101a6297c9148219104e205c06692ae81a7013c51482ed0caa22644af896b00661df435084cb031e3d8205fc08d0c7e4ee452f4095811a4ee40468a5f009e28a40208371013649ec1a98095017318fc53740958caa2e6417690a70a320a840cb903e80e3033c0208071031a05a2038c07109da02e434c931080e3013c51481eb017e02540d08a5f017228d452183e301a650f40948a6d0bc201040c68a73021a0c0c0388a4f0b5a480ca3488e0817f034c05c943d044e297c51a8a4307c602fc02084d3264a086474340d3809e28a40f5804106e24dd404d40b98082013c514820d017102fe0208169017e04a40278af3145102fe0698211009e28a4020804d013602fc075881d0f3e07acac09445140902fe0278a2901a607ac05f40eb819e297c5368211255e0f7c51a9417148602cc93140d38446033e9dc808c819b0f7c1f192d5146902fe70980ad2ac9022e23e81a1034a045c43b40138036004a043d3b90149004e04388f50026021c1ba8946810b073c48e4013810a004c044c589000d004e4dd88f501a602fc1bd808503d6022c0448371124e0e5c1c98395138e243436f864d13864f4432a82ed0d76004c44980a30bae2fe435140bf91ea02140f580cf248a4ee44e1863f1345021604280878d960a1c382408591ea02fc4dd8997138e021c04580a5031a535402d8fb7121a1b7c04289c327a20fd435d8d5d1d2212a448e4085831a271c043808b010a02243458663019a19344aa837b015a04fc1b58b871cfd034e47a80cf86f222ea066c08b010a02242c99232817f0dc4493407f86ea2daa017c39916bd0046017825f002201fc017860100fe20b41ff8ce8811f44541524011811e4c3c4168579238a13ac90185ad08d6518c008408f905a0ffc04793130caa01fc017840107e215e4275801b0a2a034c09a8b51110209a401c885103320332047c07f105a0ffc04783750079025e31880d0811f01fc41683ff012e2d44193808f0c662d2a04bc02f105a53dc2008192811f2d441938633080501fe2bc802f017e538201cc03911024eda017c02f0d9e569c41686f109d626ba017d5a7011e1bc427586cf115e01fc01786c880ff20b41f884eb1bbe119c09a86f10d9e00e484284eb105a033c2bc809700fe4ca4217835726e101fe0678097011e1bc45b091c5105a13ac6ef83f108ce04d401c80cf2b4e025c04786f10d9e05542a392df0de20d5c99580eb06da01fc0cc82a3053a1954a0884f1261503aea6790fd065238c2067c467115e569c047897d005e15e48e286f109d61b3c06992df02f22bdc74e81990b661c6a04bc57b0de24182047c30d260a034a03cc919014901760f083c0807744241e140359a8e1c1200ec1c30275003e1a98007a326001a006c1fd1d4d001e814801d213e001c1dc8c8b0349001e006800700f2003c00e80352056147401d8f2b004603aca2f403b801a147402e8eed0076418202ec00700f200740078035065240aca2f843320c210fc01dc6bf0b2900d6814800d00f2007405f909f0a3a119401a819d29bd00d684b8f08801f0174814801d213e00ec5bd800d00f202fc01a804320ee003c892902b065200840478635034a) (q (ReplayFast.packedGroup 6 0x344267860b1912352c1b883e3017e0d9c61340d980560fdc212815c81871b2c03dc01b009901de00186cd0e0607f41968f4d00e31464111406b8d6e1ad4a4a8e5d0c55012e36686cf029900d603180030d9a1b3c381822312ea48542058479011d00ce6898031800609646ce40039142000a014c22110c9009e36686cb0d9e05246df82190442332a001c01b0005002636581588007000c0a981e100061b2c02686cd0d9e009c025822300f61ef400480351a1900266af86cb06a61b3c004806a804f000c0a986cb009a009c084802900620efc0e5803280531b3436586cf009a49d467481530d760d4c1d98029280601c4034807701360dc40a040718d9a1b2c3678895009a49d40968d3f1a7a227401ad16716d100a635c81c5039a165a004c1c502a25262001c6cb004e1b3401487bd0096000c06d82fb006a33a401380090d961b3c2119495094a2bf445e403580961b2c02680090d9a1adc35a86bb0d9e1c0c1dc83b719d249d444a8423025a18ac01a819b2b260d0c19740298d96013401386cd0d9e1c0c014804b00060bec03883b91af249d444a9429028901c601380290006036c365804d00121b3c06185590e7e19e2001c04b0d6e1ad436580d9057e0b94001835700e1030e014804b004e1b3c38180db0186255cab240c380121b3436586cf1b0a33a42c5842315fa5252014c0270d96002436686cf0446042403d878305d21e441dc84e701423ea457e858b1b09009e36580090d9a030c06380fd0202055c1758027003601343de8d5f1a1a01ac0b680291a810566015835282af040407e80c30d9600243668157009a190420341578d960d5c6b395bb02da00cc01495c482ab18ac67441418d9a1b2c61382191679042636686b70d6a1b2c2ce94ef05ee000c67440d78d9a1b2c64a407d8d761b2c6d58db71d223092013c6cd25e624041114009804e055400440778d9a01dc6848d0b1a1a1fcc44e40778d9a01ac6a68d5f02c61fcc69f406b8d9a1b3c0b681671a7a05346a740338066354a013c02700d60cb403b83b90d9a1b2c015804d00fa012c11187bd1abe353c0b381611a1a322c6a0407d8d9601dc013806b00560cb41dc80090a3a1b3435b84252a5e4fc4258807d044622fc2ab87bd1abe34346a78d830a1e35fa03ec6cb004e1b340159275245e01dc35d89011d220dc4447406b8012009c03b86cd0d6e1b2c3678703245e00ac03d804b05d649d444a84252a5e01340968035287a01ac3aa812704ca01a453d407b8d9a1b2c111807a804f1b3406b822300fa53bc2ce86cb06a635e401381090282344c15f889102be04046b3410980121adc45f952881af002435b80d7130654a206bc1590912035c0048425003601dc302851d0d6e1ad4365870306a601346d78d1308321eec3b1815f1ace0edc6d581091aa64fc40b18741006a066c19741099156055c3bd8d590212068c8e8828b1b35057e381816d02ce00d43bd8d5282b3006c03b82eb05ca2284365890106a6013468981e1077e359c8f481671aa5055635b9528828b4a94096803480fb1b3402582230d9601f40a58d7880fb1b2c1a9407780ee051403e804b0e06002435b82c1136a0cbca944077828a01f40258b0300121b2c1a78dab0d6e1c0c00d8bb700ee3d348df93f680fb054c365834f0d9a088c6bc86171f864bc403e83851b5505160a281539d4a2c3a0a2c6b50d761b2c0a282c1057e4caa0a2c1530096551455c90632a9a446c36682230d960d5cadd87831ace185c0a2802682a72b2400486cd0d9600649ef89b5282209dc302851d0d961b3c21283572b7634a46b38db31b5e123473a850f083236b46a987bb02a61cc4a27894f2b8901c635a86bb0d960b0415e82c306820d9c5db86611b71002600480178d9a005a019cd1302ce359a00bc6cb19d10026917807101fa00cc35a86bb0d961c0c00b815502b2446c2738871058244341a48077003610cc004415981b208cc0ac93f082ab01c407e882f002e1c0c0aa843d221a3ea488d84ab2419055600b807101fa00cc28e86b50d761b2c35c94a308661534119853509ce4cac1a780d281ab1ef46a0401781ae035403886cf191e427c00b407180e205520acc83b095e3ea20aac6cb00961b3411187830297006c3de414582ce05cc0ea8d531b6a2bbc29b85d680e31b2c366804b04460ba401986b50d7605040a280d100e21ef46868d731af24b441d98d5f069205cc6c2853b0c1a35fa0a2c04b006600ac0a0c6cb0d9a088c1a98d131af2092400040338096050497182bf0d9a1b3c121823f004200cc09c81451a1a344c013832d25a2342444e8d0a828b00ac02586cd0d961ef403887831af235040b6816307720cb46a64141a2be4ffa08fc11f06ea1b4a09ec4d5090504ee1b88379154904d60038454826704cc625837516f104ce09a8133198904d60718007026a161c64e4135826a2de4525812d0c7e03946678c7f24320a4209ac08901c504ce5bc837927722b92097c375025704ac097802b188904be0998c3f025e310c09a94330c7e30f209acc39025e310c0998c3f113e00b425c919320ce156461d8c47016a3102099c12f0c72310a095c01b188a04bc621812b113e04d2095c133003631140958c47025e419c61d8c43005a16846dd8861102604ec2ac892d209a30e209dc12f1886464c09ac639187d) (ReplayFast.packedGroup 6 0xbc1a9407d85d60b940f5803105320684984818708a611042c788e080ef04746618077280e02840488cd880ef028466c8029172a013403e84ed01ea0dc403b407d809a2e5403e9405031a3cc4593805b1f6e1cec324407d8142336400887c11996158c03e807780ee309a050c1eb280e00c404d802919e233bc67a8663075a028430c8be3172a0c041bd83331382269448083b3052e2bf41258f748143317ca6a940680fb0dc45ca407799e2323425c8cf5031a33bc26986d5016a332c27992b12306167c55b89b7006e008c068807d00ed02462dc8034811f16040034085815a196c04782a5015650a430f4047808e00a43404047808e312431f8c4c808f1a040238933074e134c36a85c8808f2d141bc80091575000e00180468107000c4b1407d80061d4203bc00307dd01c60018afa80db000c1ed406b80061b62034c00303c5019e001908480c7000c3c3405d8006475a025c0030d9100f63728d3a806b000c13a4033843222b2018c0030e0900ae1bc8a928053000c9e84027871e074c3d4811a803b43843f388a48033156c2d5401783c250ea006c00323a5002680d8003802e156400480030d9a1b2c38186b9004e0074351800d22e233a2006c703001a1b3c00e800900061a8c00b86cd0d96028431680fb01e607ac00c401d8012003400186cd0d961c0c21986a10039009e00480030e061a8436686cb19d200343678069213e002435b952f1e3e068a00bc00900061c0c35080170d961b3467480090006369c00686b70d6a189c72782551b09005e0138009292a000c38186a1002d009e21a800c803b52546744009801a1b34381800900aa088c90a81ff11890026004800d00061b343658703003a10f421d86a7213e0a9424387bd1a4e035a00ec0270052257428e8129003a1b2c367862d001a1b2c84f956f06ad00a6004800d00061b3436587031b0a1ef484f82a4804f003436780690e06000c01382a500121b3436580d48013002400e4027a13e003200ec00d00060074013843d086a23f40018d9d001a1b3435b86b50d9633a4014862a804f36d400680030d9a1ad436586cf0d7218b428e80d31e1204542a99171086623f4041401d800636740158db3004e003436686cb0d26007421d8dad049e00047278d790bea006c678401d80063674015922f001a176c2e980fb003a0b3412780008057009c00686cd0d6e1ad4365843302aa00340018d9d0053393c12a8d78804f1364038400d80521adc35a800d0c561b2c013804b1a31009e01486b70d6a003431580030d9609646d18d8b0c1a038a006c02b001a01dc26c84dd004e128c2cf80030e061a841668031123a070c1e080cf00f900ae00680030e061a84006807709b2137401384a30d760b34018802b012201aa015c02700ee128c00684d909ba00c416680030d9a1aec365870300660d9c14f922f00561aa405987bd0076357c6aa8d771aea35ec1d78c04805300d40148062806b003400187030d42096412b82511aee555c6c54031859e0212014c00d00061c0c89086a0804f00c40368077001a000c01380df00061c0c35084370862137436586cf12da14749f880cb04b236846d18d9f078e12640dd84130f7642fc3b1802901ce01746b280bf0336065c6cc8d451aae0d740be40298376019c0019101018636641968f4c804f003403b86b90d6a00a42a6803d09b201b42228003006a009c12c8d76807b01b400180b88053000c03b842b00da0364006807700da00f407486b50d72154426884d900061b3436586cf01d635446d38521005204f41f1801b194103ae12c806c81d3000c06f403d800601b401e80df84b236a2065c32b25de464201ec07700da032c036800d00061c0c03b86a109ba48bc12c8d652a8600f2065c42b0006032c06cc2591b41032e00180cb017100c6018806d80ee003435a86b900da037c68e855101b1037e03b800d0d961b3c4b6806d00ee10c49f8406d9a3e000c6888077001a1b2c367870301be34744b6851d0a763464036849909ba132c21b86a11a2e48bc8e091910f86345415681bb022603b468595c7037e23e415982cd0097006c0258d0e81bf000c688800d0d961b3c38180d90a3a25746838115264a4a9468282a51a1a0a0c26c89d281b31b2c36784d90c59030e00181bb022e03ac1568d8a80ef0034038c00311f90036006800300e200f601e8d8a80e309640068063807a343a019c0030d9a1c0c0fe8070801b00cc00186cd0e0603646d280c303fa018c00682231b42121c69680770a31030e00180d901863442031c0631b0d036612c80331a36000c366870304aa34340fe8d87001a088c03184871a0a146468b80779e9a118c01580d6806701dc019800304b2030e12b8d7680ef000c688803304aa3432035c20501663b7a02ec00301d2037c6964033806a00ca01ec00304a2093c6884033806600f491780030d9a1adc35a86cb19d25254315806b094a42b411d835729be017406d404b8c1a034201ec03d000610c405c8d1c807b00cc36686bb0d961b3c2ac8445018600f468b804b1a0e13fc4ae816502de14749fd85651a12342c78f822f099e07ac6588d1506d230444df403d8d9a1b3c0a680c302e605c40b586cb0d9e1ae46a48d3d1a7e01dc08181191a8600f43168f1f0b9e165a01ec1bf01b21b3435d86cb0d9e1094041803d16fe)))) (q (q (ReplayFast.packedGroup 6 0x1564039808d00eb4ee45cb4073803a4ee45c9401d801607ec0358041011200fc03480070ab200745b9808d16de00e49de8b1b014a23a45974039801601ac044803f000e15643be898b096a02c200ec00b03f617840358041011200fc003855909ca0f8ca3287e30fde007401c86e5209e4c5c2cf82ff060a2cfc005808900d2425c052818d000a348ca4c403980164ef4594401d801601ac003855928ca1f9440687e30fde022401f93bd07c6038427285e100821b742d0801d021e00e42e1904f0b8a14ac15d81ad0ce20d6c08881f5061212ec46080bc80d7002c03580070ab201cca6e8b77005229fc10d807880e701ac5be8073001601ac03a83df00d22d940388b5707c62ddc044807b265901d6005806b16fa001c03b843100e901de005806b000e01dc216807580ea18fc5bb4075801602240358075277a397c03dc65914fe029403cc373166101de005806b011200fc0388b57097201d431f8b77265a54c432c857d03f6029453f8fb504ba2cc203ac06b00e718e4099407180160024044800d024a01be0058089209a002401a863f0aa901ae047800a80d3033c00540638016090c03186c327ad019e033875c80bb0ee40d2808b13f5014600586e502860c040038559025a3ab43ad87a302ea48c418f404d96fa2d3c5d480d11649006e98f800a802f38ec7b482531f71005609a800a801f1b7493693028017002c00d80b28017030c00a800f00161a2c1b893b90155005600b80b28017005400580768073139436e8718806f167c2cb402f8d8613ec2e440259736166a011c70b0e1e1a5200ac0150171006e007800b012d005e1bc800f002e002e00d800f0015006e00780a4802f01cc1ba804c802b025c007c18d001200540d1800f10d2425ca058597289e3c2435f86c700e20046a318442801f003c01d8025002a068400b81e90021005e1b5836904ce1b1c38485af0b2d0056007803b004a02a405180150b5e005c2d880a0802f003c01d8025015200540518010802b425c05a85968023003c01d80c3001216bc5ec801500e9003e01a80292772006c00b85e1031a00bc008805b28e23edc0078b0b00460dec01b88690b36167c27186c713ae0db412d928101860c04048403780460dec0c6801100b63edca388017005e112c0499463285a179444d80e308ae12a401b90970d7e1b0c01c93590c5d008e0088017031a00bc1b486c70b36165c01b844b0b3e52bc0714011831a00c4028836b06d20a4c36383130342068c2cd8597156e12a40119409002204e2028c18d005e0dec00a829306be068456781c100a221a48a4918480a3005c22585e501c61bbc0368eba802b0dec00b818d06da1b1c36086c50616166c2cb844b28c6005445885e5059618bc071402f805200bc0c6803500a201e4a388fb7006e1b1c1b680b704d2108c1a8403780b63edc00794710b36165ca31942d156e12a401b85ed294e16da007c4f3001e165a028d3b900520faa017c06f06ea030a00ac36d06d6073c93f400f8b6a16cc48e400ba9aa002c0f280810b62003c017400b80f6000c1a9800b0036088c0a58ebd0ef607ac034818d2196005407e80be801753640f5818d00160682017c1e5036d003e02e85d6800702240f5800f0bae04a4ab7803b006211ec99a80f9015e000c84f852907a6067c04a8f1f00f600bc00d87790c72038a005c1eb06a6002a017c02f00a2058470185f51bf501466f485f51be500be094816d02c604c42fa8ee2801f04a40f5819f001e55bc0448987213e01ec758803b06a65354059400f83d6003c1e0956f20be07ac0cf803111520144003807b158a16b478f400faade417c07c81eb0e7e4c24017800f12c1000e09481eb033e00ec984956f01a6072406a90e3001a000c03593350da20b2c704406b825255bc0f580d301aa0f0c871930900d6027c344906480d7035c09481eb033e0634094956f007607ac0cf80d301aa0f0c871800d015e5364984858f21220d2c192801b00d618d407140d7825207ac0c5819e81ab07ac0cf81c9261216bc27340d383d636f2005c3c3006203dc14c800a81a3158c2d0838501e1033e2c38006819718d45e8409b83c2026a05fc03b122901de03b80be80bf157c02f40c3818600a407f40c3a77249da025c5e70dde012a03bc029016501d61ba806e802f005c6e780748037006c03b40958036025205fc01b17b902e600d8b508167006c53e40ab8036223a04bc01b2a4101e600d89c880eb006c634407380362b1a037c01b18dd013600d8a8a802f006c04b80ab1a0226f401d818d29aa338c02d8fb717da01cc05481fb002e24fc06d8137009a01bc65c950d19a101ce00d8097015626f403a8073164e09a44bc4075803602ac04b818d005201d47db8cff007653540598077137a12a444d863100f2034205ac4f9007102ce9dc80ab8036520a050d58701b5025e00d814f1861024600d8bed17e2198c5f9404b8616012a03ecf4d04820c8ca8e4079831a016c9bf813f00f20dac36386c10d8a2e1c11e8f310e824fdc04b9409150e2ada01dd3b90076427c1d1956f080a014c5eb403b80fa438c050808900524c6c865930919d200ec05584db012102ae044807d03d600a405090e3263633a401d90cb2612395c048403b83d6022486584230c5200ec1a940a180fa022487190cb2612238426d84c90123) (q (ReplayFast.packedGroup 6 0xc55740e180062baa06fc0031511036e00181ee81b3000c11640d7800613a206ac0030965034e00182f2819f000c0c440cb80065132005c57f0015030e00191488183227c00540bf800653fa05ec0032a0d02ee2c4800a817340a400540b7a0c2002a05ac6eb001502ce2c3800a8163000c62940af8006316a055c003180d011e00180468153000c49b40a7800604aa052c0031681028e0018c5c8143000c628409f8006288a04dc0031455025e0018b4a812b000c5a7409380062d22048c00316a5023e0018c54811b000c512408b8006318a044c003177d021e00189fc8107000c58b408180060bd203dc003157d01e600189ce80ef000c560407380062eea038c00318ad01be0018bc280d7000c636406980063182033c003129901960018c6680c7000c5d6405d80062caa02dc003180500c600481a5006202a493e4059800604ba028c00302560dbc9aa8b2e80934d545984045800620e201ec581001500ee005856920ce2d9201cd067001500d6a3b800a80672eac005402d8006558c571402b800604ac1c28b1a8047165c2cd84a90555007e784902b08ca425a00ec9ad0015004600580030b0e048a006c0032935001e001834c800b1b5c001c00b0112002c00280092992000c09240058016004400e8007025a0034072800500525374266401180d20014014801d014a0d62003c00b000a5374003801d0ab2004430d837104360432008c029000b002c0068003003a01a40028a4114aa004452e8219011e29340708a6a80230074001800506f2042a002c00b001a01a40018005069600740088bcf025a03941b88be1010e2ed2008c01100060162008c00b003a0044180800d0006007c09681b9007a00d200fc01d00221fb43cf8379000601a46578add0432511401983a48023002c0068069000600141a58007003a00ac00f8039195e08640478c9f028601140168011007600c43018ef70876231c6f4887704b201747794011801601a4001808f193e050c657800506960f7c22e84630c06008c00e82191df239dc84f8010808b002c034800d0056000c00f8039195e023c64f8143003a08644b48007000a0d2c37b843d08122394218815d008a37a412882591dde3bcc0938062808b002c002834b119e01a40018caf12d218d465a862911f2020a016c00b00d200340158003003e00e4657802d011e327c0a1801d043200ec0058007000a0d2c37b8efb15b228f445b936100ce1e1201dc069001a000c00f8039004705341118023074900e6005801d00560c04001812d260606e401ac08f199100ae0058003000a0d2c00e8069179e04b4981808f17a9007e9dc80a5003e002c001801d00d2303c0969303007100360058069000600740068c77146604b401a9303005500d6005801d000600141a58bc9060228cc0348c77025a00f4015c08f1901003601480a502760072001c00d0056021c006800300d2007400f837927722a9a006c06f000601a4006863f18e9003631f800b001a000c034808f19350036005800300d200ac01680070ab218fc659808d1959000e00e800d025a05a40068003006704a4011c031000a063401a819f03461b1c149934a80070074006812d0006007c032400d801a4ee40058033001a00741b880070ab20114a52800b001200ec3f2880d0fc640443f4871f000e156431f80510092023c01e8c7d197e12e4ad681d1198e333436f8663004500f600587ed0f3e007418a875f0fc61e8400385590079012600580050696001c2ac804880a3002c004803b000a0d2c003801d0ab20c04024cbb117b62f144968be50b423fec2798bd0807b050c0bb803c808b00741b8800b09ca138c00e8009006a023c0224035aaf600240c6809b00b63edc2cd878d004900ce005800d000e15640158009006600d428184e50c7e023c524403580161a2c00385590fca203431f808f009100ce9dc800c80570224005400d80160224005801d06e2023c032801d06e20414005801d06f20dc4002834b000e1564006878b0fc61fb43f287a10ebe1e7c406802b151e2a8401a85a1125a2a4a015c00b003a001c2ac8301028600f40bb9444801b00740528032800b00ac005800d000a14b2015c00b277a00aa022cc0901ca305201cc08f182d00ae00586fb0dd20074002802b00670dc41bc8aa88057002c002806906fa002c002801d06e2007408680510509007e1b8801c801b00ac00f83bf07860b0400684f505ed00ae002800a803f002c002800b003e0224052401f80160efc1e182c1277a437a006c00b263e007404793bd001a007c19c802b0066011400594dd0c360072019c00b263e537405d80330266015c065403380164c7c19c94dd0446007403480331f8600e40968ebd287a089c7b5837907c62a5a01ccbcd0c6a2f2a019c223003a01a4028814300663bd2015c01d014e0074015803906f22b32015c02b003900e600e806900a22b2a00ec00b00e20074035931f00722d7437580c1163101ae005801d00e20104044803f00d22d540358b630f12168427288cd000e15641a58b1902860484827937d09221fd41c5838d0ebe236408387d917e900e637d800a803b002c0358041011200fc00e807329ba4ef45cb8b21007202940ec4073801601cc0448125001607ec0358089007e001c2ac808d05b501ce005801d03f601ac044803f000e) (ReplayFast.packedGroup 5 0x74185803b006200ba01dc011007e010c01d402f804e003c0118045018200fc02a82df0c7e0074185802f097200641bd937e805f47345ad802f009501160078007006a00fc02a81d5002a00f402b804520e24b3a02bc011066d01560078007004e024405b8011014e00d401f803d008e014e04c8788809b156405b402781aa0044003801d001e2dbc5d480230616009c01a803f136200945be402786f64d5400e4023802e034a007c00f002f00cc00e400f81a6003c1ba8007003a005c06a830b00460096018802480470044053809d01bd005e0088371001e0dd40538023000200e402380170dba16844d8866b0cd2499402f81ad004d0096279818d0b3601b40124031802202b40c68949006202fa007c0dd06ea01c4007863f0141003e008802306ea01c40538371019202a4047800f006f00e4023400f8cc6003c0c6802f006d008e01c8375000201bc0358067016a00d41b880ab061618fc034800d031a0da40178022803307544079254802719b46e780010cda19cc3328675003a02d401a8019012a02dc0388559007a02cc02380a706e2004c04e805a8033536431a80ae802700649be923f136203bc0d581610025001e05a801c8003000418b8006803f010433e801e808b11b40234031a772053406d4021a772021200fc37900f1006e00d80a4803b001c000401b8972025200bc375008e3cb40534001803a02e4000803d02b622dc84b4005805202f2000c01b009a02e401e80b3004201540028047014e000400b8041012e024402b88e900fa017200bc00106024d7c046805300ae08d403e80cf0639000605c85590112021c04186e106e21e2c03187e300fa40443f78001132a184c6dd806e800b02e4059801f000a005c03f4005817202cc002401f817200f402281330d0a005e00f801700610116026801f0042015405c803d06ea0104712880d0fca4c0c0948eb1008a4e12010c04d0042015601f8375007e02c4039837100ae01f40644021817200f400f8021006302e4059803d0062011c053806f00a7024404d83010dca050c75687a3064208d4032403180620dd45cf805706de01f459f403186ea2ca2010c5a1008e04cc3428017846a0e1400b8000803f0134075801f0042038401880808043014c010824100aa392a029c0eb017210f48158435018a031c12186870ed20334074401f81720134029803d0166007a075c0b901d6014c64780ec81d7427c02680e301d602e407680210482392a076c43d0f9a40aa075d4d9213e01548b48a3a802f0c8ca159425002d013605d80b8805b00b472c80908007000c02640e980061082073c0032a290396001811e81c7))) (q (ReplayFast.packedGroup 4 0x2431f809e80130004027400381ae00060088001001e04b402c4001807200440078001002e000c1bd80510002005c01f800f0006002c0048019012900260008017001e000c005837b26aa032c00b803f03aa00041c080091675002e1bd8b81008e0e040244003807e0dec094802d0046000c006800b17020e14023400b807e002c00cc0530121002e01f800b0186502446f400d9652020c58e81d5001301840fd400180020022005c0d106de4dd459f40098022002c0078009007e2ea45b78569004200e45be400b8022003c0048019001a002c01f801b014e00dc010d37d02c248fa00dc2d903aa18e41d8923f0f5a204c2e2859f06ee29fc542803d09e651ea00cc011001e002401f812900362dcc048856905be006425a84b916c602b40718020803700240058039002200fc01284b5003624ac0708020804b051c02382df0031006e00884b900362d5c5aa81d524bd002e00e80b500990026004803301b100260058025001200cc58e402580662ca2004c011001200cc58d400983f61b74004870b01824eaa004c55f10b61f940048033163251949dc8b20804700440158b72801f001c01a8011001e00bc0188981007e011400e830b000e008c0138b6b0f12009409940278c72009a018c023001e01d431f8026805f003c01180450182) (q (ReplayFast.packedGroup 3 0x28a004c3750009001e0028375001618d4002837900f50016002802900010016002800d00162a0a002c001003a004400a80050072003c0048033008200fc0738377150a29fc0098788800b005c020803f0caa00e400e8007016e001400ac00f0c6a2e7a007c0c10052034a002c005002200240ea85590b422c2491f85c50fca0dec40590111b76197c91c8051114a4d54072400d86ee0026004800d0182034a006c00b012618d404b40098012002ea6c80008013024c04880150022029c2ac80bb007a0004020803f008e195458487890fca197c45292390149000e345800180024ee400140018002007a001c0010006) (ReplayFast.packedGroup 1 0x141ba8003000200a40698007000a0304045802906f201da003c635000e002400580030052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37312 : (runProg 6 (evenMask 217) (s37312,get4 s37312 0) p37312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h52 h64 h76 h78 h84 h90 h100 h109 h116 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u110 := (R u126 (R u109 (R u78 Z2384 78) 109) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s37312 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3752,Z7829,(R u1 Z3 1)⟩,⟨(R u65 Z845 65),(R Z4806 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1753 100),(R Z5517 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2611,(R Z6783 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4022 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u30 Z1084 30),(R Z5201 u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z1972 u110 110),Z5722,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6942,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4330,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),(R Z5303 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5871 u117 117) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7217 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),Z4614,(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨Z1557,(R (R Z5389 u90 90) u127 127),Z1557,Z1557⟩,⟨(R u100 Z2276 100),Z6378,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3517,Z7563,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3799,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4829 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1794 100),Z5570,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2658,Z6809,Z2658,Z2658⟩⟩,⟨⟨Z286,(R Z4192 u90 90),Z286,Z286⟩,⟨(R Z1126 u94 94),(R Z5221 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2010 71),Z5759,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7040,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4407 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),(R Z5321 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2196,Z6030,Z2196,Z2196⟩,⟨Z3337,Z7275,Z3337,Z3337⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4686,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z1600,(R (R Z5412 u90 90) u117 117),Z1600,Z1600⟩,⟨Z2407,Z6502,Z2407,Z2407⟩,⟨Z3572,Z7619,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3837,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R Z4865 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1866 100),(R Z5613 u117 117),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u52 (R u20 Z2681 20) 52),(R Z6843 u28 28),(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4253 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),Z5242,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2055 u36 36),Z5800,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2957 121),Z7091,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z500,(R Z4455 u117 117),Z500,Z500⟩,⟨Z1389,(R Z5341 u90 90),Z1389,Z1389⟩,⟨Z2228,Z6114,Z2228,Z2228⟩,⟨Z3386,Z7418,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z739 71),Z4722,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5441,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2472,Z6713,Z2472,Z2472⟩,⟨Z3649,(R Z7696 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,(R (R Z4893 u76 76) u127 127),Z1046,Z1046⟩,⟨Z1931,(R Z5642 u127 127),Z1931,Z1931⟩,⟨Z2826,Z6889,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z336 7),(R Z4291 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u20 Z1201 20),Z5278,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2080,(R Z5846 u127 127),Z2080,Z2080⟩,⟨(R u57 Z3032 57),Z7167,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z547,Z4570,Z547,Z547⟩,⟨Z1485,(R Z5371 u90 90),Z1485,Z1485⟩,⟨Z2248,Z6298,Z2248,Z2248⟩,⟨Z3441,(R Z7512 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z787 78),(R (R Z4784 u76 76) u90 90),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1720,Z5496,Z1720,Z1720⟩,⟨(R u57 Z2512 57),Z6743,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3696,(R Z7750 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3757,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z4813 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z5533,Z1758,Z1758⟩,⟨(R u52 Z2619 52),Z6793,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4030 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5205 u90 90),Z1103,Z1103⟩,⟨Z1977,Z5738,Z1977,Z1977⟩,⟨(R (R Z2877 u117 117) u127 127),Z6955,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z387,Z4358,Z387,Z387⟩,⟨Z1256,(R Z5307 u117 117),Z1256,Z1256⟩,⟨(R (R Z2162 u46 46) u58 58),Z5962,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7224,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4651,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1566,(R Z5400 u90 90),Z1566,Z1566⟩,⟨(R u100 Z2285 100),Z6402,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3525,Z7584,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3806,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z915 u90 90),(R Z4836 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1817,(R Z5576 u127 127),Z1817,Z1817⟩,⟨(R Z2662 u116 116),Z6815,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u78 Z290 78),Z4215,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1132 7),Z5226,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z5772,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z7046,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,(R Z4418 u127 127),Z440,Z440⟩,⟨Z1372,(R (R Z5326 u90 90) u127 127),Z1372,Z1372⟩,⟨Z2210,Z6050,Z2210,Z2210⟩,⟨Z3353,(R Z7322 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z707 7),(R Z4694 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1604 u127 127),(R (R Z5416 u90 90) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2425 u45 45),Z6522,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3611,Z7627,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z973 20),(R Z4870 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5619,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6852,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4262 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R Z5246 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2061 100),Z5804,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7098,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z515,(R Z4466 u127 127),Z515,Z515⟩,⟨Z1393,(R Z5346 u90 90),Z1393,Z1393⟩,⟨Z2234,Z6138,Z2234,Z2234⟩,⟨Z3413,(R Z7449 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z746 71),(R Z4732 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),Z5461,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6719,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3665,Z7727,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3983 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,(R (R Z4897 u76 76) u127 127),Z1054,Z1054⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5648 u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2833,Z6893,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4298 u90 90) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1217,Z5282,Z1217,Z1217⟩,⟨(R u57 Z2099 57),Z5854,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3047 121),Z7194,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z553,Z4580,Z553,Z553⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5376 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2255,Z6318,Z2255,Z2255⟩,⟨Z3447,(R Z7522 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4789 u76 76) u90 90),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1735 u36 36),Z5501,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2541 121),Z6750,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3712,(R Z7755 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3761,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R Z4819 u76 76),Z864,Z864⟩,⟨Z1782,Z5549,Z1782,Z1782⟩,⟨Z2629,Z6799,Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4037 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1109,Z5209,Z1109,Z1109⟩,⟨(R u7 Z1987 7),Z5745,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2888,Z6988,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z401 1),Z4370,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1279 121),(R Z5311 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,Z5986,Z2177,Z2177⟩,⟨Z3317,(R Z7248 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u109 Z641 109),Z4662,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1579,(R (R Z5404 u90 90) u117 117),Z1579,Z1579⟩,⟨(R u109 Z2336 109),Z6422,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3550,(R Z7590 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3821,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z922 20),(R Z4854 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u100 Z1849 100),(R Z5582 u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u52 Z2667 52),(R Z6829 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 Z304 7),Z4231,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),Z5232,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z5777,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),(R Z7072 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4435,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1377,(R Z5331 u90 90),Z1377,Z1377⟩,⟨Z2219,Z6070,Z2219,Z2219⟩,⟨Z3373,Z7373,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),Z4703,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5425,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u109 Z2431 109),(R Z6546 u28 28),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3632,(R Z7644 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z4883 u76 76),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R Z1897 u45 45),Z5632,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 Z2809 126),Z6874,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4274 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1177,Z5266,Z1177,Z1177⟩,⟨(R u100 Z2068 100),(R Z5812 u117 117),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z3018,Z7124,Z3018,Z3018⟩⟩,⟨⟨Z531,Z4535,Z531,Z531⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5350 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2238,Z6190,Z2238,Z2238⟩,⟨Z3424,Z7490,Z3424,Z3424⟩⟩,⟨⟨Z758,(R Z4773 u76 76),Z758,Z758⟩,⟨(R u65 Z1694 65),Z5475,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,Z6731,Z2498,Z2498⟩,⟨Z3671,(R Z7737 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3990 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1073 u117 117),(R (R Z4902 u76 76) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1956,Z5708,Z1956,Z1956⟩,⟨Z2839,Z6897,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z344 7),(R Z4303 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1228,Z5293,Z1228,Z1228⟩,⟨(R u121 Z2119 121),Z5860,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3060 121),Z7203,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z561,(R Z4587 u127 127),Z561,Z561⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5380 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2266 u36 36),Z6346,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3471,(R Z7527 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z811,(R (R Z4794 u76 76) u90 90),Z811,Z811⟩,⟨(R u100 Z1740 100),Z5506,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2556 u117 117),Z6755,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3719,(R Z7765 u28 28),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z879 20),(R Z4823 u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1790 u36 36),Z5566,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2652,Z6805,Z2652,Z2652⟩⟩,⟨⟨(R Z269 u14 14),(R Z4044 u76 76),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1118,Z5217,Z1118,Z1118⟩,⟨(R u7 Z1995 7),Z5754,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2908,(R Z6997 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z421 65),Z4394,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5316 u90 90),Z1358,Z1358⟩,⟨(R Z2187 u110 110),Z6002,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3327,(R Z7256 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z683 78),(R Z4670 u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1584,(R (R Z5408 u90 90) u117 117),Z1584,Z1584⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6450,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3566,(R Z7594 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,(R Z4859 u76 76),Z958,Z958⟩,⟨(R u100 Z1857 100),Z5598,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u52 (R u20 Z2673 20) 52),Z6838,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩⟩,⟨⟨(R u7 Z315 7),Z4246,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z5237,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,(R Z5784 u117 117),Z2044,Z2044⟩,⟨(R u121 Z2952 121),Z7082,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4446,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1384,(R (R Z5336 u90 90) u117 117),Z1384,Z1384⟩,⟨Z2223,Z6090,Z2223,Z2223⟩,⟨Z3380,Z7407,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z723 7),(R Z4711 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1649,Z5433,Z1649,Z1649⟩,⟨Z2454,Z6598,Z2454,Z2454⟩,⟨Z3642,(R Z7688 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u52 (R u20 Z989 20) 52),(R (R Z4888 u76 76) u127 127),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R Z1920 u117 117),Z5638,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2816 126),Z6885,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4286 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1193 20),Z5271,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u100 Z2073 100),Z5841,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z3022 57),(R Z7134 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z541 u76 76),Z4562,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1447,(R Z5366 u90 90),Z1447,Z1447⟩,⟨Z2242,(R Z6254 u28 28),Z2242,Z2242⟩,⟨Z3430,Z7497,Z3430,Z3430⟩⟩,⟨⟨(R Z780 u14 14),(R Z4778 u76 76),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1701 65),(R Z5480 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2505 u128 128),Z6737,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3689,(R Z7743 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4006 u76 76),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1077,(R Z5195 u90 90),Z1077,Z1077⟩,⟨Z1963,Z5715,Z1963,Z1963⟩,⟨Z2850,Z6904,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4310 u90 90) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1232,Z5298,Z1232,Z1232⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5866,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7209,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z571 u28 28),Z4602,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5385 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u100 Z2270 100),(R Z6362 u28 28),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3501,Z7542,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1749 100),Z5512,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2605,Z6761,Z2605,Z2605⟩,⟨Z3727,Z7790,Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3753,Z7831,(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z4810 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1754 100),Z5518,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2612 u116 116),Z6785,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z194,(R Z4025 u76 76),Z194,Z194⟩,⟨Z1088,(R Z5202 u90 90),Z1088,Z1088⟩,⟨(R Z1974 u110 110),Z5723,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2874 u117 117),Z6946,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z369 71),Z4334,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1242 57),Z5304,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5872 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z7218,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z625 u45 45),Z4615,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1558,(R Z5397 u90 90),Z1558,Z1558⟩,⟨(R u100 Z2279 100),Z6382,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3519,(R Z7568 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3801,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4832 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1797 100),Z5572,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2659,Z6811,Z2659,Z2659⟩⟩,⟨⟨(R u78 Z287 78),Z4200,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1127 u94 94),Z5222,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2012 71),Z5768,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2928 u128 128),Z7042,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4410,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1366 u28 28),(R (R Z5323 u90 90) u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2198,Z6038,Z2198,Z2198⟩,⟨Z3341,Z7286,Z3341,Z3341⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4687,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R Z1601 u127 127),(R (R Z5413 u90 90) u117 117),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2418,Z6506,Z2418,Z2418⟩,⟨Z3574,Z7623,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3840,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R Z4866 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5614,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u52 (R u20 Z2684 20) 52),(R Z6844 u28 28),(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4254 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R Z5243 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2056 u36 36),(R Z5801 u127 127),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u121 Z2961 121),Z7092,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z503,Z4458,Z503,Z503⟩,⟨Z1390,(R Z5342 u90 90),Z1390,Z1390⟩,⟨Z2230,Z6118,Z2230,Z2230⟩,⟨Z3388,Z7420,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z740 71),Z4723,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5442 u127 127),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6714,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3651,Z7715,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3955,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1047,(R (R Z4894 u76 76) u117 117),Z1047,Z1047⟩,⟨Z1937,Z5644,Z1937,Z1937⟩,⟨Z2827,Z6890,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z337 7),(R Z4294 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1206,Z5279,Z1206,Z1206⟩,⟨Z2083,(R Z5848 u117 117),Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z7188,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z548,Z4571,Z548,Z548⟩,⟨Z1487,(R (R Z5372 u90 90) u127 127),Z1487,Z1487⟩,⟨Z2249,Z6302,Z2249,Z2249⟩,⟨Z3443,Z7515,Z3443,Z3443⟩⟩,⟨⟨(R u78 Z788 78),(R (R Z4785 u76 76) u90 90),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1729,Z5497,Z1729,Z1729⟩,⟨(R u57 Z2516 57),Z6744,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3707,(R Z7751 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R Z4815 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,Z5535,Z1763,Z1763⟩,⟨(R u52 Z2620 52),Z6794,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4031 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R Z5206 u90 90),Z1105,Z1105⟩,⟨(R u7 Z1981 7),Z5740,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2878,Z6960,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z389 1),Z4362,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),(R Z5308 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2164,Z5970,Z2164,Z2164⟩,⟨(R (R Z3233 u61 61) u64 64),Z7227,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z632 78) 109),Z4654,(R u109 (R u78 Z632 78) 109),(R u109 (R u78 Z632 78) 109)⟩,⟨Z1571,(R Z5401 u90 90),Z1571,Z1571⟩,⟨(R Z2291 u76 76),Z6406,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3534,Z7585,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3808,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4837 u76 76) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1845 100),Z5578,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2663 u116 116),Z6818,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u78 Z291 78),Z4219,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u7 Z1135 7),Z5228,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z5774,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),Z7049,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z450,Z4430,Z450,Z450⟩,⟨Z1373,(R Z5327 u90 90),Z1373,Z1373⟩,⟨Z2212,Z6054,Z2212,Z2212⟩,⟨Z3355,Z7337,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z710 7),(R Z4695 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1605 u127 127),(R (R Z5417 u90 90) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2426,(R Z6534 u28 28),Z2426,Z2426⟩,⟨Z3613,Z7629,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z4871 u76 76),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1871,Z5620,Z1871,Z1871⟩,⟨(R (R Z2741 u54 54) u61 61),Z6865,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4263 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z5258,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2062 100),Z5805,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7103,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z517,(R Z4467 u127 127),Z517,Z517⟩,⟨Z1427,(R Z5347 u90 90),Z1427,Z1427⟩,⟨Z2235,Z6166,Z2235,Z2235⟩,⟨Z3415,(R Z7450 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4768 u76 76) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),Z5467,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2485,Z6720,Z2485,Z2485⟩,⟨Z3666,Z7729,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3985 u76 76) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1060,(R (R Z4898 u76 76) u117 117),Z1060,Z1060⟩,⟨Z1951,Z5650,Z1951,Z1951⟩,⟨Z2834,Z6894,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4299 u90 90) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1222,Z5283,Z1222,Z1222⟩,⟨(R u121 Z2112 121),Z5855,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),Z7198,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z555,Z4582,Z555,Z555⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5377 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2258,Z6322,Z2258,Z2258⟩,⟨Z3449,(R Z7523 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u78 Z800 78),(R (R Z4790 u76 76) u90 90),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R Z1736 u36 36),(R Z5502 u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2542 121),Z6751,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3713,(R Z7759 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z866 20),(R Z4820 u76 76),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1787 u36 36),Z5552,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2632,Z6801,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4038 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,Z5211,Z1112,Z1112⟩,⟨(R u7 Z1990 7),(R Z5746 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u52 Z2897 52),(R Z6993 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u1 Z402 1),Z4380,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1280 121),(R Z5312 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2183 u110 110),(R Z5990 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3319,(R Z7250 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u109 Z644 109),Z4665,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1580,(R Z5405 u90 90),Z1580,Z1580⟩,⟨(R u109 Z2339 109),Z6426,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3551,(R Z7591 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z924 20),(R Z4856 u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u100 Z1851 100),Z5584,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u52 Z2668 52),Z6832,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z305 7),Z4235,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),Z5233,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2024,(R Z5778 u127 127),Z2024,Z2024⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7074,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z462 u14 14),Z4436,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1378,(R Z5333 u90 90),Z1378,Z1378⟩,⟨Z2220,Z6074,Z2220,Z2220⟩,⟨Z3375,Z7398,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),Z4704,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,Z5426,Z1637,Z1637⟩,⟨(R u109 Z2438 109),(R Z6550 u28 28),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3633,(R Z7648 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z982 20),(R Z4884 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u109 Z1899 109),Z5633,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u126 Z2812 126),Z6878,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4275 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R Z5267 u127 127),Z1182,Z1182⟩,⟨(R u100 Z2069 100),(R Z5815 u127 127),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z3019 57),(R Z7128 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z535,Z4543,Z535,Z535⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5351 u90 90) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2239,(R Z6194 u28 28),Z2239,Z2239⟩,⟨Z3425,(R Z7491 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z776,(R Z4774 u76 76),Z776,Z776⟩,⟨(R u65 Z1695 65),Z5476,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6733,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3672,(R Z7738 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3994 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u117 117),(R (R Z4903 u76 76) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1957,Z5710,Z1957,Z1957⟩,⟨Z2842,Z6898,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z361 71),(R Z4306 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1229 u84 84),(R Z5294 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5861 u127 127),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z3071,Z7204,Z3071,Z3071⟩⟩,⟨⟨Z564,Z4593,Z564,Z564⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5381 u90 90) u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2267 u36 36),Z6350,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3472,(R Z7528 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1741 100),(R Z5508 u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2560,Z6756,Z2560,Z2560⟩,⟨Z3722,(R Z7767 u28 28),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,(R Z4824 u76 76),Z882,Z882⟩,⟨Z1791,Z5567,Z1791,Z1791⟩,⟨Z2655,Z6806,Z2655,Z2655⟩⟩,⟨⟨Z270,(R (R Z4046 u76 76) u127 127),Z270,Z270⟩,⟨Z1121,(R Z5218 u117 117),Z1121,Z1121⟩,⟨(R u7 Z1996 7),Z5755,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2914,(R Z7000 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u65 Z422 65),Z4398,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1362 u28 28),(R Z5317 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2188 u110 110),Z6010,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3328,Z7258,Z3328,Z3328⟩⟩,⟨⟨(R u78 Z689 78),(R Z4671 u127 127),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1585,(R Z5409 u90 90),Z1585,Z1585⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z6454 u28 28),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3568,(R Z7596 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨Z961,(R Z4861 u76 76),Z961,Z961⟩,⟨(R u100 Z1859 100),Z5608,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u52 (R u20 Z2675 20) 52),(R Z6839 u28 28),(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨(R u7 Z316 7),Z4247,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z5238,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2045,Z5786,Z2045,Z2045⟩,⟨(R u121 Z2953 121),Z7084,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z493,Z4447,Z493,Z493⟩,⟨Z1386,(R Z5337 u90 90),Z1386,Z1386⟩,⟨Z2224,Z6098,Z2224,Z2224⟩,⟨Z3382,Z7408,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),(R Z4715 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1653 u94 94),Z5436,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2459,Z6602,Z2459,Z2459⟩,⟨Z3644,(R Z7690 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z4889 u76 76),Z1023,Z1023⟩,⟨Z1924,(R Z5639 u117 117),Z1924,Z1924⟩,⟨(R u126 Z2818 126),Z6886,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4287 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u20 Z1194 20),Z5272,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u100 Z2074 100),(R Z5842 u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z3029 57),Z7141,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z543 u76 76),Z4563,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u30 Z1448 30),(R Z5367 u90 90),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨Z2243,Z6258,Z2243,Z2243⟩,⟨Z3433,Z7498,Z3433,Z3433⟩⟩,⟨⟨(R Z782 u14 14),(R Z4779 u76 76),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1703 65),Z5488,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6738 u28 28),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3690,(R Z7744 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4010 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1079,(R Z5197 u90 90),Z1079,Z1079⟩,⟨Z1966,Z5718,Z1966,Z1966⟩,⟨Z2857,Z6905,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4311 u90 90) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1233 u84 84),Z5300,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5867 u127 127),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7210,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z599,Z4603,Z599,Z599⟩,⟨Z1553,(R (R Z5386 u90 90) u117 117),Z1553,Z1553⟩,⟨Z2271,Z6366,Z2271,Z2271⟩,⟨Z3503,Z7553,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z827 1),(R Z4799 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1750 100),Z5514,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2607 u116 116),Z6779,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3729,Z7804,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,Z7845,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z4811 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,Z5519,Z1756,Z1756⟩,⟨Z2613,Z6789,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4026 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1093 30),(R Z5203 u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z1975 u110 110),Z5733,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6949 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4342,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),Z5305,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2160 u58 58),Z5954,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7220,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4618 u127 127),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1560,(R Z5398 u90 90),Z1560,Z1560⟩,⟨Z2280,Z6386,Z2280,Z2280⟩,⟨Z3522,(R Z7578 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3803,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z913 u84 84),(R Z4833 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1799 100),Z5574,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2660 u116 116),Z6813,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u78 Z288 78),Z4203,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1128 u94 94),Z5224,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2013 71),Z5769,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7043 u28 28),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4414,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1368,(R Z5324 u90 90),Z1368,Z1368⟩,⟨Z2204,Z6042,Z2204,Z2204⟩,⟨Z3351,Z7287,Z3351,Z3351⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z4688,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R Z1602 u127 127),(R (R (R Z5414 u90 90) u117 117) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2422 u45 45),Z6514,(R Z2422 u45 45),(R Z2422 u45 45)⟩,⟨Z3575,Z7624,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R (R Z4867 u76 76) u127 127),Z969,Z969⟩,⟨(R (R u100 Z1868 100) u116 116),Z5615,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u52 (R Z2687 u36 36) 52),(R Z6845 u28 28),(R u52 (R Z2687 u36 36) 52),(R u52 (R Z2687 u36 36) 52)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4258 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z5244,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2057 100),Z5802,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2962 121),Z7096,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z509,Z4462,Z509,Z509⟩,⟨Z1391,(R Z5343 u90 90),Z1391,Z1391⟩,⟨Z2232,Z6126,Z2232,Z2232⟩,⟨Z3390,(R Z7444 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),(R Z4730 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,Z5458,Z1659,Z1659⟩,⟨(R (R Z2477 u46 46) u64 64),Z6717,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3661,Z7719,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z88,Z3967,Z88,Z88⟩,⟨Z1049,(R Z4895 u76 76),Z1049,Z1049⟩,⟨(R (R Z1948 u46 46) u54 54),Z5645,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2830,(R Z6891 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z338 7),(R Z4295 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,Z5280,Z1210,Z1210⟩,⟨(R u57 Z2086 57),Z5850,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z7189,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z550,(R Z4575 u117 117),Z550,Z550⟩,⟨Z1490,(R Z5373 u90 90),Z1490,Z1490⟩,⟨Z2252,Z6306,Z2252,Z2252⟩,⟨Z3445,Z7518,Z3445,Z3445⟩⟩,⟨⟨Z794,(R (R Z4786 u76 76) u90 90),Z794,Z794⟩,⟨Z1732,(R Z5498 u127 127),Z1732,Z1732⟩,⟨(R u57 Z2518 57),Z6745,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3708,(R Z7753 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z4816 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,Z5537,Z1765,Z1765⟩,⟨(R u52 Z2623 52),Z6795,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4034 u76 76) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,(R (R Z5207 u90 90) u127 127),Z1106,Z1106⟩,⟨(R u7 Z1984 7),Z5741,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u52 Z2884 52),(R Z6961 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u1 Z392 1),Z4363,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R (R Z5309 u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,Z5974,Z2166,Z2166⟩,⟨(R (R Z3234 u61 61) u64 64),Z7234,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z635 78) 109),Z4655,(R u109 (R u78 Z635 78) 109),(R u109 (R u78 Z635 78) 109)⟩,⟨Z1572,(R (R Z5402 u90 90) u127 127),Z1572,Z1572⟩,⟨(R u109 Z2332 109),(R Z6410 u28 28),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3545,(R Z7588 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3809,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z4850 u76 76),Z917,Z917⟩,⟨(R u100 Z1846 100),Z5579,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2664 u116 116),Z6825,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u78 Z293 78),Z4227,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u7 Z1137 7),Z5229,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),(R Z5775 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),Z7050,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z456,Z4431,Z456,Z456⟩,⟨Z1375,(R Z5329 u90 90),Z1375,Z1375⟩,⟨Z2213,Z6058,Z2213,Z2213⟩,⟨Z3359,Z7338,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z713 7),Z4699,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,Z5418,Z1606,Z1606⟩,⟨(R u109 Z2428 109),(R Z6538 u28 28),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3618,Z7631,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z976 20),(R Z4873 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1893 u45 45),Z5622,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6866,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4269 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),Z5259,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2064,(R Z5806 u127 127),Z2064,Z2064⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7104,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z518,(R Z4468 u127 127),Z518,Z518⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5348 u90 90) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2236,Z6174,Z2236,Z2236⟩,⟨Z3420,Z7471,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z749 71),(R Z4770 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),Z5468,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2487,(R Z6721 u28 28),Z2487,Z2487⟩,⟨Z3668,(R Z7733 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3986 u76 76) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,(R (R Z4899 u76 76) u117 117),Z1070,Z1070⟩,⟨Z1953,(R Z5651 u127 127),Z1953,Z1953⟩,⟨Z2836,Z6895,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4300 u90 90) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1223,(R Z5284 u127 127),Z1223,Z1223⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5856 u127 127),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z3058 121),Z7199,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z557,Z4584,Z557,Z557⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5378 u90 90) u117 117),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2261,Z6326,Z2261,Z2261⟩,⟨Z3469,(R Z7524 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z804,(R (R Z4792 u76 76) u90 90),Z804,Z804⟩,⟨(R Z1738 u36 36),(R Z5504 u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z2547 121),Z6753,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3715,(R Z7762 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z875 20),(R Z4821 u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1788 u36 36),Z5553,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2639,Z6802,Z2639,Z2639⟩⟩,⟨⟨Z247,(R Z4039 u76 76),Z247,Z247⟩,⟨Z1114,Z5212,Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z5750,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6995 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4382,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5313 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2185 u110 110),Z5994,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3321,(R Z7253 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z679 78),Z4666,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1581,(R Z5406 u90 90),Z1581,Z1581⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6434,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3559,(R Z7592 u28 28),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z926 20),(R Z4857 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u100 Z1853 100),(R Z5585 u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u52 (R u20 Z2670 20) 52),Z6835,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4239 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R Z5234 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,Z5780,Z2030,Z2030⟩,⟨(R u121 Z2949 121),Z7078,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4443,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1379,(R Z5334 u90 90),Z1379,Z1379⟩,⟨Z2221,Z6078,Z2221,Z2221⟩,⟨Z3376,Z7400,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z720 7),(R Z4706 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1638,Z5428,Z1638,Z1638⟩,⟨(R u109 Z2440 109),(R Z6554 u28 28),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3635,Z7662,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z4886 u76 76),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u109 Z1902 109),(R Z5634 u117 117),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u126 Z2813 126),Z6880,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4278 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u20 Z1183 20),Z5268,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2070,Z5838,Z2070,Z2070⟩,⟨(R u57 Z3020 57),(R Z7130 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z538,Z4547,Z538,Z538⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5363 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2240,Z6238,Z2240,Z2240⟩,⟨Z3427,Z7494,Z3427,Z3427⟩⟩,⟨⟨Z777,(R Z4775 u76 76),Z777,Z777⟩,⟨(R u65 Z1698 65),Z5478,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6734,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3675,(R Z7741 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3997 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1075 u117 117),(R Z5193 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1960,Z5711,Z1960,Z1960⟩,⟨Z2843,Z6900,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z362 71),(R Z4307 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1230 u84 84),Z5295,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2123 121),(R Z5862 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7205 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),Z4594,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5383 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2268 u36 36),Z6354,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3475,(R Z7530 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4796 u76 76) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1743,Z5510,Z1743,Z1743⟩,⟨(R u52 Z2576 52),Z6757,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3724,Z7772,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R (R Z4825 u76 76) u127 127),Z897,Z897⟩,⟨(R u100 Z1792 100),(R Z5568 u117 117),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2656,Z6807,Z2656,Z2656⟩⟩,⟨⟨(R Z271 u14 14),(R Z4190 u90 90),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1123 u94 94),Z5219,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1997 7),Z5756,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2920,Z7038,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z424 65),Z4402,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R Z5318 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2189,Z6014,Z2189,Z2189⟩,⟨Z3333,Z7261,Z3333,Z3333⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4675,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1590,(R Z5410 u90 90),Z1590,Z1590⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6494 u28 28),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3569,Z7601,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R Z4862 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1862 100),Z5611,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u52 Z2677 52),(R Z6840 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4248,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z5240,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2052 u36 36),(R Z5788 u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2955 121),(R Z7085 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z497,Z4450,Z497,Z497⟩,⟨Z1387,(R Z5338 u90 90),Z1387,Z1387⟩,⟨Z2225,Z6102,Z2225,Z2225⟩,⟨Z3384,Z7412,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z733 71),(R Z4716 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5437,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2461,Z6614,Z2461,Z2461⟩,⟨Z3645,(R Z7692 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,(R Z4891 u76 76),Z1032,Z1032⟩,⟨Z1925,Z5640,Z1925,Z1925⟩,⟨(R Z2821 u117 117),Z6887,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z334,(R Z4288 u90 90),Z334,Z334⟩,⟨(R u20 Z1195 20),Z5274,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u100 Z2075 100),Z5844,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 Z3030 57),Z7155,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z544 u76 76),Z4566,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1461,(R Z5368 u90 90),Z1461,Z1461⟩,⟨Z2245,Z6270,Z2245,Z2245⟩,⟨Z3437,(R Z7502 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z783,(R Z4781 u76 76),Z783,Z783⟩,⟨(R u65 Z1704 65),Z5489,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z6739,Z2507,Z2507⟩,⟨Z3691,(R Z7745 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4014 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u30 Z1081 30),(R Z5198 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1969,Z5719,Z1969,Z1969⟩,⟨Z2858,Z6906,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z366 71),Z4314,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1234 u84 84),Z5301,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2136,(R Z5868 u127 127),Z2136,Z2136⟩,⟨(R Z3120 u128 128),Z7211,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4607 u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1554,(R Z5387 u90 90),Z1554,Z1554⟩,⟨(R u100 Z2273 100),Z6370,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3505,Z7557,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),(R Z4800 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1751 100),Z5515,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2608 u116 116),Z6780,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3732,Z7824,Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,Z7850,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R (R Z4812 u76 76) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,(R Z5520 u127 127),Z1757,Z1757⟩,⟨(R u52 Z2614 52),Z6790,(R u52 Z2614 52),(R u52 Z2614 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4027 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1099 u54 54),(R (R Z5204 u90 90) u117 117),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z1976 u110 110),Z5736,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2876 u127 127),Z6951,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z386,Z4350,Z386,Z386⟩,⟨(R u57 Z1250 57),(R Z5306 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5958,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3231,Z7223,Z3231,Z3231⟩⟩,⟨⟨(R u109 (R u78 Z629 78) 109),Z4650,(R u109 (R u78 Z629 78) 109),(R u109 (R u78 Z629 78) 109)⟩,⟨Z1564,(R (R Z5399 u90 90) u117 117),Z1564,Z1564⟩,⟨(R u100 Z2282 100),Z6398,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3524,Z7581,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3805,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4835 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1805,Z5575,Z1805,Z1805⟩,⟨(R Z2661 u116 116),Z6814,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z289,Z4211,Z289,Z289⟩,⟨Z1129,Z5225,Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z5771,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7044,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z436,Z4415,Z436,Z436⟩,⟨Z1369,(R Z5325 u90 90),Z1369,Z1369⟩,⟨Z2207,Z6046,Z2207,Z2207⟩,⟨Z3352,Z7316,Z3352,Z3352⟩⟩,⟨⟨Z705,(R Z4691 u127 127),Z705,Z705⟩,⟨(R Z1603 u127 127),(R Z5415 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2423 u45 45),Z6518,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3608,Z7626,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z971 20),(R Z4869 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z5616 u127 127),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2735,(R Z6847 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z322 71),(R Z4260 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z5245,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,(R Z5803 u117 117),Z2058,Z2058⟩,⟨(R u121 Z2963 121),(R Z7097 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z514,Z4463,Z514,Z514⟩,⟨Z1392,(R Z5345 u90 90),Z1392,Z1392⟩,⟨Z2233,(R Z6130 u28 28),Z2233,Z2233⟩,⟨Z3412,(R Z7446 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z745 71),(R Z4731 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),Z5459,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6718,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3663,Z7723,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3982 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1051,(R Z4896 u76 76),Z1051,Z1051⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5646 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2832,Z6892,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4297 u90 90) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1212,(R Z5281 u117 117),Z1212,Z1212⟩,⟨(R u57 Z2091 57),(R Z5851 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),(R Z7192 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z551,Z4579,Z551,Z551⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5375 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2254,(R Z6310 u28 28),Z2254,Z2254⟩,⟨Z3446,Z7521,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z798 78),(R (R Z4788 u76 76) u90 90),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1734 u36 36),Z5500,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2535 121),Z6749,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3710,(R Z7754 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R Z4817 u76 76),Z859,Z859⟩,⟨Z1779,Z5548,Z1779,Z1779⟩,⟨Z2625,(R Z6796 u28 28),Z2625,Z2625⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4035 u76 76) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,Z5208,Z1108,Z1108⟩,⟨(R u7 Z1986 7),Z5744,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u52 Z2885 52),Z6978,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4366 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),Z5310,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z5978,Z2171,Z2171⟩,⟨(R (R Z3235 u61 61) u64 64),Z7244,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z637,(R Z4659 u117 117),Z637,Z637⟩,⟨Z1574,(R Z5403 u90 90),Z1574,Z1574⟩,⟨(R u109 Z2334 109),Z6418,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3547,(R Z7589 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3818,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z921 20),(R Z4853 u76 76),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u100 Z1848 100),(R Z5580 u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2665,Z6828,Z2665,Z2665⟩⟩,⟨⟨Z296,Z4230,Z296,Z296⟩,⟨(R u7 Z1139 7),Z5230,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z5776,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),Z7069,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z460,Z4434,Z460,Z460⟩,⟨Z1376,(R Z5330 u90 90),Z1376,Z1376⟩,⟨Z2217,(R Z6062 u28 28),Z2217,Z2217⟩,⟨Z3372,(R Z7358 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z714 7),Z4702,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,Z5424,Z1614,Z1614⟩,⟨(R u109 Z2429 109),(R Z6542 u28 28),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3620,Z7639,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u52 (R u20 Z977 20) 52),(R Z4874 u76 76),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1894,Z5623,Z1894,Z1894⟩,⟨(R (R Z2744 u54 54) u61 61),Z6870,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4271 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R Z5264 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2067 100),Z5808,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7114,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z519,Z4531,Z519,Z519⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5349 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2237,Z6178,Z2237,Z2237⟩,⟨Z3422,Z7483,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z751 71),(R Z4771 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),Z5470,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,Z6727,Z2489,Z2489⟩,⟨Z3670,(R Z7734 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3987 u76 76) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1072 u117 117),(R Z4901 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1954,(R Z5652 u127 127),Z1954,Z1954⟩,⟨Z2838,Z6896,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z343 7),(R Z4302 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1224,Z5292,Z1224,Z1224⟩,⟨(R u121 Z2117 121),(R Z5858 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),Z7202,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z559,(R Z4586 u127 127),Z559,Z559⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5379 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2264 u36 36),Z6334,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3470,(R Z7526 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4793 u76 76) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1739 100),(R (R Z5505 u117 117) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2548 121),(R Z6754 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3716,(R Z7763 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z877 20),(R (R Z4822 u76 76) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1789 u36 36),Z5556,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2651,Z6803,Z2651,Z2651⟩⟩,⟨⟨(R Z268 u14 14),(R Z4042 u76 76),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1115,Z5216,Z1115,Z1115⟩,⟨(R u7 Z1993 7),(R Z5752 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2907,(R Z6996 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z418 65),Z4386,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R Z5314 u90 90),Z1341,Z1341⟩,⟨Z2186,Z5998,Z2186,Z2186⟩,⟨Z3326,(R Z7254 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z680 78),Z4667,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1582,(R (R Z5407 u90 90) u127 127),Z1582,Z1582⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6446,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3564,(R Z7593 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3825,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,(R (R Z4858 u76 76) u127 127),Z943,Z943⟩,⟨(R u100 Z1855 100),(R Z5586 u127 127),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u52 Z2671 52),Z6836,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z314 7),Z4243,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z5236,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2038,Z5781,Z2038,Z2038⟩,⟨(R u121 Z2951 121),Z7079,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z484 78),Z4444,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1381,(R Z5335 u90 90),Z1381,Z1381⟩,⟨Z2222,Z6082,Z2222,Z2222⟩,⟨Z3378,(R Z7401 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z722 7),(R Z4707 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1640,Z5429,Z1640,Z1640⟩,⟨(R Z2452 u127 127),(R Z6558 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3641,Z7674,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z4887 u76 76),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u109 Z1908 109),Z5635,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u126 Z2815 126),Z6884,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4279 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u20 Z1189 20),Z5270,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2071,Z5840,Z2071,Z2071⟩,⟨(R u57 Z3021 57),(R Z7133 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4554,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5364 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2241,Z6250,Z2241,Z2241⟩,⟨Z3428,Z7496,Z3428,Z3428⟩⟩,⟨⟨(R Z779 u14 14),(R Z4777 u76 76),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1700 65),Z5479,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6735,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3677,(R Z7742 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z141,(R Z3998 u76 76),Z141,Z141⟩,⟨Z1076,(R Z5194 u90 90),Z1076,Z1076⟩,⟨Z1962,Z5714,Z1962,Z1962⟩,⟨Z2848,Z6903,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z363 71),(R Z4308 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1231 u84 84),Z5296,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2125 121),(R Z5864 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3107,Z7207,Z3107,Z3107⟩⟩,⟨⟨(R Z570 u28 28),Z4598,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5384 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2269,Z6358,Z2269,Z2269⟩,⟨Z3500,Z7535,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4797 u76 76) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,Z5511,Z1746,Z1746⟩,⟨(R (R Z2585 u54 54) u58 58),Z6760,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3725,Z7778,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,(R Z4828 u76 76),Z909,Z909⟩,⟨(R u100 Z1793 100),Z5569,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2657,(R Z6808 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u78 Z284 78),(R Z4191 u90 90),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R Z1124 u94 94),Z5220,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2007 71),Z5758,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7039,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4403,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),(R Z5320 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2194,Z6018,Z2194,Z2194⟩,⟨Z3335,Z7264,Z3335,Z3335⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4683,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1591,(R (R Z5411 u90 90) u127 127),Z1591,Z1591⟩,⟨Z2401,Z6498,Z2401,Z2401⟩,⟨Z3570,Z7615,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z4863 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5612,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u52 (R u20 Z2679 20) 52),(R Z6841 u28 28),(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4251 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z5241,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2053 u36 36),Z5796,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2956 121),Z7088,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z499,Z4451,Z499,Z499⟩,⟨Z1388,(R (R Z5339 u90 90) u127 127),Z1388,Z1388⟩,⟨Z2226,Z6110,Z2226,Z2226⟩,⟨Z3385,(R Z7413 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4719 u117 117) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5438,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2463,Z6650,Z2463,Z2463⟩,⟨Z3647,(R Z7693 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R Z4892 u76 76),Z1044,Z1044⟩,⟨Z1928,Z5641,Z1928,Z1928⟩,⟨Z2825,Z6888,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),(R Z4290 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u20 Z1200 20),Z5275,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2076,Z5845,Z2076,Z2076⟩,⟨(R u57 Z3031 57),Z7158,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z545,Z4568,Z545,Z545⟩,⟨Z1484,(R (R Z5369 u90 90) u117 117),Z1484,Z1484⟩,⟨Z2246,Z6294,Z2246,Z2246⟩,⟨Z3439,Z7508,Z3439,Z3439⟩⟩,⟨⟨(R Z784 u14 14),(R Z4782 u76 76),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1712,(R Z5493 u127 127),Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z6741,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3692,(R Z7747 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4021 u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1082,(R Z5199 u90 90),Z1082,Z1082⟩,⟨(R Z1971 u110 110),Z5720,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6931,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4318,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,(R Z5302 u127 127),Z1235,Z1235⟩,⟨Z2151,(R Z5869 u117 117),Z2151,Z2151⟩,⟨(R Z3121 u116 116),Z7216,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z4611,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1555,(R Z5388 u90 90),Z1555,Z1555⟩,⟨Z2274,Z6374,Z2274,Z2274⟩,⟨Z3506,Z7558,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z843 65),(R Z4802 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1752 100),Z5516,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2610 u116 116),Z6782,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3750,Z7827,Z3750,Z3750⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37312 ok37312)
