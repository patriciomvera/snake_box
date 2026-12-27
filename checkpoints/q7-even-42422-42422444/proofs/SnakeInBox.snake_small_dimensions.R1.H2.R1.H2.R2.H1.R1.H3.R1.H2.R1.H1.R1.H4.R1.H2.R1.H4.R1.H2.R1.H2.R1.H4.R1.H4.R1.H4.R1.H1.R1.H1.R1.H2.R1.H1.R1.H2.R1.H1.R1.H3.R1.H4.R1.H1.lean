import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s12740 : Store4 := (node (node (node (node (node (lf 1161964990027153412) (lf 8338874188302428700867) (lf 893021) (lf 1161964990027153412)) (node (lf 10256777044239291965458) (lf 5302214727) (lf 3285391) (lf 10256777044239291965458)) (node (lf 15369281669) (lf 1843421) (lf 112163071557696) (lf 15369281669)) (node (lf 11437512784544503578646) (lf 57731273498697) (lf 9150612004428334268512) (lf 11437512784544503578646))) (node (node (lf 13221666949) (lf 12027664488512367419458) (lf 3514795) (lf 13221666949)) (node (lf 837756402579759250) (lf 1008921229322158224) (lf 3416479) (lf 837756402579759250)) (node (lf 97318390243469) (lf 1008928926440472734) (lf 1884262) (lf 97318390243469)) (node (lf 11584834534455804051498) (lf 1941613) (lf 8560172030501967134728) (lf 11584834534455804051498))) (node (node (lf 1695903) (lf 57729796874309) (lf 3359035) (lf 1695903)) (node (lf 14966841503) (lf 12618104419007622332438) (lf 1277980) (lf 14966841503)) (node (lf 12819226791) (lf 15504007363) (lf 9150611975841031946284) (lf 12819226791)) (node (lf 35738356244535) (lf 811091) (lf 1044936278686892054) (lf 35738356244535))) (node (node (lf 10134659219) (lf 113263389532354) (lf 3539285) (lf 10134659219)) (node (lf 87650737709102135901454371) (lf 136354475983048) (lf 126454307012636) (lf 87650737709102135901454371)) (node (lf 12550856883) (lf 1044961022799544484) (lf 123158187999296) (lf 12550856883)) (node (lf 12953575609) (lf 974903) (lf 1044949475108126800) (lf 12953575609)))) (node (node (node (lf 1335443) (lf 6778626117) (lf 2105565) (lf 1335443)) (node (lf 117659959222418) (lf 14966972619) (lf 3252619) (lf 117659959222418)) (node (lf 126455515504802) (lf 15101304989) (lf 112163608428616) (lf 126455515504802)) (node (lf 135802505339063) (lf 128108608659657) (lf 8559955857719852957704) (lf 135802505339063))) (node (node (lf 109960827576452) (lf 127007486189767) (lf 3244303) (lf 109960827576452)) (node (lf 14832345237) (lf 1761491) (lf 3539325) (lf 14832345237)) (node (lf 1062944631225090188) (lf 15101321437) (lf 8412553061706957799468) (lf 1062944631225090188)) (node (lf 105015911211163) (lf 7315693645) (lf 8560289124092278980616) (lf 105015911211163))) (node (node (lf 3288473609) (lf 12101532530700077023300) (lf 3440961) (lf 3288473609)) (node (lf 12953297041) (lf 14967038103) (lf 8486276978811053899804) (lf 12953297041)) (node (lf 1369121227842879504) (lf 13134568226422340206660) (lf 123157516910646) (lf 1369121227842879504)) (node (lf 106115691405495) (lf 2023651) (lf 8560226089090658467876) (lf 106115691405495))) (node (node (lf 10403111059) (lf 42336231399437) (lf 3440993) (lf 10403111059)) (node (lf 15235063971) (lf 14832722075) (lf 109962706092076) (lf 15235063971)) (node (lf 12550824083) (lf 108203214782563847118798918) (lf 123158724870216) (lf 12550824083)) (node (lf 141300197695665) (lf 16712130743) (lf 8560226106682844512324) (lf 141300197695665)))) (node (node (node (lf 4630683653) (lf 125907840344261) (lf 210014640652350) (lf 4630683653)) (node (lf 153933104447496) (lf 53331750395977) (lf 3449251) (lf 153933104447496)) (node (lf 3959791659) (lf 6510338127) (lf 117661435084876) (lf 3959791659)) (node (lf 9076653869361651925142) (lf 128108541542600) (lf 8560081958509419560968) (lf 9076653869361651925142))) (node (node (lf 112711552966797) (lf 1035941177416278210) (lf 3522841) (lf 112711552966797)) (node (lf 1302683) (lf 1728659) (lf 3441023) (lf 1302683)) (node (lf 7449485359) (lf 1843409) (lf 8486367059599694495788) (lf 7449485359)) (node (lf 102816283967642) (lf 15906480301) (lf 936849886958714892) (lf 102816283967642))) (node (node (lf 1187981) (lf 14027399365) (lf 3211591) (lf 1187981)) (node (lf 105563720745104) (lf 9076798001593970114710) (lf 102265050841116) (lf 105563720745104)) (node (lf 105564995960976) (lf 130307497681061) (lf 105565599039546) (lf 105564995960976)) (node (lf 105015911309471) (lf 1728691) (lf 891820490707484740) (lf 105015911309471))) (node (node (lf 1220629) (lf 121509793800333) (lf 3391845) (lf 1220629)) (node (lf 12013887651) (lf 120960373571738) (lf 1409068) (lf 12013887651)) (node (lf 12416491669) (lf 131407277777063) (lf 9150548943038434689100) (lf 12416491669)) (node (lf 1597507) (lf 2039929) (lf 1597507) (lf 1597507)))) (node (node (node (lf 10000375941) (lf 918844288368394372) (lf 17248821441) (lf 10000375941)) (node (lf 10537361555) (lf 114912724066449) (lf 3187075) (lf 10537361555)) (node (lf 95669055742114) (lf 15101321431) (lf 125359358771296) (lf 95669055742114)) (node (lf 16711622839) (lf 1630363545496207434) (lf 1044936277747367944) (lf 16711622839))) (node (node (lf 1302673) (lf 40136939708425) (lf 3178801) (lf 1302673)) (node (lf 10671579287) (lf 186922480205844) (lf 105563585773596) (lf 10671579287)) (node (lf 16040468655) (lf 811043) (lf 112161729380396) (lf 16040468655)) (node (lf 4362575917) (lf 16040902862) (lf 8560226075896518934540) (lf 4362575917))) (node (node (lf 1450129) (lf 1663051) (lf 3391829) (lf 1450129)) (node (lf 123158188507280) (lf 16711950537) (lf 109961632350236) (lf 123158188507280)) (node (lf 1499315) (lf 128108474179749) (lf 125356808634426) (lf 1499315)) (node (lf 1581121) (lf 8121147479) (lf 936857586492899398) (lf 1581121))) (node (node (lf 10537312389) (lf 8707854109071898132620) (lf 3359083) (lf 10537312389)) (node (lf 125905692565667) (lf 6510321693) (lf 105565599039546) (lf 125905692565667)) (node (lf 11946721428) (lf 9076843046387410583718) (lf 136353133035596) (lf 11946721428)) (node (lf 15235326147) (lf 17249018089) (lf 15235326147) (lf 15235326147))))) (node (node (node (node (lf 1204357) (lf 1613893) (lf 892989) (lf 1204357)) (node (lf 118209782145171) (lf 14027448519) (lf 3482023) (lf 118209782145171)) (node (lf 1026915284114751620) (lf 1810637) (lf 123158187999296) (lf 1026915284114751620)) (node (lf 101717107957927) (lf 66527500755017) (lf 9150621013826612281444) (lf 101717107957927))) (node (node (lf 13221798021) (lf 12027736546106405347394) (lf 3547567) (lf 13221798021)) (node (lf 10478164998020038606868) (lf 1008921229187940496) (lf 3441021) (lf 10478164998020038606868)) (node (lf 130304007577765) (lf 1843297) (lf 2031736) (lf 130304007577765)) (node (lf 11584834534455804051482) (lf 893029) (lf 7674737322161552801800) (lf 11584834534455804051482))) (node (node (lf 1695919) (lf 44535120437257) (lf 3391803) (lf 1695919)) (node (lf 12953313437) (lf 14430134471) (lf 6862963500321660567580) (lf 12953313437)) (node (lf 16040452263) (lf 15504007331) (lf 109963377180726) (lf 16040452263)) (node (lf 4362592315) (lf 811059) (lf 8560172038198548529174) (lf 4362592315))) (node (node (lf 10403094675) (lf 44535388921925) (lf 3359063) (lf 10403094675)) (node (lf 11208532131) (lf 16644833480) (lf 100067101294636) (lf 11208532131)) (node (lf 12282388643) (lf 1062975421309026468) (lf 9150611986836148224064) (lf 12282388643)) (node (lf 141300197744825) (lf 7986667575) (lf 1071984267011932264) (lf 141300197744825)))) (node (node (node (lf 1597587) (lf 112713432342723) (lf 1941725) (lf 1597587)) (node (lf 117659959279767) (lf 16040714443) (lf 3375481) (lf 117659959279767)) (node (lf 126456052375714) (lf 14832738461) (lf 125357748158536) (lf 126456052375714)) (node (lf 135802102669479) (lf 136904835915977) (lf 8559964864919107715080) (lf 135802102669479))) (node (node (lf 13422952585) (lf 127008023060679) (lf 3260687) (lf 13422952585)) (node (lf 990878240020267148) (lf 14430134467) (lf 3359103) (lf 990878240020267148)) (node (lf 1062946280693858444) (lf 1843423) (lf 102266124582956) (lf 1062946280693858444)) (node (lf 104466155454634) (lf 7315693613) (lf 7674638245168773726220) (lf 104466155454634))) (node (node (lf 5435957257) (lf 12101532526851584983048) (lf 3506497) (lf 5435957257)) (node (lf 15100780689) (lf 16577650887) (lf 94568469331996) (lf 15100780689)) (node (lf 106114751783085) (lf 13134568226422340206628) (lf 125356540198966) (lf 106114751783085)) (node (lf 106115691405487) (lf 2023603) (lf 1044936280029069354) (lf 106115691405487))) (node (node (lf 12013723795) (lf 59928820162629) (lf 3490145) (lf 12013723795)) (node (lf 11476983971) (lf 122060556353738) (lf 117659287601196) (lf 11476983971)) (node (lf 12416606373) (lf 128108608643271) (lf 125357748158536) (lf 12416606373)) (node (lf 17248559289) (lf 16577781975) (lf 8560226107782356140102) (lf 17248559289)))) (node (node (node (lf 9463472261) (lf 125907571875973) (lf 210014640521278) (lf 9463472261)) (node (lf 1269787) (lf 114912858317001) (lf 3473785) (lf 1269787)) (node (lf 102816082665643) (lf 6510338079) (lf 125358016593996) (lf 102816082665643)) (node (lf 9076626847213796245654) (lf 136355080093896) (lf 882806691161735176) (lf 9076626847213796245654))) (node (node (lf 774704907479523460) (lf 1646665) (lf 3391773) (lf 774704907479523460)) (node (lf 1302679) (lf 6241804357) (lf 3473791) (lf 1302679)) (node (lf 11879702699) (lf 1859683) (lf 105564659515436) (lf 11879702699)) (node (lf 4362575931) (lf 130307430383788) (lf 7674728317161321299980) (lf 4362575931))) (node (node (lf 11879456909) (lf 15638012101) (lf 3490121) (lf 11879456909)) (node (lf 123155906789520) (lf 15101255881) (lf 7527136358968959959068) (lf 123155906789520)) (node (lf 1466419) (lf 125909316706469) (lf 109963645616186) (lf 1466419)) (node (lf 864796144299262110) (lf 135255098540210) (lf 909834889216999492) (lf 864796144299262110))) (node (node (lf 172051) (lf 8707854109071898132676) (lf 3457381) (lf 172051)) (node (lf 15235113123) (lf 122059885199514) (lf 136350985551916) (lf 15235113123)) (node (lf 12349489316) (lf 128108608413863) (lf 123158993305676) (lf 12349489316)) (node (lf 5033746499) (lf 206716307161192) (lf 5033746499) (lf 5033746499)))) (node (node (node (lf 11074117765) (lf 1026930679425286276) (lf 141303889002688) (lf 11074117765)) (node (lf 12550643867) (lf 1008921229322191048) (lf 3219847) (lf 12550643867)) (node (lf 102266125508770) (lf 15101321423) (lf 1835104) (lf 102266125508770)) (node (lf 136902151184567) (lf 1630363545496207402) (lf 8560145008904202862600) (lf 136902151184567))) (node (node (lf 1433745) (lf 57729796874311) (lf 3359031) (lf 1433745)) (node (lf 12819095707) (lf 186923151294484) (lf 109961632350236) (lf 12819095707)) (node (lf 11745452199) (lf 15504023779) (lf 9150548925446248644652) (lf 11745452199)) (node (lf 4362575901) (lf 16040902830) (lf 8560226080294565445652) (lf 4362575901))) (node (node (lf 1712273) (lf 1486230763086635074) (lf 3424597) (lf 1712273)) (node (lf 123158188490896) (lf 15034138824) (lf 117658213859356) (lf 123158188490896)) (node (lf 1532083) (lf 130307497435301) (lf 109964048269376) (lf 1532083)) (node (lf 175926223028284) (lf 8121147447) (lf 1044943977549987910) (lf 175926223028284))) (node (node (lf 85771907383428) (lf 8707854107422429315212) (lf 3391851) (lf 85771907383428)) (node (lf 15369281699) (lf 761933) (lf 112162668904506) (lf 15369281699)) (node (lf 12349374612) (lf 9076870067985174806694) (lf 125358687682646) (lf 12349374612)) (node (lf 13624729795) (lf 141303956185273) (lf 13624729795) (lf 13624729795))))) (node (node (node (node (lf 1335429) (lf 5167980613) (lf 761917) (lf 1335429)) (node (lf 100066162565266) (lf 16040730831) (lf 3359091) (lf 100066162565266)) (node (lf 127005875298467) (lf 1810589) (lf 125357211287616) (lf 127005875298467)) (node (lf 105015777091751) (lf 66527500738633) (lf 136354877866086) (lf 105015777091751))) (node (node (lf 1122313) (lf 118210990497987) (lf 3383707) (lf 1122313)) (node (lf 10537361557) (lf 1728595) (lf 3473789) (lf 10537361557)) (node (lf 792728653582860428) (lf 193520556818524) (lf 100067101294636) (lf 792728653582860428)) (node (lf 11584834534455803985946) (lf 893005) (lf 8560181037701221892104) (lf 11584834534455803985946))) (node (node (lf 113261375897744) (lf 57729259970569) (lf 3375425) (lf 113261375897744)) (node (lf 15100797085) (lf 14430134423) (lf 7084324429206577840156) (lf 15100797085)) (node (lf 16040583343) (lf 1035953273856082082) (lf 112162400469046) (lf 16040583343)) (node (lf 4362592311) (lf 679987) (lf 8560226081394077073430) (lf 4362592311))) (node (node (lf 12013707411) (lf 44535388921869) (lf 3277151) (lf 12013707411)) (node (lf 11476967587) (lf 14967087307) (lf 102266124582956) (lf 11476967587)) (node (lf 12282388627) (lf 1062977070777794724) (lf 126456722931776) (lf 12282388627)) (node (lf 17248559295) (lf 16712130791) (lf 7674737355146901635140) (lf 17248559295)))) (node (node (node (lf 1597603) (lf 125907571876035) (lf 17181802716) (lf 1597603)) (node (lf 1543675913) (lf 16040845519) (lf 3408249) (lf 1543675913)) (node (lf 1400875) (lf 1826911) (lf 1638472) (lf 1400875)) (node (lf 105015642841255) (lf 136904835899593) (lf 8560027915313891016712) (lf 105015642841255))) (node (node (lf 112711552868493) (lf 127008023044291) (lf 3227927) (lf 112711552868493)) (node (lf 4228112407) (lf 14430134419) (lf 3383707) (lf 4228112407)) (node (lf 1433647) (lf 15101321425) (lf 7527136367765052981292) (lf 1433647)) (node (lf 104466155454618) (lf 15906676941) (lf 882806691430170636) (lf 104466155454618))) (node (node (lf 5436219409) (lf 14027399367) (lf 3522881) (lf 5436219409)) (node (lf 15101075613) (lf 14430036119) (lf 100066027552796) (lf 15101075613)) (node (lf 106114751766673) (lf 13134568226422339960868) (lf 126456051843126) (lf 106114751766673)) (node (lf 106115691405471) (lf 1859795) (lf 8560172052492199690288) (lf 106115691405471))) (node (node (lf 14161207443) (lf 44535388872717) (lf 3514795) (lf 14161207443)) (node (lf 12013854883) (lf 122060556353690) (lf 125355869110316) (lf 12013854883)) (node (lf 12416606357) (lf 128108608643239) (lf 136352864600136) (lf 12416606357)) (node (lf 17248559281) (lf 16577781943) (lf 17248559281) (lf 17248559281)))) (node (node (node (lf 10000343173) (lf 125907840311429) (lf 17249018081) (lf 10000343173)) (node (lf 10671595675) (lf 123709085573321) (lf 3506553) (lf 10671595675)) (node (lf 102815948431523) (lf 6376054863) (lf 1671244) (lf 102815948431523)) (node (lf 9076653868811560468630) (lf 136355080077512) (lf 891813890416492552) (lf 9076653868811560468630))) (node (node (lf 918820095555379332) (lf 44535120453701) (lf 3490077) (lf 918820095555379332)) (node (lf 1564831) (lf 186923151409220) (lf 3506559) (lf 1564831)) (node (lf 11879702695) (lf 827491) (lf 109962706092076) (lf 11879702695)) (node (lf 4094124077) (lf 1957999) (lf 8560172032700990390284) (lf 4094124077))) (node (node (lf 1187977) (lf 15638077641) (lf 3195211) (lf 1187977)) (node (lf 123158188507292) (lf 16711950551) (lf 8486367050803601473564) (lf 123158188507292)) (node (lf 3959873587) (lf 130307766132933) (lf 112162668904506) (lf 3959873587)) (node (lf 864796144030826654) (lf 991351) (lf 936856486981271620) (lf 864796144030826654))) (node (node (lf 237589) (lf 8117504253868195217548) (lf 3506533) (lf 237589)) (node (lf 1351717) (lf 1810525) (lf 102266795671606) (lf 1351717)) (node (lf 12349489300) (lf 9076870068535266394310) (lf 125358016593996) (lf 12349489300)) (node (lf 13624713411) (lf 206716307161192) (lf 13624713411) (lf 13624713411)))) (node (node (node (lf 13221601413) (lf 1026932878649892996) (lf 3195139) (lf 13221601413)) (node (lf 12550660251) (lf 941365585509941392) (lf 3375485) (lf 12550660251)) (node (lf 102266259726498) (lf 15101321375) (lf 136354475212896) (lf 102266259726498)) (node (lf 16711688377) (lf 1630362445313294378) (lf 7305793433487435923464) (lf 16711688377))) (node (node (lf 1695889) (lf 44535120453641) (lf 3424567) (lf 1695889)) (node (lf 12819095703) (lf 1761367) (lf 112160655638556) (lf 12819095703)) (node (lf 12819226795) (lf 15369789635) (lf 123156845821996) (lf 12819226795)) (node (lf 4094009373) (lf 16040706222) (lf 8560289130689348747284) (lf 4094009373))) (node (node (lf 14027202705) (lf 13893214411) (lf 3473749) (lf 14027202705)) (node (lf 3422871587) (lf 16644833494) (lf 123155772080156) (lf 3422871587)) (node (lf 1466531) (lf 1062977070778040516) (lf 112163071557696) (lf 1466531)) (node (lf 175926223028272) (lf 974951) (lf 936859785516154954) (lf 175926223028272))) (node (node (lf 1237015) (lf 8707854109071898083468) (lf 3441003) (lf 1237015)) (node (lf 11611185285) (lf 761885) (lf 125356808634426) (lf 11611185285)) (node (lf 1499191) (lf 1908841) (lf 9150611998930776129622) (lf 1499191)) (node (lf 14161633475) (lf 16712016057) (lf 14161633475) (lf 14161633475))))) (node (node (node (node (lf 1597573) (lf 6778593349) (lf 208914457788476) (lf 1597573)) (node (lf 117658348609682) (lf 13893198023) (lf 3391859) (lf 117658348609682)) (node (lf 100067236438178) (lf 15101305037) (lf 1572928) (lf 100067236438178)) (node (lf 105015777091735) (lf 136904835916005) (lf 8559919828922833928200) (lf 105015777091735))) (node (node (lf 9664798852) (lf 127007083520195) (lf 3162383) (lf 9664798852)) (node (lf 10537312397) (lf 712787) (lf 3506557) (lf 10537312397)) (node (lf 1062946280693907620) (lf 193520556802128) (lf 7084387488397454164012) (lf 1062946280693907620)) (node (lf 105015911276699) (lf 892973) (lf 8560226073697495678984) (lf 105015911276699))) (node (node (lf 1140957193) (lf 57729796874249) (lf 3408193) (lf 1140957193)) (node (lf 15101075615) (lf 14967038151) (lf 7527046286976412385308) (lf 15101075615)) (node (lf 8781505959783715651750) (lf 1876069) (lf 8486466144289054965814) (lf 8781505959783715651750)) (node (lf 4228341815) (lf 1666396739890462770) (lf 8560172045895129923620) (lf 4228341815))) (node (node (lf 14161191059) (lf 59928551710789) (lf 3408225) (lf 14161191059)) (node (lf 12013838499) (lf 14967087259) (lf 105564659515436) (lf 12013838499)) (node (lf 12550824099) (lf 1892455) (lf 112163608428616) (lf 12550824099)) (node (lf 12953526449) (lf 16712130775) (lf 8560181070686570725444) (lf 12953526449)))) (node (node (node (lf 106663500726404) (lf 125907840311491) (lf 210014640652382) (lf 106663500726404)) (node (lf 18790662164) (lf 1712209) (lf 3424633) (lf 18790662164)) (node (lf 3020251171) (lf 6510338135) (lf 136352864600136) (lf 3020251171)) (node (lf 9076653869361651925158) (lf 136355080093924) (lf 8560036922513145774088) (lf 9076653869361651925158))) (node (node (lf 112711552835717) (lf 127008023109831) (lf 3490073) (lf 112711552835717)) (node (lf 6375596055) (lf 1728707) (lf 3408255) (lf 6375596055)) (node (lf 4228259887) (lf 1843421) (lf 8412580083304722071596) (lf 4228259887)) (node (lf 104466155389082) (lf 15906676909) (lf 909828289194442764) (lf 104466155389082))) (node (node (lf 9731940489) (lf 15638012103) (lf 3547567) (lf 9731940489)) (node (lf 15101075601) (lf 16577650839) (lf 7084387479601361141788) (lf 15101075601)) (node (lf 97318457409680) (lf 128108474425509) (lf 8412580091001303466042) (lf 97318457409680)) (node (lf 105015911309487) (lf 1859763) (lf 8560226095687728234544) (lf 105015911309487))) (node (node (lf 12013756563) (lf 59928551661581) (lf 3375461) (lf 12013756563)) (node (lf 15235080355) (lf 122060556288154) (lf 126455380754476) (lf 15235080355)) (node (lf 12013838485) (lf 131407277777095) (lf 117661435084876) (lf 12013838485)) (node (lf 1153027620231119024) (lf 16577650871) (lf 1153027620231119024) (lf 1153027620231119024)))) (node (node (node (lf 11074084997) (lf 1026932878649893058) (lf 17249018049) (lf 11074084997)) (node (lf 102814874558611) (lf 123709085556937) (lf 3539321) (lf 102814874558611)) (node (lf 102816082649251) (lf 12913153249393488019486) (lf 1753174) (lf 102816082649251)) (node (lf 12953526455) (lf 7449698347) (lf 936849886690279432) (lf 12953526455))) (node (node (lf 1216014783430770704) (lf 57729259987013) (lf 3359011) (lf 1216014783430770704)) (node (lf 1826975) (lf 186923151409172) (lf 94568469331996) (lf 1826975)) (node (lf 12819243183) (lf 843875) (lf 8412634126500250615852) (lf 12819243183)) (node (lf 4094124061) (lf 909415) (lf 7674755338759085572108) (lf 4094124061))) (node (node (lf 11879456905) (lf 8560226109437932765320) (lf 3375445) (lf 11879456905)) (node (lf 1008911880251736208) (lf 16711868617) (lf 105563585773596) (lf 1008911880251736208)) (node (lf 3691405347) (lf 130307766132901) (lf 123157785346106) (lf 3691405347)) (node (lf 860289795624386718) (lf 8121147495) (lf 1044942878038360132) (lf 860289795624386718))) (node (node (lf 10537312403) (lf 8707800064226900869260) (lf 3457383) (lf 10537312403)) (node (lf 11611185315) (lf 794717) (lf 1490998) (lf 11611185315)) (node (lf 101167016476820) (lf 9076870068535266394278) (lf 126457528238156) (lf 101167016476820)) (node (lf 14161584323) (lf 25233924214) (lf 14161584323) (lf 14161584323)))) (node (node (node (lf 11074183301) (lf 1630279) (lf 3449251) (lf 11074183301)) (node (lf 12550627475) (lf 1008921229322190992) (lf 3391869) (lf 12550627475)) (node (lf 26941055082509) (lf 14967038111) (lf 1867876) (lf 26941055082509)) (node (lf 136352328261814) (lf 1630363544824922154) (lf 7674728314962298044424) (lf 136352328261814))) (node (node (lf 1433759) (lf 57729259986953) (lf 3522871) (lf 1433759)) (node (lf 14966579351) (lf 12618104422856248672278) (lf 123155772080156) (lf 14966579351)) (node (lf 16040452267) (lf 15369789603) (lf 125355869110316) (lf 16040452267)) (node (lf 1564735) (lf 974931) (lf 882806692101259286) (lf 1564735))) (node (node (lf 1543675923) (lf 13758980291) (lf 3490133) (lf 1543675923)) (node (lf 6644097059) (lf 16644751560) (lf 125354795368476) (lf 6644097059)) (node (lf 1466515) (lf 1062977070778040484) (lf 9150548936441364922432) (lf 1466515)) (node (lf 106115691389105) (lf 974935) (lf 1044946176573243466) (lf 106115691389105))) (node (node (lf 5838921751) (lf 6376005711) (lf 3457387) (lf 5838921751)) (node (lf 15369347237) (lf 6241755165) (lf 1523770) (lf 15369347237)) (node (lf 34638307581975) (lf 66527500755045) (lf 125359358771296) (lf 34638307581975)) (node (lf 15235375299) (lf 1153058410315186360) (lf 15235375299) (lf 15235375299))))))
set_option maxRecDepth 524288 in
private def p12740 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17ec1fb45e58bca090c12285ea8bcb179412385e6846f08ec11b46f5822217b2370c42109211a7621284908b3f026c37040df87e61a7424540dd81be03741e34237846e167a379c33507460d2a378c33b06bd1bbe1ca839306760d8a376c2390ba91bae1d8803104f9096e0f9825a8dd317442ca432585ee0c922dfc243011a16fa2e8c23d048617420cdc3e903361b22373c3af08191b961d780ff0d1f1a3c0b946e386760de2313c62703b51b860b081ac8dbf010401e80d88dbb03bc08346db855607fc1e946d98892124236bc3ef07a51b561038349866a0d22369c2a905d60874168469785ee1a5a362c33b0d891b461068213001d1b3e0e286aa8d9b0e4436446cb87ca1b2620b83fe8d8f0bf403a869a8d8b0e241ae44b185ee12c2361c35f079e05ca258c15509611b060da86228963071c25846bf88be0ad235ec2fb0d6909e618582788d77113c24684908d6b19ac20e4645866a0d2a247c41d091e19d2311c6450aa10f8e1f18622896306d435a4423879e05e20c0c3db0301107e20f84b0830306041fb8423092d18ae315841c8d1b1a3415a46b9827603ac08446b7826a10fa35ac3a70222121431f81a081e303c407983d28d670f4c07981b08d6302ec0d480a087bb0f7420846af816a0112356c60307e51aae0dc81da8d530aa433d447d8aa206e4322445b88b611f2353c3410d4b0fb41e9421d850e0872351c39b037e04340d546a1839205840d5469f838e15442fd84128d3b17e4207469b854e0ada34bc2a70d2d1a6619284b588d612d234bc643056e116c2584695882e1032349c2a905d91a4603180a083ab04f40ea41a58366069210ec1fb0461085e10b800704391a3e1e783628d1b117c24f468b882a1032344c45908e20d241e082b4834b070c0d2468781fe05e2342c15b02f11a0e1f782d08d030fbc0c84437886e11fc1ce467f861a0bb233ec3050cf7026c1764679867e003a33bc45f092a0fda33ac3d507ed11a6233846908b2123c15b83bf07ed19ce19f833d001d19c615a820304fa0a3c19344498892076a337c15b035519b6247847c8cd7123c1fb45ab866a0e7206bc4190819012e00e80348093016c06b40478096011c02485aa8cd301a43304667817201a4050427b876209ea2f9c03d00760ef22f8c2a906020c6417544ad80c602c405280a0853b040c0ae8174829f053c021829c8953095424044a783ee08620f4c1e9081912960ac8172894701740a8432d8272053a06bc32d01ad04de09b8150839b073402244a180f601940b941d383ee086a01cc03b0072074a24ec49d010911ee05e847a880f1134203449d80d605d224dc3ad0c0d120e203844d03b507de0fc81f707a512061fe839288db17cc2f8444f89421272219c4a108651136227844c8863113c218446b88da11aa22fc46d08bd114e2368452886b11b421a447f890611fa23bc48308ed11ce2418472878f12b41e340e1895a038223cc4ad08f1119624084648003126c00044078952101a24fc4a7080d127624f8406890b12742034437894a101a20ec4a3080d0f1e24283c681c310dc0704001883a0002059c0b308f5199620d840c8cc707ac20683ad020517fe20c85fe8cc302cc042465f8762049a32ec00b0461196e15482f08857016409a814e809f038c0814037885600da009c013009d183600b860c8cb3139c0e184e488ab114424d84548caf0edc2904655807a010c0a7428d851a194e0a183bc8ca30a2c1de464f80a20112326c0390c9700fc0a744878942121c1e342c9808200fc1de40bf817e0b24043464981760652221c4a1088510b60cb81908243014c090842c8893123c2244647826a041a1fac3f50c8b101c24684a1093d1086210845e8c7304d431c44ab85460c92248c3d507e911060d18441095a12aa247c491091d116625084588c870f7c1878412834705540e381a28933014424c44298852075a320c145077910a602083bc809f013c0134081806e10a4040463f895a1102244c04103ad109e00a80288293109c0a4442d803600ca214c42d091210a224cc0a70c7d11ee03080848873128423d4427806e10e424c84268c7f0064019463d8076075a31dc1410c73038c0834637828210fe07181088847108c21f40ef81da03bc1e944218842125231ac2f9064912ae22281da884b122c21284ab0c670f54209443d887a1102318c15902e918be23584210896076a316c60f001d18ae22d82b68c530f842094627888a10ee256843a8c4b0c0c206462380fe060222dc49108b510be210842e887b12b4245441f883e10f40c04463895a118a0d7c1ad035e059c08c46218012002c1a2461f87c601fc15f461d82760462151c48f092211a214dc29b007a0a8a30dc2a705691866001800b0431039e07380e50361185e0d681b101ca185609e81188c2700f402080d280530154014461182b605ca307c0e701d20f4a306c055004d0ca6030807a81b70c1c13e40d581b600e406a40d1816e0344069841906521032305c2ab055a0f440b98609820203ec007460786161032302c3f50696180e2468471894211c2300c3b10bff0c1c20645fd882217ee24585f9895a12aa2fbc3d907ed17d60a181068aa30f6c1fb44d789ae06cc0dd84d089af135c0db85508be706ec0de85328be3135c0dc84ca8bdf0e9c07f84f08bdb05540e081b30341) (ReplayFast.packedGroup 6 0xd7a2d5c2ab040105a61f781688a77040429d459582b21a9a0d2c1110349161618c869281570fac380409980ee026405541cb8132072a2c1c2a90dad160608881a0817302e4043457d82b605d20fac1f5001d04f609e811c8ac7064c0c780bd010d11e62b184790e7115e60a081088ae306cc0e181da8ac7056436b455f836a068a2a0c25f04e5025604a82ec8a771824167807702e914de0c9806d80da0f4a23fc23b048e165223cc3ef0e010ff61af83cf067a0cfc0bc83bb80ee003a167c15d02be003a0b1c16307750b1616782c507a50eee0b2800e873b0f542fe438587aa179a156c3ef055a05941e9430b82f605e40ac819e856f03fc0954279806209e20fbc021043205640fb406580ca019c1e9427b861609ea0fec30505d507361fe85d483970ac417641b1839607320a4c30901ad050e086811784b20e72079c3850a1901060ad804081830fb41bb404188f2056c0204097863202da020c04101820ada020c051012e14dc08b804108320c2434b4041813606c402081d503620eec086861501e606b40df861702e6062421082a50286052423f82fb07be15c20a1c3b5076e16142bc837705f60df40a1404180a20c24020831d03fa1aa208bc05106120ecc345409780a2026c30a81b1022e031404b4317833e05ca065c1cf03a2025e02880cb008a097418d86a880a3014418b815b012d0ade04d82a9056d01460ad80508a3b0fac1e983418682181228cc71f001d12be04d81ac80a3014423cc3d501360c140d681b1037e043423c42b78c2e06b421082b7031205ca242c00d020510961ea842488f30fdc246848b087217e42d5863304b20c3417742b7813602dc18f81d4812f025c17b82b688b7026c30b43fb8746146215bc3d5013606b430b81bf02f201c41fb848d091611642fc82b708b618ca04bc15b00a301441fd80970b0211e4060856288f315041d382f70372113c24284af08f20f742c1809b035a06fc321857d05520fac2104407837e18a2028c3fb0a3a0144060c15b0136172c30b81e10c210146060840702b60fec04d83050b9606c430b861500a206fc30880f300e206241e982a90a75101e1d18406886f0aac353440785ee056c1fd809b060a172c30b8051037e1844038818908420aa4203855e81830fec17b815b01360c142e581b10c2e07540df810d02f2030403880b705de09642af853b037210da22dc30d054a19f20a4c15b0c2e06c40bc810d00e2116a098c04d0262052228cc3f30c061912203c1b9080e1aaa232c19f0c210c5e04b8518806f00dc23283168d2f0ecc20643fb8e560fea209c699082506be1ef81ae88b7116c34b440f874e0e8c29f41af8d32103a028c051007e02d40d7447f88fe1a5e19a839a88431acc30a43fb81360fec0b08617033218421fdc09b02b61cd42e5432180e20aea0a1c2090d7d03660a186dc812f026c0ad86170c22036424d809707f6172c0f1841a81b3056c04d86170c2206c430a85cb03c2108406081d501b21c9c01e832088430c1417781fd0842010406c453b8d2e14ea2afc6970abd17f62fe83f68e77117c24a86748e730aac304472b82b606740b98175014a185a0b4c2ab07a5025e0ad83ad0e56025c39b816906ba0d7c10786088e6f01e408081788e6b02d40eac1b103aa06b2399c21306c115ce17d85728e4f0aa41f7872685130a241304731840a186a386c33b0e19177e2ef839a8e5f0cec1b0470d84561c32396c005001a0862395c72b0c2e0d7a352c33b0d4905a619f833d02d11b8637082b88e570f3c19f861482cf059c0d5472982ce06b20b4c167001e025c30a416782ce05a400740518156014406c472782ce0cfc1e946a3874a0e9c29c43dd866e0edc35183dc818300fc06081ae8d8b0eb43624725861e18d2391c08505a11c8617c80a28e3f0fb41a183d28c2b06c430a81ac895712ac1fb471d87d60f4a356c3a30d5a0d221d5c3ab089d1afe1a486bf08e91c4e10486888cf31c4c23a421586ca0d7c10a86788e370fb40c94325861e0c9209fc13f035519b6182866c8a6f0e8c29b4399866e0edc1cc471982c207240d64537874e0e9429b4717854a0ada38ac1c503b51c4e22f82ba868b07fc1a247118562027c176470f840a0aea386c3eb06e907ee0fd828704c11c2e1db83dc8e130f941bd46ff838a1bfa383c6ef06c91c16155800e8b570e8c2d5470387c2071420846718616123424a845908d619c2362c2110d89016e02d82a088b7116c15b4701855a0f4a341c5f90c8519de15680830d0512d633b82ba85470a8c2484425884a0fda192c643096a0c92259c21106c511fe23f84b308211bfe22485508df702c402241518266054237cc48d07e51a7e075813b023910de1d18335086d01561f0869e8057015401546eb87b21bea147c28f0df108de11f82368dab0e8c36a46a9860a1bfa085c0ed021519ee18586ea816f0c143544049816e01220fec261001a07f433d811a8233001400381190086098237fc09b05dd19b604d82ed07a206c2210c03b007a04640068260830710842fb4025804a080c12b410b8306042a2efc66d07ed172e0ad81ac872f177c2f183970b951bf61d283a30ae91bee15382c08df308f42f246f787da0cec1ba461d8412081c28446058686003a06fc3d501bd0eee075861c87730ee402183ba8bf70ea430245e7881e)) (q (ReplayFast.packedGroup 6 0x2521dac15908590be617b85728413006409441d18c1a095a0e7c1cf03a20112034c0690b9507260dd84c282cb0fc409d816507e20724169864c8393146c0b281c907e2193411582f7041205640cb85e90c86168400483d50016000c33b8735061a0f8a104c16503920fc4326822b0a3107260b283ef07e20724326851b098208ac17c807508d218d418683d500fb01d41fb8495055210bc03e82d08393146c28383d502ca12ac18683c3016e13fa0b2c3f1027605941f6820909fe05840e4871900d210b2104c51f0a2e0a9c2ca8165019a13040db83a30e5105961f8851f0b2a193428385170bee123422c837d03060824260851506120a5c0b283c309fe0ed40c2859e876b0fb42b381bf084a0e7404d830d076a15ac17641658a2e0a9c0ac83ed02e618c403880790e860ae4101867b009e05922cac51b0717145c187838a8adb13fc0e384f08ad70f341bb407d80fa023a2b3c161035a01a40ca45198c8605641be80790e860f0408285e6855f0abc28c455b80c2064a26cc5e704520ef20b2c1650ac50f8e0df8412878b06ec12c43c18b2a1c721d5c2ab0a390d2e031807a84db02d431e80d284d30c0406b41c7836a0eaa0d1c56d0c9a068c134856b0922123426c83a304b1068e3268553060a09a42b5854307aa12440e3848d0d3a110c18681a301260f04176426984d215b432685530ad612441ea81b50366101420182810a86071c34e830d0ab614d42b38701076210641a5856884d3154c0db84d884cb187c1e283e284c703640ba41c1838209a413282630b5909a62e9826d0b5d07062d885dd04d217520aac1c10c4e055214ec16b05391a2600481788cd70f64335408b830e022a1e0c2a5066a121a1a5c0310606123433884710d120a941e0820305d60d2c33d825d01ea096c09543bf8d1a0efc35a428185021be236cc15302e51b5e1d8803102511b2e1ed83f48cdb01c431841158e560452317c62f064d0456336867d022a0aba1ddc0790775054602c81508183041406046c380c2021a035c06b010d17ae18680548b4b03fc1d786c2881b0eb42ff41e383c61032257c07b02f10de601883b1025508ee0ad84ae847308ec2d382390bd503661e783cb07a20de406c86d6853b008c14e428f8086075a11dc28f0476169233fc33f01c60d7a326c52301e703cc28f42b187a60abe15882af001d175e1d880da834f09c4025406f8176069c0374541840a175a042c64d01091156105854084b7017415041f384b611540f94441838211022dbc1c30db1127e08486b9026a0492241c2f909050ea60e18424863f02c413b426f812619fa133c26704d609bc2db406d87960f44036428187520c7a11dc23b093d01061a3804084b70a0412d45378762189218dc301063505960b285368a830c0c2a0462d803e18b230ec6e90bb10a8e15186348a271c04028438b87b212aa1bac38b0d950a3619d86e3051a0dd20aac15507c50c861018320863f0bec389418385fa01d40c1869a812b0c7c04a414181fe0c2a08ec1910326050408e44cf8332129223cc15908f1121e0aa8486878719d438a8496822f0f0c08b44c584220dfa261c4cf098a06cc26144cf837206d426742058c3a08142894009800a002403d450b8012003439682150435081630e82050a151d0e03c807706811d0601081d28e0b0c0c13e459580ce1c1228cc1590b2a146239fc67301fe1c8201ac01900691cf615882af0c110e0616783d280530e0428f40038012000c0814017802e00a2395c0790e5511260e084488e730b3c0bc442388460d82399c33b07121cca240c4810bd11cd60ac81730d0203f4041800e8c570efc17e862a8e6308ac371442b82b2065c0f7842b031d1cae07e86848e530bf403a862a81b70a5c06d4727807e0422390c3af06c506060e3815500fe06020d0c11102aa071c0da81a08abf157c0e380930cfe10921f2c3eb07ca0b72104c2a704120bec15a4279876209e2357c1450d5d1c7e02884fe823b03bc08440f1835a0472036c0f1023901ae035806c8d7b0cac16845ed81c612922d0c1730c620b2e00f807a81430b2c16183d2812b0c1404a409d813a172a037c06f0141127e11e82350b4110d61ec86bc8147127c21a80a2887b154421e85ec8e2b11342b847018762181a36bc3cb079e0dd22f2c37d047e179210ac3ad04291afe1d6835c82cf1afc08a81668d7f003c04f87288637097418d82ea8d67014c01a4113822606aa355c09b0e3111261ed84488d530fb40ca40ed828218ec08380ed02e506361e9837b01de05040c681068d4f0ebc07f86f08d330ebc1af437f875a0d9212cc2fd089d04ee291851f06fe1482075c25905d502e6075813b020d01a603480b8890305640cb801f02e902f6129848081130184044408b817a022a34bc2fd0d691a2e03a82ba85e31cec15d4289879a0bb417881ff051119160dd87148c87065c3184629836e113a2f4c1970949107e1d2851484430f8420f8628816302c405041f3850207cc11041e583ca103211cc2390bd112ae17b84aa8b0b06ec3904099860a026213dc03104f50d261d1834884ef0c042c241cb860a072a07cc3af01f109d613b840b04e918ce0a6814b00891866010861900f5181617d87308433008410c444988920fca301c12b0252052c08e45fd879e0f240c845e787da0de207cc33f01f2) (q (ReplayFast.packedGroup 6 0x101a0dbc3eb0456004c27f81b7055a130208ac051047604540df830d04c908960cf831702ea03dc11242ad8bd6025214fc71707a50a36153848709190a1602880ee844b1d0c1e040bf80a202fa075c22501d61342112c1b7037a14aa0b2c0fb0451036611285f50e19026604d81d481230c6404a4031851a0aea012c28500d6004c1be83f102ca04ec12b83db004a146c17b855101221ad41d0840f006219c415282a70a2e0fac115809901b20f4c28e874301fa05e2012c06b004a0b4c28b409184ae0f6c37e829e804b095c03582850aa21254217848b08c6123422c83db07e204ec009837d054e01fc160821f01b20ab414b80cd033e05d403882b9004a0242156c6fd086a145214fc6b5052b0bec28a428d85720bec153856e82cb095c1ed828d02ca0b8435a416584ae0f6c142806b00260df41f8828d0d6a0bec28a82110d7e13141d6833d0bfe0592142c4c107aa0a1434b828d80d60df420f82c901fe1312142c3d509820bf435a82738746147a12ec37d02cd089e080873282cf036411382ce805f0c0c1d8827d04e600bc016825d0362059a12bc01309ed044e089804484a3098417940bf817e0f8a0fec3d703f9072e0e584c9037213520e5c1bb037a14c205dc00d0016001c08184ae80df01bc05d869102e9025604a82a903961c8a126c17302f601e41674241877605e211fc3bb059e05d211bc17302ea000c165422982ba1a22112c3eb0e6101ae035828283fb0f641ed854683a3179411b859d0482168a079c47f0b2e08fc2ec406b86fa03cc353806a82cb067c29d406b81e6004c1be81d102ca07f407d850709e213dc035847d09fe0bf40ad8615013613020fec16506fa03cc0e880130e5e1bc410183ad0e5a07f411482fb0a7215142ae806b044a1552114c3bf01de1a1403882f0844b026c0ad861483fb11b400a83be81df00cc077853282cb059406682e102ca01441be80f303a2004c0fbc4f109ee1b0427f416581e6059417e82f7002a103426e416586fa03cc0b281d1874217bc378416582ca062e26081bd09e1061629281bd09990596009862309ed046602885610a9214f4035855682170e9c29a401585fa0052084c2fd05ee12fa075c1b5096d02fe0d981b90a5101ae088843c80cb083c35f40538252049c029803480af1ae41c1404b80ca01ea019c1b903661392013c3a50aed004e013803307aa059400983af075a0e8432b852100ae0cdc08685de8027009c1ea801302ca012c1ea865701fe0c0439e83f7091a10e429082c9070a0e6418680ea80970a0c0b2837d098a0d942f4841f0426141c1fe83f7091a0f142604033804e0a0c1698012804f05640b2801307e2012c01986a507da0df401381050e7a0cec39982b080af13c428b851505f619ac20e81b9036a141c35084fe80970df419d81f708f20b7a019c3ed06fa08ac0e886f70dc60a54329402786760fb43718377045201aa00ac2fb0979004e009860d0065004e12680330506059400a82130bd2004c013805706fa0a0c26282e1009602fc07cc3af056d02fe0df8119021100560b2837d049a0a0c26282e100660d841b283cd079e0f2419e833f075e108c2f483bb002a01ec0318421021500ce05f8033049a0fc416e816501f205641f78195010611a205fc24d017e03e60df804a817f05941268283017e084c01985e906fa131417080f90232042402541198d0a172c028834a81f305641be83af01f21a64343835d079201840ca41098d46196424781b901df06d427c40bf82ca093414180330bd205641be84c505c20d841b28423079a0f2419e833f08160ebc1dd810b0842012c03181bf0ce619bc0ca8119017e0baa025c657073900ce126828302ca0fc402580e300660d4c36882ad05b900ce077824d0316059435c804b01c6042401d857904a20b8414183f106fa095c07f8101032e19bc16e841b044a0b0c163838106a200cc0fd81fd02171a8c14640338e0a181c01940ef849a012c0718579050605941f88285049a012c071857904a20a0c1f8837d04ae056416e82cd0d01012e12686b905c20a0c0b2837d098a12940c5810b030a0a7c1018213041a065c33780ef075e03e424f83fd021200ec02540ef86fa0a0c26286a3091e07240bc83bb01de0a9439d82b48707042409a8126853f12940c2824d021605941be828304a21ae417083f104ae0d841b282dd044a0cfc1d083af0356065c0bc83bb051b07242474285842608340b186d105ba020c3404251849a05941f8829f04a210fc14283ad032e106c3124251849a0a0c0b2837d04a20a3214fc24d0506059414f8211050a17b4084429f849a0a0c0b283f106fa0a3407181090076010c14f83ad0d7e10b41c1808305b90e0e0b2833d0c110b8617b851a85930e9c278428d898a0d8419f8109050b00ec021829e850714341c1852080d70fb4164864100d61aa2126c165049a0a0c2ca81d186760fb41be822b0dc604140e886d1051a19da0e8c1d106c10a0e1f8828305c107060e085088507059419d81590b0507de19d83ed06be1cbc2f483ad03ee0c2a126c37d02ca0a0c1f882e30d8a0a7c2f9824d0ded0a0e14182850ded12ae03181ac86bb0df4368867306b910b61e783c9085911a6304833d08f110b60c981910cfe15e2212c62100c90f8e29781b50a9d072626181c9036e06f429340958552) (ReplayFast.packedGroup 6 0xcec0a081790d0a0f440af801d0236078406780c70cc21af41b78373045e051a0a0c0bb033a0e4c19d808f07d605b415483d28177091c04780bb023f05e4342815f063d02ee123819d0832095c30080bb0662126432683950a1a050413181a104ca090c2e3811f0b9909962e4811f0b9d098e2c68591023e161a12bc247042e0cc412b425d895a09da12bc19d072a023c0fdc5f103f608ea0a3c1470089095628d82910a29091e0ce82e2811f023c06682da820f034c083410b8216091628484e90a1e12ec17f81bd0d7508f62e282430b8505fe2c5817f0b1d08ee0e8850c831b18dc35b81ee8117105c384818d0c8e07ba034c08b00d1068e0e881a28437008402541fd83fa0cdc27740bb82da008405d821a83fb13cc27584e509c607f414683f2828313b40a084b68473184c37d870504a108d600f860f07a618b419e810284570d64111422583fa0fd2111c4850435085631c863b03dd007639083af003a035a0d3c3f105bd01b60ad86850c2a00841a5403b80e205b414f401d8c06007413881a70d66129c01d806c81a700ec01f80d2841f03ac1fa420180b2192c0694145828a10a20e8c1d1047107d6010802302f506860d08243048e16d20d0c5b9048a16ca0a7c26d03dd017602e814e81e703cc0d0419f8c3a067c3768596838f0db40c641a18b32178411e85da811f023c16f414185fa01d40a0408f811e145a0a0c2070cf21b52047c4c102821b1c03a84610862023c03f84f6833f174411a8592830b150c2a984b10a69060e021848882af05cc0ba801f0651054614782a082871b9407f80d981b205ea0a0c19d0c8605641f4813b033600240338061076a064c1e9811986da15e208ac62b07e9043e1db854c81cf0cd435681830de5037601d80f081ab18d41378584817f0eb4377837e81130fc4232403389ee141c019800107b60fcc24b844d0d9e13c2019c08900660fc4048c19f01fe050406c86e48113141c00083db07e61234221808907e213c437a810f09fd02261f88033011200041ed83f3091a11640cf80ff02821b9408a817300e2080c10783cb012200c2044c0bf006602241428118817f00cc00083db011201440d0850309ce13e40da814281130fc40cf86e5022a0834171407386f2054436b403380e600cc282815709bd01ce000803307e2067c1ed83f3091a11c437980f50c220e8c26b86cb0db201ca019c0d5017e00cc00083db07e6123422c83f1033e037404483c30ab102260cf846502b615f403b8079012e026c2bd80890c2e039c03f85c103ea09541ca40dd8dfa15d417d86b5036615642be80710d36025c2bd40d5800202fc1ed83f3091a11c437980f507e2067c232817302a60e8c1ed83f3091a10e403986b501de0614111407387b60fcc039848a817f141400083db07e6123423886f301ea0fc40cf846502e6054c1f9848d08e20d2410186f301ea0cd41d184390916080427c80dd00e6071a019c0d5042a0fc400083db07e61234238848b044a103c02880bf00661bcc36580f5062e054c039422587b6147c1f9848d087211c41f883a30de6061407a82f908ca1ad4111c1b3050213ea10ac00107b60fcc246843908e20fc428285030de603d4232820109f20bdc0c281c7838e139a05cc63b017219ba05fc00100a202fc22484fc83eb19ec0fa827880db01b40934201850214020f9c1c30e1507c600c834a836f109403d41a1874e14ca08cc05107b6000408c8143074e11242954185874606120c0c3af06be0f3c0c0418587f60cd4356818381ea080c06e41818e6e0ff20b2c1f306d1055e0dd86fe82ab06cc0aa406580ca0852060c3430181019619e8064814706ec051414385ee0fd209dc1590b410016002850a822b14ec12640dd8dae050c13d40d98042128204ac09509a606f42964095837206ec263402587d60f3c01282ce812317c40fd809080fb0f3c1e583d1040219441bd4073866a1ab415983c680d714f42a481a10aad0096116837a80230aa428e4001804a01f400083af06fa03fc1af8365079e080c343807104ae0f6c04a4001804a100c00084f1036a095c1ed84ff02b60fdc246848b087217e41ee85208003045400080cd02ae0006009806b00fa089c12e8367004a061407580d905a6059430a8551091a122c22c809f00f6003c34281f101ea000409d84ca8003118c1ed8025080a01ac11981bd09b60374153807f0c360afc0088073062a1bac000822282af004c035807d044e0974012840506fa01440ab8551091a11640c080fb0e5e0c840bc418180d601f4009822704ba0cec1f282b082af13d40da84e281b3004c035807d06fa0fc40b280d905b904ee36384ea822b01f4009837d07e2067c2d283f10026009423680ef021f056c22d8464812b101425a407d80fa025403580cd09820b4c0c1851681c31164363409587e20094009813b04ae0f54202837d033e0fdc246848b08b2118c04a851700fe1a6c3758071043e098a04ac013004a0fc40358507037613040dc813b04ae06dc04a80410a7d037634d84da812b1cac0ad822480031144000810f0672055c06e80e080fb095c1f8813b0a36154424584950876118c235807d0a2e060427f8725022a130203ec51b0aa21254235848b0bf2004c1ed802500d608ac1f581b700fa0254260407d87d608ac31a830d00f9025604a823b061a)))) (q (q (ReplayFast.packedGroup 6 0x5642c182de800b01642f4815907e2000400280230d0a0024036861506960064248848d091610e42fc808501160204227408b802a04241d680da810b0e84351830301b61992002c0590bd20fc4000800500461a1403880bf010a0fc4248848d08b20f5400a824507ea1c3c04a408587421c1a002c3f107260014036802380b217a400081c909221234164844f0046096425c408187ba072a02cc05902b618443428089000e08a4040861506961ccc00c8085075a131418184a904f9021600086a3002a062c35d4081845201b202cc00100b200cc20680eb021201f616486ba8097089c025817880df0c0417640598d460f540008015041d014e1d7800900b2014c02fc13d026603c202cc00901f2016401a813d01b901761d6833b04360d8a02cc127024a0ebc00c81b6808f0eb4023835e809b06ec241404789660e4a022c2f909fe000411281b503f9010e0d98440806f155c15184d08057089c1c48166804b004c35d4023891617e417e84d103e6138200dc0430c8204fa006c66908f606b2005c24f05a1001e0158047019a001c0ac808f008e006c2f4800b01fe009421b839103360b8a005c047000e190c04783ef0bd2002c1718417033610ac1ab80a903c9002e003848102b2023c1f780470036190c03b85e9046a013c1e682c50325001e02380cd008e006c011800701fe0ebc0bd82e301521a52003c047011e0b8c01184170e02085c00d805907ce0094006800b000e0aac1c88341045a022c2d5828b01860324357863303dd009612680f701fa08fa011c023008e006c04782e300b200dc023801b00460b8c20b849b011e0a6c02c80a9014a1a541aa850d004a067a01bc17b06ae0c1434a4025858e1a4a011c04700a2006c0478037008e006c012817500f201dc0b98023011e0e5420b83e703de074c06180c90152029c0a88695009a18b41c8821505860514022404d8db609d41d940258036023c012803780b20b8a012c15d02b60f3c1e583d10046011c00d808f06fa0e541c8841703de030c064803701da060c35780250116001c0fa821f049a03d4040805d081e081c03e4023804618e4023801b011e01340ba807700f2040c07482e300b202841c8806f008901661f386c8809b0f2c00d804d0d920b8a026c0230c720f2c1e7815b02de016414e804d043e03d4023801b011e0df41ca82cd060a1a5402f8081830a15a202fc3a100be01f402ec53f00ba15fa03ec34d08de11d431f845308be0924125806b05ee16fc15d405f840e017c29f805d80ba152a026c047003601341ca83910e1201be064832c809b1b240d140238036011c0b983cb07a205ec03c808f05c61b24011804d0721017e103857e80bb12c42ac4047808e106400d808f05aa017c02e860101fe0e54326807c80bb011c20c801b011e01740f780810afa01ba040c04700be023c00f807b00c609da02ec05d003605d40af857d008e0c7c047405d8caa017c00f816f008e006c0478237081a047c02e861905aa0e4c11d865d00f501f610b854080df01bc13b405f8036011c047861104ba05ea023c01b011e0b8c1f386c9008e190c24081590012012c0ab85fd0232064a023c01b011e0b8c1f386c900fa050c02381f504560362023c01b05c6105c03e808f0286182c02383ad07ce1b24347834f00be0f4a03ec01b05c6023c03e83e70d9901f600d808f05c6105c023853707ce1b241c38417046e017e0ad8201029d016632a825a808f006c04780470bd2190c240815907de0b8c20b819b0096055c0c9836d0319011e00d808f05c60f9c364804705860b1c02f805907220874080834f00960f4c2be815f01620bca02cc08f082e0b1c16183e70d920a6c1c3801d045a085c0ad80d304da07bc090820100b2048c11c405f811e006c1f386c902f61284003861304620e1c047801b07ce0364364850d0536081412a81cc808f0b8c20b801b0536020402381ef0c26034c05a864f03ae15f400f861900f6002c02f4047882e085404783e70d92011c0a1814b029a048c07e821707220aa403e80d105a101f60ab807d059d011e04783e70d92011c1c881010c160d3c1ab835907a61a540af82cf0b560b9404282d0808f105c10a83e70d920e1c11b83cf008e0dea040c01b053605ec25080d9000e0064309805f84c2067c0e0404d804a011e09c8655077901161f5834106f500de059849c8037006c0ce80cd05c5006e0f3801a804704d436e401d86d6028200dc0ab033a035c0f580ab003a065c047801b01c602e4083860100060c7a00dc19d0c9a07ac0f080bb015600740b8816b032e023c15e82e306460c1c06780c70c020cac198850d00061984026805f0046006c0e8814104ea011c1438045025a02342de85bb015e09fc01b405f8446198c0e880e9014101362cd85910b12169c2c5817f0b5204bc02680ad00be09fc04040d7881a0b8a055c01d023603fc07d81010176091c047816b033a02ac198832f01ae0d6c1a8810b0142074208dc08f048e085c05d81fb0662091a05dc01d023603ec080808f02d602ea0a0c23d0b1502ee05580ba823f03ec055c33b0155046e0ce8394815702ac1d5800e8217143c141810a817706741c9401d848e02ec2068247011e047c05d801d048e065c047861906ca1cbc1b0840b07920cac05986d2803b02ec123819d032e023c114839307d6) (ReplayFast.packedGroup 6 0x10401b851e806b06e41d481c30222069418685810126045c177402f802600c428384f1037201f2012c0310a0e004427881b90a2a1a8c17d8199004a148a008c1990a4600bc0cc85230026147c008851f0332148c00983d50cea1234238843904e6039a018c0cd001a0b64003400d8a46000626080750cea123423880010a3e003400982730de60f1407a85e90a0d000626082fd005e00040c582c90229008601081c503b205f4018851700fe00d40aa84ff00720c3418e822102a6026201cc03502fa076433e809b07a203140ea40358062145c260864500670384223403183b205f416a80330a4500860e283e10a360b8419284130a2e0c341548031006a130403a804d03761914345862f088e112c135843308d6008428a4035860a02dc349803509fd00c60e283e108260c4c188845708c211642fc844d08ce1c0c0ee86cf02620c9a016c0310a2e00e4003865705b200b428d403d8026124201dc657007500de1d6803700a2052401980cb0b3d00ee1dc85e2807306741ba8006806f0ebc07f804506c608440038072806b024c021400383320fa4003803106ea000a018c2d7000d00be07f8004805b0c3c17b81ae804f0cc4013402980521482013c6df00b5002e318801f01f611e41e6833d0015003e1c6819a80170fbc0b1800b001d008e1f4841507fd000e0ac80030c62008c07b84a480070564013800902ee000c015c5630c6e10fc0c8803f010d009e0ac84a50c6201e403b804f0ac500260048023804615e42ad8562804706440c787270d85008618180d480370fb40ac813b02ae019c38d819106e20dcc0e34019827a1a7c0c74015800200440068015000e1c040f581ed06f203dc07e823f0416097c13d4015801a0334006805109221234221806b05ee15b2006c0330002003400a83d50d5a080c1d884c10032124424683a304d2042431484fe8033001c1d8801902b6001c149829903620274089401988aa00ba00ac4f109820d1c2078491091a06f412c400d8a2a000400680f507aa0cd42fd400d80020034008c3d505021452006c0050a3d002e041811c800b00140058181008a1c840068253000d0036002803302b2002c39b80450e420604039800d07120fb4253400d800a002c01984a5008a1c8405e8180801700141d780110dca1c841e781790036005400c8303000a0ebc00886e50e420f3c0bc833d0036005400c82f50002124424684590bd201c41f883650dde0f241e6869b001606fc0ef869d0256049c1868035035200f4128400b801a06b4173800b0a2d00660f481e3025607c40d64015800a005400c83f1083614da00cc005002200541f88721079e05e4048801b075e0d9437783cd0bae0064016873f09560c6c0e74015800a004437280010922124c23b848d087211641ea83f10e420cec00a833f079e05e4048801b00e20ebc1b286ef0466015c1e48333079a008420d86e70046024c1a5806305d2006407c81290266128c08686b1032a01a415e82bb00560edc013856501461382015c39b073e009c133816480470fc40d681bf030e1a74186800b05b9008600280110dca00041f887210676006c19f83cf02f20ebc02b83650dde0f241e68021037e1a74186806f0696018c3588208804306541698068803700041f8800500220ebc1b28721079a0f2419d86ef079e05e419f801b0c06006439f834b00a610342f4806100460c3400580208047037c01b8055021d00861f8800500221c841e783c906760cfc0bc801b075e180c00c834b00a6103416e401b875e015c0bc80910042014c00d819500c201ec00c80f900be04a2010c6670c921a42008c0010406004400382130422083439c8071002a008a008c3f1040600041858071004200440ad807b069606b40df8491091a116434e830d05760bd438840238922123422c82ba80230fc4002830b00420ebc00883cf07920cec339833f00c2018c019805700a6065400dc039027a04dc32f401187e2001434c801107120c2c048861907da0172008c0050d320fc41298392800b00141f880010022056c3088685008a006c1b08363075a00ac1c48007062e12442468459052a008a015c0050022011400d8363075a0e840008051019a1844342815b07e20c5c248848d0916116421c85f900460bec1ee8576804700ec0c4859e80370044002802300a20114342807702b600ac1c486d100360334044401b8182041400d84d880570fc4008802304061a14038815b0002001c015831680230004018833b0022056425283ed02f2011c1b183ad0922123422c82950075011e101801102b205e40388031000200ae37082a50d49004601880110e5e00cc1c48006802300c400280010066001c015817900e201dc01586c5044e080c248848d08b20ae415d82a705f60044288403187e2001400080310bd2012c022804680970a5435180ef0d7500c600283f1008a011c0184045879e0cf419f8240806300140198007008a0b4c01840458d460be40fb403187e21a8c01980cd0089008e02c82110406012c0ac817900e20004248848d08b2008c169803080b3012c002815902f201dc1f8839300ca0fc4025815902f208640fc816905bd012e0028033000e084c10682cf02f2000400383d507e6123422c80710422080c066802385f20aea002c005067601641f681590096016400283f10676)) (q (ReplayFast.packedGroup 4 0x2428d8005098206ec00681db0d061112006c0010a460fa40cc8159037e063c00681c309fd00360ac81ab0b9615f430880e50d72027c00f82ae800b0af4000852307d206640ac84a50c6201e403b85630056038c15740018012146c1c583f1001a0004283801109ee005428f82a9000a03fc33a848d088613c400483050abe1c7a008c0010a0e0fc40ac819707de17a43218013090201dc15486ab0b0611a428e860f071e0ee41a28019072d00061f8800903b2106c01084f702b200041e184ff0a26160c182809b0511002601280310a0e0044260800d00120b5427f8517006615c2004c16100220fa40cc863105aa008c00d8008802300d422b85f908ba11cc0178523002200c4283802109ee0b6428682d50a2e0f7c011837d006e13fc2cf81bf0822195c36a83870a3d00de01a8461089a00c42b88506806b00bc29180110062141c01084f705b2143416a8517054e105433682b90c0a081c28a849b0a3d00be0188507004213dc009802f034e025c27f81b30b6d00be01885070022008427b866d007a123421c84590886004c18482d30a2e0a9c0178515052e1a6c3708401040619ec01a84f0805f0bec336869a80230044012c4f7006200842834011804a004427883090062141c0cc8523007a12342218439005e100401ac03509fe) (q (ReplayFast.packedGroup 2 0x160008523033218c428380050a2e000429183e90332056400483ff05ae1434006817300160cec23c400d884e0e443a0801d004e067a004c507000a145c000852307d206640ac8409099e007c1fc82d70a1a005c154860f0012018c234851d005200ea004c1590b061a4c32d82c703fe03cc1dd8048800b) (ReplayFast.packedGroup 0 0x42838003004213da000c001005a148a001c0010a460014003800f0005)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12740 : (runProg 5 (evenMask 217) (s12740,get4 s12740 0) p12740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h20 h28 h56 h63 h64 h76 h80 h84 h90 h94 h106 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4177 u20 20) u56 56) u84 84) u120 120)
  have u67 := (R (R (R (R Z4178 u20 20) u56 56) u84 84) u120 120)
  have u5 := (R (R (R (R Z4179 u20 20) u56 56) u84 84) u120 120)
  have u69 := (R (R (R (R Z4180 u20 20) u56 56) u84 84) u120 120)
  have u12 := (R (R (R (R (R Z4765 u20 20) u56 56) u76 76) u84 84) u120 120)
  have u42 := (R (R (R (R (R Z5154 u20 20) u56 56) u84 84) u106 106) u120 120)
  have u53 := (R (R (R (R (R Z5187 u20 20) u56 56) u84 84) u117 117) u120 120)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s12740 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z1706,(R u62 Z3191 62),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z519 u3 3),(R u7 Z1990 7),Z3823,(R Z519 u3 3)⟩,⟨(R u90 Z910 90),(R u126 (R u109 Z2377 109) 126),(R (R Z5116 u20 20) u84 84),(R u90 Z910 90)⟩,⟨(R Z1364 u28 28),Z2669,Z5841,(R Z1364 u28 28)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1787 u3 3),Z3337,(R u65 Z70 65)⟩,⟨(R Z646 u69 69),(R Z2081 u120 120),Z3875,(R Z646 u69 69)⟩,⟨Z1114,(R Z2452 u127 127),(R (R (R (R Z5184 u20 20) u56 56) u84 84) u120 120),Z1114⟩,⟨(R Z1469 u61 61),Z2772,Z6861,(R Z1469 u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z1830,Z3589,(R u71 Z331 71)⟩,⟨(R u71 Z751 71),(R Z2213 u44 44),(R (R (R (R Z4918 u20 20) u56 56) u84 84) u120 120),(R u71 Z751 71)⟩,⟨(R u71 Z1172 71),(R u121 Z2547 121),Z5301,(R u71 Z1172 71)⟩,⟨Z1554,(R u57 Z2945 57),(R Z7255 u28 28),Z1554⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1920 u69 69) u117 117),Z3715,(R u65 Z415 65)⟩,⟨Z833,(R u108 (R Z2293 u76 76) 108),(R (R Z5048 u56 56) u120 120),Z833⟩,⟨(R u121 Z1274 121),(R Z2610 u122 122),(R (R Z5635 u56 56) u120 120),(R u121 Z1274 121)⟩,⟨(R u80 Z1638 80),(R u63 (R u57 Z3031 57) 63),(R Z7761 u28 28),(R u80 Z1638 80)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u42 Z1729 42),(R u126 Z3202 126),(R u65 Z31 65)⟩,⟨(R (R Z543 u67 67) u76 76),(R u71 Z2018 71),Z3854,(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z966 u67 67) u84 84),(R u126 Z2390 126),(R (R Z5127 u20 20) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1374,Z2695,Z6746,Z1374⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),Z1797,Z3385,(R (R Z189 u67 67) u76 76)⟩,⟨(R u80 Z691 80),(R u121 (R u109 Z2121 109) 121),Z3879,(R u80 Z691 80)⟩,⟨(R Z1127 u94 94),(R u80 Z2484 80),Z5229,(R Z1127 u94 94)⟩,⟨Z1487,(R u62 Z2789 62),Z6881,Z1487⟩⟩,⟨⟨(R u7 Z340 7),(R Z1839 u44 44),Z3616,(R u7 Z340 7)⟩,⟨(R u80 Z798 80),(R u108 Z2222 108),Z4932,(R u80 Z798 80)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z2581 u58 58),(R (R Z5491 u56 56) u120 120),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1580,(R u121 Z2955 121),Z7559,Z1580⟩⟩,⟨⟨(R u65 Z424 65),Z1931,Z3760,(R u65 Z424 65)⟩,⟨(R u65 Z847 65),(R u109 Z2330 109),(R (R Z5061 u20 20) u84 84),(R u65 Z847 65)⟩,⟨(R u121 Z1280 121),Z2634,(R (R Z5690 u56 56) u120 120),(R u121 Z1280 121)⟩,⟨Z1650,(R u121 Z3048 121),Z7810,Z1650⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1750,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R u1 Z44 1)⟩,⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z2041,Z3861,(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R u53 Z1032 53),(R u63 Z2409 63),(R (R Z5139 u20 20) u84 84),(R u53 Z1032 53)⟩,⟨Z1390,(R (R Z2715 u84 84) u120 120),Z6837,Z1390⟩⟩,⟨⟨Z293,(R Z1814 u67 67),Z3439,Z293⟩,⟨(R u80 (R u71 Z733 71) 80),(R u121 (R u109 Z2128 109) 121),Z3883,(R u80 (R u71 Z733 71) 80)⟩,⟨(R u7 Z1139 7),(R u108 (R u80 Z2498 80) 108),Z5242,(R u7 Z1139 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R u126 Z2818 126),(R Z6996 u28 28),(R (R Z1498 u94 94) u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R u108 Z1855 108),Z3644,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u80 (R Z805 u76 76) 80),Z2241,(R (R Z4976 u56 56) u120 120),(R u80 (R Z805 u76 76) 80)⟩,⟨(R (R Z1233 u84 84) u120 120),Z2593,(R (R Z5518 u56 56) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z1591,(R u121 Z2963 121),(R Z7741 u28 28),Z1591⟩⟩,⟨⟨Z440,Z1968,Z3776,Z440⟩,⟨(R u65 Z854 65),(R (R u109 Z2346 109) u125 125),(R (R (R (R Z5070 u20 20) u56 56) u84 84) u120 120),(R u65 Z854 65)⟩,⟨(R u90 Z1328 90),Z2646,Z5723,(R u90 Z1328 90)⟩,⟨Z1659,Z3071,Z1659,Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1760 u106 106),(R u126 Z3306 126),(R u65 Z66 65)⟩,⟨(R u109 Z632 109),Z2069,Z3866,(R u109 Z632 109)⟩,⟨(R (R Z1072 u69 69) u117 117),(R u109 Z2428 109),(R (R Z5172 u20 20) u84 84),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u90 Z1424 90),(R (R u53 Z2740 53) u61 61),(R Z6846 u28 28),(R u90 Z1424 90)⟩⟩,⟨⟨(R u71 Z320 71),Z1822,Z3545,(R u71 Z320 71)⟩,⟨(R u71 Z742 71),(R (R (R u42 Z2160 42) u44 44) u58 58),(R (R Z4908 u20 20) u84 84),(R u71 Z742 71)⟩,⟨(R u71 Z1165 71),(R u57 (R u53 Z2525 53) 57),(R (R Z5265 u56 56) u120 120),(R u71 Z1165 71)⟩,⟨(R u62 Z1515 62),(R (R (R Z2872 u117 117) u120 120) u127 127),Z7029,(R u62 Z1515 62)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z1871,Z3708,(R u80 (R u71 Z368 71) 80)⟩,⟨(R u80 (R Z809 u76 76) 80),(R u108 Z2285 108),(R (R Z4999 u56 56) u120 120),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2602,(R (R Z5574 u56 56) u120 120),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z1606,(R u57 Z3021 57),(R Z7749 u28 28),Z1606⟩⟩,⟨⟨(R u90 Z483 90),Z1974,Z3801,(R u90 Z483 90)⟩,⟨Z897,(R u62 Z2364 62),(R (R Z5102 u20 20) u84 84),Z897⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z2663,(R (R Z5750 u56 56) u120 120),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u65 Z1695 65),(R u108 Z3114 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1712,(R u62 Z3192 62),(R u65 Z21 65)⟩,⟨Z535,(R u71 Z2010 71),Z3830,Z535⟩,⟨(R Z913 u84 84),(R u126 (R u109 Z2382 109) 126),(R (R Z5120 u20 20) u84 84),(R Z913 u84 84)⟩,⟨Z1369,Z2674,Z5855,Z1369⟩⟩,⟨⟨(R u65 Z71 65),(R Z1788 u3 3),Z3339,(R u65 Z71 65)⟩,⟨(R Z675 u16 16),(R Z2082 u120 120),Z3876,(R Z675 u16 16)⟩,⟨Z1115,Z2454,(R (R (R (R Z5190 u20 20) u56 56) u84 84) u120 120),Z1115⟩,⟨(R Z1470 u61 61),(R u62 (R u53 Z2777 53) 62),Z6864,(R Z1470 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z1831,Z3591,(R u71 Z332 71)⟩,⟨(R u80 Z787 80),(R u108 Z2217 108),Z4923,(R u80 Z787 80)⟩,⟨(R u71 Z1174 71),(R u121 Z2548 121),(R (R Z5451 u56 56) u120 120),(R u71 Z1174 71)⟩,⟨(R u63 Z1557 63),(R u57 Z2946 57),Z7270,(R u63 Z1557 63)⟩⟩,⟨⟨(R u65 Z418 65),Z1925,Z3716,(R u65 Z418 65)⟩,⟨(R u65 Z840 65),(R u108 (R (R Z2294 u76 76) u106 106) 108),(R (R Z5058 u20 20) u84 84),(R u65 Z840 65)⟩,⟨(R u121 Z1276 121),(R Z2611 u122 122),Z5641,(R u121 Z1276 121)⟩,⟨Z1639,(R u57 Z3034 57),(R Z7768 u28 28),Z1639⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1739,(R u126 Z3207 126),(R u65 Z32 65)⟩,⟨(R (R Z544 u67 67) u76 76),(R u71 Z2019 71),Z3858,(R (R Z544 u67 67) u76 76)⟩,⟨(R (R Z967 u67 67) u84 84),(R u126 Z2394 126),(R (R Z5132 u20 20) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1376,Z2700,Z6762,Z1376⟩⟩,⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z1799,Z3386,(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R Z703 u94 94),(R u121 Z2123 121),Z3880,(R Z703 u94 94)⟩,⟨(R Z1128 u94 94),(R u108 (R u80 Z2487 80) 108),(R (R Z5232 u56 56) u120 120),(R Z1128 u94 94)⟩,⟨(R (R Z1495 u94 94) u125 125),(R u62 Z2790 62),Z6987,(R (R Z1495 u94 94) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1842 u44 44),Z3618,(R u7 Z341 7)⟩,⟨(R u80 Z799 80),(R u108 Z2223 108),(R (R Z4934 u56 56) u120 120),(R u80 Z799 80)⟩,⟨Z1210,(R Z2582 u58 58),(R (R Z5496 u56 56) u120 120),Z1210⟩,⟨Z1581,(R u121 Z2957 121),(R Z7650 u28 28),Z1581⟩⟩,⟨⟨(R u65 Z427 65),Z1936,Z3762,(R u65 Z427 65)⟩,⟨(R u65 Z849 65),(R (R u109 Z2342 109) u125 125),(R (R Z5064 u20 20) u84 84),(R u65 Z849 65)⟩,⟨(R u90 Z1316 90),Z2642,(R (R Z5695 u56 56) u120 120),(R u90 Z1316 90)⟩,⟨(R u80 Z1651 80),(R u121 Z3058 121),Z7825,(R u80 Z1651 80)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1754,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R u65 Z62 65)⟩,⟨Z599,Z2057,Z3862,Z599⟩,⟨Z1051,(R u63 Z2411 63),(R (R Z5142 u20 20) u84 84),Z1051⟩,⟨Z1391,(R (R Z2717 u84 84) u120 120),(R Z6840 u28 28),Z1391⟩⟩,⟨⟨(R Z294 u69 69),Z1818,Z3452,(R Z294 u69 69)⟩,⟨(R u80 (R u71 Z736 71) 80),(R u42 Z2141 42),Z3884,(R u80 (R u71 Z736 71) 80)⟩,⟨(R u71 Z1158 71),Z2507,(R (R Z5244 u56 56) u120 120),(R u71 Z1158 71)⟩,⟨(R u62 Z1504 62),(R (R Z2821 u117 117) u120 120),Z7011,(R u62 Z1504 62)⟩⟩,⟨⟨(R u71 Z363 71),(R u108 Z1858 108),Z3658,(R u71 Z363 71)⟩,⟨(R u80 (R Z806 u76 76) 80),(R u108 Z2273 108),Z4980,(R u80 (R Z806 u76 76) 80)⟩,⟨Z1235,Z2596,(R (R Z5529 u56 56) u120 120),Z1235⟩,⟨(R Z1603 u127 127),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7742 u28 28),(R Z1603 u127 127)⟩⟩,⟨⟨(R u42 (R u12 Z444 12) 42),Z1971,Z3780,(R u42 (R u12 Z444 12) 42)⟩,⟨(R u65 Z856 65),(R (R u109 Z2347 109) u125 125),(R (R Z5071 u20 20) u84 84),(R u65 Z856 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z2649,(R (R Z5735 u56 56) u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u1 Z1672 1),(R (R (R Z3092 u44 44) u58 58) u64 64),(R u1 Z1672 1),(R u1 Z1672 1)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1762 u106 106),(R (R Z3315 u120 120) u127 127),(R u65 Z67 65)⟩,⟨(R u109 Z635 109),(R Z2077 u120 120),Z3868,(R u109 Z635 109)⟩,⟨(R (R Z1074 u69 69) u117 117),(R u109 Z2429 109),(R (R (R (R Z5175 u20 20) u56 56) u84 84) u120 120),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1427,(R (R u53 Z2741 53) u61 61),Z6854,Z1427⟩⟩,⟨⟨(R u71 Z321 71),Z1824,Z3572,(R u71 Z321 71)⟩,⟨(R u71 Z745 71),(R (R (R u42 Z2162 42) u44 44) u58 58),(R (R Z4909 u20 20) u84 84),(R u71 Z745 71)⟩,⟨(R u71 Z1167 71),(R u121 Z2535 121),Z5283,(R u71 Z1167 71)⟩,⟨(R u62 Z1516 62),(R (R (R Z2873 u117 117) u120 120) u127 127),Z7165,(R u62 Z1516 62)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z1893 u5 5) u45 45),Z3710,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u80 (R Z810 u76 76) 80),(R u108 (R (R Z2290 u76 76) u106 106) 108),(R (R Z5026 u56 56) u120 120),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2605,(R (R Z5595 u56 56) u120 120),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R u57 Z3022 57),(R Z7752 u28 28),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z1975,Z3803,(R (R Z488 u76 76) u106 106)⟩,⟨(R u90 Z899 90),(R u62 (R u42 Z2365 42) 62),(R (R Z5104 u20 20) u84 84),(R u90 Z899 90)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z2665,(R (R Z5804 u56 56) u120 120),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u65 Z1698 65),Z3115,(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u42 Z1723 42),(R u62 Z3193 62),(R u65 Z22 65)⟩,⟨(R (R Z540 u67 67) u76 76),(R u71 Z2013 71),Z3833,(R (R Z540 u67 67) u76 76)⟩,⟨Z958,(R u126 (R u109 Z2384 109) 126),(R (R Z5121 u20 20) u84 84),Z958⟩,⟨Z1372,Z2680,(R (R Z5866 u56 56) u120 120),Z1372⟩⟩,⟨⟨Z141,Z1793,Z3341,Z141⟩,⟨(R u80 Z679 80),Z2083,Z3877,(R u80 Z679 80)⟩,⟨(R Z1123 u94 94),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R Z5219 u56 56) u120 120),(R Z1123 u94 94)⟩,⟨(R Z1471 u61 61),(R u62 (R u53 Z2780 53) 62),Z6867,(R Z1471 u61 61)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1834,Z3614,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u80 Z788 80),(R u108 Z2219 108),Z4924,(R u80 Z788 80)⟩,⟨(R u71 Z1175 71),(R Z2556 u117 117),(R (R Z5461 u56 56) u120 120),(R u71 Z1175 71)⟩,⟨(R u63 Z1560 63),(R u57 Z2947 57),Z7285,(R u63 Z1560 63)⟩⟩,⟨⟨(R u65 Z421 65),Z1928,Z3754,(R u65 Z421 65)⟩,⟨(R u65 Z843 65),(R u109 Z2323 109),(R (R Z5059 u20 20) u84 84),(R u65 Z843 65)⟩,⟨(R u121 Z1277 121),(R Z2612 u122 122),(R (R Z5644 u56 56) u120 120),(R u121 Z1277 121)⟩,⟨(R u80 Z1642 80),(R u121 Z3046 121),Z7798,(R u80 Z1642 80)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1741,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u65 Z33 65)⟩,⟨(R u12 Z548 12),(R u71 Z2023 71),Z3859,(R u12 Z548 12)⟩,⟨Z1023,Z2401,(R (R (R (R Z5135 u20 20) u56 56) u84 84) u120 120),Z1023⟩,⟨Z1378,Z2706,Z6804,Z1378⟩⟩,⟨⟨Z289,Z1805,Z3425,Z289⟩,⟨(R u7 Z722 7),(R u121 Z2125 121),Z3881,(R u7 Z722 7)⟩,⟨Z1129,(R u80 Z2489 80),Z5236,Z1129⟩,⟨(R (R Z1496 u94 94) u125 125),(R u126 Z2815 126),(R Z6993 u28 28),(R (R Z1496 u94 94) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R u108 Z1849 108),Z3619,(R u7 Z344 7)⟩,⟨(R u80 Z800 80),(R u108 Z2224 108),(R (R Z4963 u56 56) u120 120),(R u80 Z800 80)⟩,⟨Z1222,(R Z2586 u58 58),(R (R Z5500 u56 56) u120 120),Z1222⟩,⟨Z1582,(R u121 Z2961 121),Z7710,Z1582⟩⟩,⟨⟨(R u65 Z428 65),Z1937,Z3763,(R u65 Z428 65)⟩,⟨(R u65 Z851 65),(R (R u109 Z2344 109) u125 125),(R (R Z5067 u20 20) u84 84),(R u65 Z851 65)⟩,⟨(R u90 Z1317 90),Z2643,(R (R Z5705 u56 56) u120 120),(R u90 Z1317 90)⟩,⟨(R u80 Z1652 80),(R u121 Z3059 121),(R u80 Z1652 80),(R u80 Z1652 80)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1757,(R u126 Z3302 126),(R u65 Z63 65)⟩,⟨(R u109 Z629 109),Z2061,Z3863,(R u109 Z629 109)⟩,⟨Z1054,(R u63 Z2418 63),(R (R (R (R Z5145 u20 20) u56 56) u84 84) u120 120),Z1054⟩,⟨Z1393,(R (R Z2718 u84 84) u120 120),(R Z6841 u28 28),Z1393⟩⟩,⟨⟨(R Z295 u69 69),Z1819,Z3456,(R Z295 u69 69)⟩,⟨(R u80 (R u71 Z739 71) 80),(R (R (R u42 Z2157 42) u44 44) u58 58),Z3885,(R u80 (R u71 Z739 71) 80)⟩,⟨(R u71 Z1161 71),(R u57 (R u53 Z2512 53) 57),(R (R Z5255 u56 56) u120 120),(R u71 Z1161 71)⟩,⟨(R u62 Z1509 62),Z2825,Z7014,(R u62 Z1509 62)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R u108 Z1861 108),Z3663,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u80 (R Z807 u76 76) 80),(R u108 Z2274 108),Z4986,(R u80 (R Z807 u76 76) 80)⟩,⟨(R u57 Z1248 57),Z2598,(R (R Z5539 u56 56) u120 120),(R u57 Z1248 57)⟩,⟨(R Z1604 u127 127),(R u63 (R u57 Z3019 57) 63),(R Z7743 u28 28),(R Z1604 u127 127)⟩⟩,⟨⟨(R u42 (R u12 Z453 12) 42),Z1972,Z3782,(R u42 (R u12 Z453 12) 42)⟩,⟨Z864,Z2348,(R (R Z5088 u20 20) u84 84),Z864⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z2660,(R (R Z5740 u56 56) u120 120),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u65 Z1692 65),(R (R (R Z3093 u28 28) u58 58) u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1764 u106 106),Z3319,(R u65 Z68 65)⟩,⟨(R u109 Z641 109),(R Z2079 u120 120),Z3873,(R u109 Z641 109)⟩,⟨(R (R Z1075 u69 69) u117 117),(R u109 Z2431 109),(R (R Z5176 u20 20) u84 84),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u90 Z1433 90),(R (R u53 Z2744 53) u61 61),Z6856,(R u90 Z1433 90)⟩⟩,⟨⟨(R u71 Z322 71),Z1825,Z3575,(R u71 Z322 71)⟩,⟨(R u71 Z748 71),Z2189,(R (R Z4910 u20 20) u84 84),(R u71 Z748 71)⟩,⟨(R u71 Z1169 71),(R u121 Z2541 121),(R (R Z5295 u56 56) u120 120),(R u71 Z1169 71)⟩,⟨(R u62 Z1520 62),(R (R (R Z2875 u117 117) u120 120) u127 127),Z7170,(R u62 Z1520 62)⟩⟩,⟨⟨(R u71 Z370 71),(R u109 Z1899 109),Z3712,(R u71 Z370 71)⟩,⟨(R u1 Z825 1),(R u108 (R (R Z2291 u76 76) u106 106) 108),(R (R Z5039 u56 56) u120 120),(R u1 Z825 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z2607 u122 122),(R (R Z5605 u56 56) u120 120),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R u63 (R u57 Z3029 57) 63),(R Z7754 u28 28),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩⟩,⟨⟨Z493,Z1976,Z3805,Z493⟩,⟨(R u90 Z907 90),(R u62 (R u42 Z2367 42) 62),(R (R Z5109 u20 20) u84 84),(R u90 Z907 90)⟩,⟨Z1341,Z2666,Z5805,Z1341⟩,⟨(R u65 Z1703 65),(R u108 Z3117 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u42 Z1726 42),(R (R u62 (R (R Z3194 u58 58) u61 61) 62) u64 64),(R u65 Z23 65)⟩,⟨(R (R Z541 u67 67) u76 76),(R u71 Z2016 71),Z3835,(R (R Z541 u67 67) u76 76)⟩,⟨(R (R Z964 u67 67) u84 84),(R u126 Z2388 126),(R (R (R (R Z5124 u20 20) u56 56) u84 84) u120 120),(R (R Z964 u67 67) u84 84)⟩,⟨Z1373,Z2694,Z6729,Z1373⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z1794,Z3382,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u80 Z689 80),(R u57 (R u42 Z2086 42) 57),Z3878,(R u80 Z689 80)⟩,⟨(R Z1124 u94 94),(R (R (R Z2480 u16 16) u44 44) u64 64),Z5222,(R Z1124 u94 94)⟩,⟨Z1485,(R u62 (R u53 Z2781 53) 62),Z6876,Z1485⟩⟩,⟨⟨(R u7 Z335 7),Z1837,Z3615,(R u7 Z335 7)⟩,⟨(R u80 Z794 80),(R u108 Z2220 108),Z4926,(R u80 Z794 80)⟩,⟨Z1177,Z2560,Z5476,Z1177⟩,⟨(R u63 Z1566 63),(R (R (R u57 Z2948 57) u58 58) u61 61),Z7544,(R u63 Z1566 63)⟩⟩,⟨⟨(R u65 Z422 65),Z1930,Z3759,(R u65 Z422 65)⟩,⟨(R u65 Z845 65),(R u109 Z2325 109),(R (R Z5060 u20 20) u84 84),(R u65 Z845 65)⟩,⟨(R u121 Z1279 121),Z2613,(R (R Z5660 u56 56) u120 120),(R u121 Z1279 121)⟩,⟨(R u80 Z1649 80),(R u121 Z3047 121),Z7801,(R u80 Z1649 80)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1744,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44),Z2030,Z3860,(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44)⟩,⟨(R u53 Z1030 53),(R u63 Z2407 63),(R (R Z5136 u20 20) u84 84),(R u53 Z1030 53)⟩,⟨Z1389,(R (R Z2714 u84 84) u120 120),Z6816,Z1389⟩⟩,⟨⟨Z292,Z1808,Z3437,Z292⟩,⟨(R u7 Z723 7),(R u121 (R u109 Z2126 109) 121),Z3882,(R u7 Z723 7)⟩,⟨(R u7 Z1137 7),(R u108 (R u80 Z2493 80) 108),Z5241,(R u7 Z1137 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R u126 Z2816 126),(R Z6995 u28 28),(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R u108 Z1852 108),Z3620,(R u71 Z361 71)⟩,⟨(R u80 Z804 80),(R u108 Z2225 108),Z4966,(R u80 Z804 80)⟩,⟨(R (R Z1231 u84 84) u120 120),Z2590,Z5515,(R (R Z1231 u84 84) u120 120)⟩,⟨Z1590,(R u121 Z2962 121),Z7725,Z1590⟩⟩,⟨⟨(R u65 Z430 65),Z1943,Z3775,(R u65 Z430 65)⟩,⟨(R u65 Z853 65),(R (R u109 Z2345 109) u125 125),(R (R Z5068 u20 20) u84 84),(R u65 Z853 65)⟩,⟨(R u90 Z1322 90),Z2645,(R (R Z5722 u56 56) u120 120),(R u90 Z1322 90)⟩,⟨(R Z1654 u94 94),(R u121 Z3060 121),(R Z1654 u94 94),(R Z1654 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1759 u106 106),(R u126 Z3303 126),(R u65 Z64 65)⟩,⟨Z631,Z2067,Z3864,Z631⟩,⟨Z1060,(R Z2423 u45 45),(R (R (R (R Z5162 u20 20) u56 56) u84 84) u120 120),Z1060⟩,⟨(R u90 Z1421 90),(R u53 Z2735 53),(R Z6843 u28 28),(R u90 Z1421 90)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1821,Z3477,(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u80 (R u71 Z740 71) 80),(R (R (R u42 Z2159 42) u44 44) u58 58),(R (R Z4904 u20 20) u84 84),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u71 Z1163 71),(R u57 (R u53 Z2518 53) 57),Z5262,(R u71 Z1163 71)⟩,⟨(R u62 Z1510 62),(R u63 (R u53 Z2836 53) 63),Z7022,(R u62 Z1510 62)⟩⟩,⟨⟨(R u71 Z366 71),Z1867,Z3707,(R u71 Z366 71)⟩,⟨(R u80 Z808 80),(R u108 Z2276 108),(R (R Z4988 u56 56) u120 120),(R u80 Z808 80)⟩,⟨(R u57 Z1250 57),Z2599,(R (R Z5569 u56 56) u120 120),(R u57 Z1250 57)⟩,⟨(R Z1605 u127 127),(R u57 Z3020 57),(R Z7746 u28 28),(R Z1605 u127 127)⟩⟩,⟨⟨(R u90 Z472 90),Z1973,Z3789,(R u90 Z472 90)⟩,⟨(R u90 Z895 90),(R u62 (R u42 Z2360 42) 62),(R (R (R (R Z5099 u20 20) u56 56) u84 84) u120 120),(R u90 Z895 90)⟩,⟨(R (R u90 Z1338 90) u122 122),Z2661,(R (R Z5744 u56 56) u120 120),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1765,Z3333,(R u65 Z69 65)⟩,⟨(R u109 Z644 109),(R Z2080 u120 120),Z3874,(R u109 Z644 109)⟩,⟨Z1088,(R u109 Z2440 109),(R (R (R (R Z5180 u20 20) u56 56) u84 84) u120 120),Z1088⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R u53 Z2745 53) u61 61),Z6858,(R (R Z1445 u76 76) u84 84)⟩⟩,⟨⟨(R u71 Z330 71),Z1828,Z3579,(R u71 Z330 71)⟩,⟨(R u71 Z749 71),(R Z2212 u44 44),(R (R Z4914 u20 20) u84 84),(R u71 Z749 71)⟩,⟨(R u71 Z1171 71),(R u121 Z2542 121),(R (R Z5300 u56 56) u120 120),(R u71 Z1171 71)⟩,⟨Z1553,(R u57 Z2940 57),(R Z7249 u28 28),Z1553⟩⟩,⟨⟨(R u1 Z389 1),(R u109 Z1902 109),Z3713,(R u1 Z389 1)⟩,⟨(R u1 Z827 1),(R u108 (R (R Z2292 u76 76) u106 106) 108),(R (R Z5044 u56 56) u120 120),(R u1 Z827 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z2608 u122 122),Z5623,(R u121 (R u90 Z1271 90) 121)⟩,⟨Z1637,(R u63 (R u57 Z3030 57) 63),(R Z7757 u28 28),Z1637⟩⟩,⟨⟨(R u12 Z503 12),(R u7 Z1986 7),Z3806,(R u12 Z503 12)⟩,⟨(R u90 Z908 90),(R u62 Z2368 62),(R (R (R (R Z5112 u20 20) u56 56) u84 84) u120 120),(R u90 Z908 90)⟩,⟨Z1358,Z2668,(R (R Z5840 u56 56) u120 120),Z1358⟩,⟨(R u65 Z1704 65),(R Z3119 u122 122),(R u65 Z1704 65),(R u65 Z1704 65)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12740 ok12740)
