import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s46588 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 140204310388927) (lf 90117) (lf 90117)) (node (lf 2080595991) (lf 139654083960944) (lf 2080595991) (lf 2080595991)) (node (lf 94905178115550791936065562) (lf 14362001480) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 105784551419033653416149022) (lf 972891874627551268) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 112710479093893) (lf 3244331) (lf 112710479093893) (lf 112710479093893)) (node (lf 88859811120685952419553286) (lf 112160655638556) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035945575865442438) (lf 8855473100950141190230) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1892455)) (node (node (lf 7748434236364146507923) (lf 3490135) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053944578930204834) (lf 112161729380396) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1712209) (lf 936839990213214246) (lf 1712209) (lf 1712209)) (lf 58830516477995)) (node (node (lf 2214797321) (lf 3441021) (lf 2214797321) (lf 2214797321)) (node (lf 1080961229026295952) (lf 8486529193584326639668) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804653068487) (lf 8559955859918876213260) (lf 135804653068487) (lf 135804653068487)) (lf 13577312605488510795824))) (node (node (node (lf 1335443) (lf 3178761) (lf 1335443) (lf 1335443)) (node (lf 1318945) (lf 8264952076524132401176) (lf 1318945) (lf 1318945)) (node (lf 499741) (lf 2080840) (lf 499741) (lf 499741)) (node (lf 140202699579551) (lf 7674737340853250474026) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 647199) (lf 3277113) (lf 647199) (lf 647199)) (node (lf 1384489) (lf 1144042958682406940) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1144040763819868250) (lf 1663051) (lf 1663051)) (lf 131407277777123)) (node (node (lf 99516339658901) (lf 3440993) (lf 99516339658901) (lf 99516339658901)) (node (lf 96768634470540) (lf 1144042959756148780) (lf 96768634470540) (lf 96768634470540)) (node (lf 1008921229322190992) (lf 1071975466825269336) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 7315742821)) (node (node (lf 972865490711134356) (lf 10201653272) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1482805) (lf 12214403126) (lf 1482805) (lf 1482805)) (node (lf 48934106505241) (lf 7674566191972782178324) (lf 48934106505241) (lf 48934106505241)) (lf 1007735))) (node (node (node (lf 1122439) (lf 3522835) (lf 1122439) (lf 1122439)) (node (lf 725166411895472272) (lf 8265105198911463276568) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1144019320927797406) (lf 128656551526476) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123710025179345) (lf 7969930297422576746566) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 2214731789) (lf 3162439) (lf 2214731789) (lf 2214731789)) (node (lf 57727112224777) (lf 11274879016) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 131956697071716) (lf 1679437) (lf 1679437)) (lf 9076870068535266394310)) (node (node (lf 30238650343447) (lf 3309929) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819243183) (lf 12080185396) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 7305631303900850290696) (lf 1744981) (lf 1744981)) (lf 13503521126143666798638)) (node (node (lf 102815008776339) (lf 100064618414134) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307581975) (lf 112162668904506) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398212635) (lf 7674611229068567592982) (lf 51133398212635) (lf 51133398212635)) (lf 135255098540210))) (node (node (node (lf 756688309476966532) (lf 3440925) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12013887651) (lf 810733699665920028) (lf 12013887651) (lf 12013887651)) (node (lf 15302557900) (lf 8855473099850629562452) (lf 15302557900) (lf 15302557900)) (lf 15504023779)) (node (node (lf 14027071633) (lf 3391821) (lf 14027071633) (lf 14027071633)) (node (lf 58827831877675) (lf 8043591158634331406380) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 792710508083281932) (lf 6375989323) (lf 6375989323)) (lf 108807456308923179341512744)) (node (node (lf 6715326495144419672198) (lf 3457393) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62125695672337) (lf 1144030865664933940) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641372183) (lf 8781587002582412951560) (lf 52232641372183) (lf 52232641372183)) (lf 140203773452463)) (node (node (lf 85837127663780156267462668) (lf 139652338728971) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 450601) (lf 8855473085556978401338) (lf 450601) (lf 450601)) (node (lf 999919527894007962) (lf 7674701306558673305632) (lf 999919527894007962) (lf 999919527894007962)) (lf 1007707)))) (node (node (node (node (lf 155659) (lf 2089201) (lf 155659) (lf 155659)) (node (lf 6375596055) (lf 702645109585575960) (lf 6375596055) (lf 6375596055)) (node (lf 102816351084699) (lf 139652607197256) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195735) (lf 1071975465952673828) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 918820095555379332) (lf 3375405) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 127004935774371) (lf 8265105201110486532124) (lf 127004935774371) (lf 127004935774371)) (node (lf 57730333745223) (lf 1144042962574721110) (lf 57730333745223) (lf 57730333745223)) (lf 61029942616103)) (node (node (lf 46731190542357) (lf 3391835) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538393350187) (lf 116559775957036) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192781) (lf 936845487771353136) (lf 62128917192781) (lf 62128917192781)) (lf 109412288167125515646877738)) (node (node (lf 88520954929301) (lf 3383707) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959857203) (lf 1144039661758087220) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 7969687071156861091852) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 132507192074449))) (node (node (node (lf 1409359877) (lf 3293449) (lf 1409359877) (lf 1409359877)) (node (lf 53328528777233) (lf 100065759117336) (lf 53328528777233) (lf 53328528777233)) (node (lf 1564735) (lf 8265123241897275113548) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161129118) (lf 8560226092389193351210) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1302673) (lf 3440955) (lf 1302673) (lf 1302673)) (node (lf 57727112241189) (lf 774711499716657192) (lf 57727112241189) (lf 57727112241189)) (node (lf 99739700883462732043010058) (lf 17047437402) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407277777095)) (node (node (lf 117110136316053) (lf 3375461) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719403) (lf 837768491569725492) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898653840) (lf 5682227753418909384712) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 7584194637)) (node (node (lf 1269787) (lf 954848891969896476) (lf 1269787) (lf 1269787)) (node (lf 93091568025196665124454420) (lf 117659958689846) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287234073) (lf 7674611227969055965204) (lf 53332287234073) (lf 53332287234073)) (lf 1007699))) (node (node (node (lf 1122313) (lf 3227927) (lf 1122313) (lf 1122313)) (node (lf 1008894837821472912) (lf 123155503644696) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4228259873) (lf 8412679184486756958292) (lf 4228259873) (lf 4228259873)) (node (lf 15101321377) (lf 8560262136579375169606) (lf 15101321377) (lf 15101321377))) (node (node (lf 5435957257) (lf 3293511) (lf 5435957257) (lf 5435957257)) (node (lf 7046766601) (lf 1144031964371271720) (lf 7046766601) (lf 7046766601)) (node (lf 12249124504285601153036) (lf 131956831289446) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 9076870068535266164902)) (node (node (lf 84023517438318590189256710) (lf 3441003) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452267) (lf 8633995059783214399540) (lf 16040452267) (lf 16040452267)) (node (lf 12544308438262509879316) (lf 7674611221371986198536) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 140203907735787)) (node (node (lf 837756402579759250) (lf 116557292929096) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015642742935) (lf 116560715481146) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961290) (lf 8560145016600784257046) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2023543))) (node (node (node (lf 352267) (lf 3178785) (lf 352267) (lf 352267)) (node (lf 55528357437477) (lf 8486313007608072929308) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 128657088397396) (lf 1630279) (lf 1630279)) (lf 15504007331)) (node (node (lf 1543675923) (lf 3211601) (lf 1543675923) (lf 1543675923)) (node (lf 96218878664867) (lf 98967589650476) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449862223) (lf 936825696562053132) (lf 7449862223) (lf 7449862223)) (lf 132506789404901)) (node (node (lf 7896026205551422750854) (lf 3391859) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 91882494582086001678942224) (lf 8265123228703135580212) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511405016791359471638) (lf 5682263784414951669772) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 9372026984762365821102)) (node (node (lf 86322065875085) (lf 1053967666190827620) (lf 86322065875085) (lf 86322065875085)) (node (lf 335897) (lf 1144046259230605370) (lf 335897) (lf 335897)) (node (lf 6241869853) (lf 7969930276531855818784) (lf 6241869853) (lf 6241869853)) (lf 1007677)))) (node (node (node (node (lf 548883) (lf 3162371) (lf 548883) (lf 548883)) (node (lf 12819112095) (lf 8855139800492854706200) (lf 12819112095) (lf 12819112095)) (node (lf 102816283967642) (lf 1053967664244621384) (lf 102816283967642) (lf 102816283967642)) (node (lf 140202833862871) (lf 7305766428382346068006) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 139275) (lf 3522861) (lf 139275) (lf 139275)) (node (lf 100617059360931) (lf 119857237147676) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933703852041) (lf 8634085152666482901082) (lf 48933703852041) (lf 48933703852041)) (lf 56631493189671)) (node (node (lf 46732801122309) (lf 3162463) (lf 46732801122309) (lf 46732801122309)) (node (lf 59926672416805) (lf 8634085127377715462188) (lf 59926672416805) (lf 59926672416805)) (node (lf 101553901283135817486237712) (lf 936857581996605510) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 131407411765419)) (node (node (lf 119307817394327) (lf 810731504870522904) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148170915) (lf 8855491096656953032756) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061472918) (lf 7453376395475658784780) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16175145169))) (node (node (node (lf 1122437) (lf 3244301) (lf 1122437) (lf 1122437)) (node (lf 87046200935750735069642768) (lf 1008889885857742872) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015911309471) (lf 8634085144969901506636) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690018385) (lf 8191210149419573297200) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1433735) (lf 3244351) (lf 1433735) (lf 1433735)) (node (lf 2751782921) (lf 810740296735686696) (lf 2751782921) (lf 2751782921)) (node (lf 120410416455883) (lf 128657893703776) (lf 120410416455883) (lf 120410416455883)) (lf 128108608413863)) (node (node (lf 117110136283269) (lf 3506533) (lf 117110136283269) (lf 117110136283269)) (node (lf 3154468903) (lf 8633913994989921583156) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 5682263782215928414216) (lf 6107619411) (lf 6107619411)) (lf 7315497005)) (node (node (lf 85232590831888008332066826) (lf 11274616843) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1482900) (lf 126456051843126) (lf 1482900) (lf 1482900)) (node (lf 119311441764505) (lf 7969885233938512265236) (lf 119311441764505) (lf 119311441764505)) (lf 679987))) (node (node (node (lf 79791760605864921497911300) (lf 3162395) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2885984291) (lf 1144042958413971480) (lf 2885984291) (lf 2885984291)) (node (lf 1441185969645944864) (lf 119860995244116) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 15101206689) (lf 8191327260602071187536) (lf 15101206689) (lf 15101206689))) (node (node (lf 9731940489) (lf 3424585) (lf 9731940489) (lf 9731940489)) (node (lf 128104984289417) (lf 126455112319016) (lf 128104984289417) (lf 128104984289417)) (node (lf 14027432077) (lf 1144046262451830890) (lf 14027432077) (lf 14027432077)) (lf 57731273498697)) (node (node (lf 87421443301523) (lf 3244399) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 7896161325630509187124) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564368533) (lf 7969849198544423469064) (lf 14564368533) (lf 14564368533)) (lf 140203907735759)) (node (node (lf 981886983952621714) (lf 1105992) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 855784546461073558) (lf 8634058113476532584506) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610245066955) (lf 7969714100451206758426) (lf 122610245066955) (lf 122610245066955)) (lf 17114783975))) (node (node (node (lf 80999653353768227677749252) (lf 3162407) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 55528894275589) (lf 1144013271868014620) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217785703672605851654) (lf 17047388244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 59930430971941)) (node (node (lf 10403094675) (lf 3391829) (lf 10403094675) (lf 10403094675)) (node (lf 129204227498147) (lf 1026915279751938092) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040730831) (lf 972862190162477082) (lf 16040730831) (lf 16040730831)) (lf 131957033582820)) (node (node (lf 2214797335) (lf 3539315) (lf 2214797335) (lf 2214797335)) (node (lf 97318390276241) (lf 8855419039062914973748) (lf 97318390276241) (lf 97318390276241)) (node (lf 122610110881991) (lf 6272559594774731063308) (lf 122610110881991) (lf 122610110881991)) (lf 62129856946257)) (node (node (lf 87971467575436) (lf 15435874315) (lf 87971467575436) (lf 87971467575436)) (node (lf 33539064422427) (lf 1080976068271767624) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241820749) (lf 972874282441244708) (lf 6241820749) (lf 6241820749)) (lf 14020074998952721350716)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 14966579355) (lf 92369177608216) (lf 14966579355) (lf 14966579355)) (node (lf 4094124077) (lf 1080992560946430024) (lf 4094124077) (lf 4094124077)) (node (lf 122610245099679) (lf 7969885243834116915238) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 253963) (lf 3326257) (lf 253963) (lf 253963)) (node (lf 8486285992611741450374) (lf 125354795368476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12101460473106039095304) (lf 8855464095949909688410) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 108203214782563847118798886)) (node (node (lf 99516339626131) (lf 3318163) (lf 99516339626131) (lf 99516339626131)) (node (lf 90673421238059478307602444) (lf 125355869110316) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123709085556881) (lf 972891876976427088) (lf 123709085556881) (lf 123709085556881)) (lf 130857655943338)) (node (node (lf 119307280490633) (lf 1026904286984699928) (lf 119307280490633) (lf 119307280490633)) (node (lf 12282388627) (lf 1144046258827952180) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 5903633724897170210836) (lf 48934106603593) (lf 48934106603593)) (lf 1085498367650955440))) (node (node (node (lf 73735) (lf 3244303) (lf 73735) (lf 73735)) (node (lf 88521223381137) (lf 112160387203096) (lf 88521223381137) (lf 88521223381137)) (node (lf 140200551833775) (lf 8855464088253328293964) (lf 140200551833775) (lf 140200551833775)) (node (lf 12986944728738600517712) (lf 8781587024572645507120) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1695919) (lf 3408193) (lf 1695919) (lf 1695919)) (node (lf 26940786647049) (lf 8264979106917989695528) (lf 26940786647049) (lf 26940786647049)) (node (lf 119860593524939) (lf 126459138850916) (lf 119860593524939) (lf 119860593524939)) (lf 135805726941383)) (node (node (lf 7822230218758660702340) (lf 3457383) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449468967) (lf 954862082686779444) (lf 7449468967) (lf 7449468967)) (node (lf 14698602707) (lf 5903633718300100444168) (lf 14698602707) (lf 14698602707)) (lf 61030076833839)) (node (node (lf 120407194837147) (lf 954862086109429812) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309015) (lf 17047142454) (lf 4228309015) (lf 4228309015)) (node (lf 1008925627905638552) (lf 8560262109091584475156) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 2023603))) (node (node (node (lf 92919001391241) (lf 3293467) (lf 92919001391241) (lf 92919001391241)) (node (lf 6644097059) (lf 92369446043676) (lf 6644097059) (lf 6644097059)) (node (lf 15369674957) (lf 8634103163766457532500) (lf 15369674957) (lf 15369674957)) (node (lf 7181475939) (lf 8781695132953935151192) (lf 7181475939) (lf 7181475939))) (node (node (lf 10805715081) (lf 3244363) (lf 10805715081) (lf 10805715081)) (node (lf 127554691580040) (lf 17047027752) (lf 127554691580040) (lf 127554691580040)) (node (lf 5436465223) (lf 666609718516678668) (lf 5436465223) (lf 5436465223)) (lf 62129454227529)) (node (node (lf 118208171548823) (lf 3342703) (lf 118208171548823) (lf 118208171548823)) (node (lf 26941055115281) (lf 8486457135990288580660) (lf 26941055115281) (lf 26941055115281)) (node (lf 52232775720983) (lf 7674755336560062316552) (lf 52232775720983) (lf 52232775720983)) (lf 131407411994799)) (node (node (lf 15944730714125) (lf 139652204912724) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107989974220062870) (lf 8634103149472806371386) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122060489244874) (lf 7969741125347505913888) (lf 122060489244874) (lf 122060489244874)) (lf 16577781943))) (node (node (node (lf 95118293082253) (lf 3309863) (lf 95118293082253) (lf 95118293082253)) (node (lf 56627600613411) (lf 102265050841116) (lf 56627600613411) (lf 56627600613411)) (node (lf 127008023109831) (lf 8634085150467459645526) (lf 127008023109831) (lf 127008023109831)) (lf 13134604257418382426148)) (node (node (lf 12013723795) (lf 3539285) (lf 12013723795) (lf 12013723795)) (node (lf 129205167022243) (lf 8265060173910305767468) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972615) (lf 972865488697360416) (lf 14966972615) (lf 14966972615)) (lf 61030211084363)) (node (node (lf 5972893719) (lf 3219847) (lf 5972893719) (lf 5972893719)) (node (lf 797232803100295312) (lf 8634085131775761973300) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441649815) (lf 7453151215494289850380) (lf 119311441649815) (lf 119311441649815)) (lf 62129722695761)) (node (node (lf 2214846491) (lf 139653681307754) (lf 2214846491) (lf 2214846491)) (node (lf 32439015923739) (lf 1053958868151468104) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034775) (lf 999907975236206628) (lf 53332690034775) (lf 53332690034775)) (lf 17114718431))))) (node (node (node (node (node (lf 155653) (lf 140204310257855) (lf 155653) (lf 155653)) (node (lf 4228112411) (lf 2080903) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276715) (lf 1008926169741606984) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913153249393756454942) (lf 999913472794427428) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 112711552835717) (lf 3260715) (lf 112711552835717) (lf 112711552835717)) (node (lf 88859811120685952352403462) (lf 8412670146501176623132) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 126458199326806) (lf 48933703852103) (lf 48933703852103)) (lf 61029942616163)) (node (node (lf 1220629) (lf 3277145) (lf 1220629) (lf 1220629)) (node (lf 1053944579064422562) (lf 1144026467081486380) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62127843434569) (lf 972868787232243750) (lf 62127843434569) (lf 62127843434569)) (lf 109412288176133265261609034)) (node (node (lf 48930482233353) (lf 3473789) (lf 48930482233353) (lf 48930482233353)) (node (lf 1080961228892078224) (lf 8634103146174271488052) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609976533143) (lf 8781316788803793485836) (lf 122609976533143) (lf 122609976533143)) (lf 13577312605488242360368))) (node (node (node (lf 89070240841860) (lf 3211529) (lf 89070240841860) (lf 89070240841860)) (node (lf 6509830175) (lf 8412526029114077249560) (lf 6509830175) (lf 6509830175)) (node (lf 4094074925) (lf 116561923440716) (lf 4094074925) (lf 4094074925)) (node (lf 9371954918371161194702) (lf 7969885246033140170794) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 647215) (lf 3309881) (lf 647215) (lf 647215)) (node (lf 26940786663461) (lf 131951865233436) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829174317131) (lf 128657491050586) (lf 58829174317131) (lf 58829174317131)) (lf 128108608643271)) (node (node (lf 117108525703317) (lf 3473761) (lf 117108525703317) (lf 117108525703317)) (node (lf 11611226252) (lf 131952938975276) (lf 11611226252) (lf 11611226252)) (node (lf 1080978823360118928) (lf 1044957167595880542) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 7315742797)) (node (node (lf 972861642219094152) (lf 139648178380824) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3557187621) (lf 112162400469046) (lf 3557187621) (lf 3557187621)) (node (lf 53332287332425) (lf 7969714097152671875092) (lf 53332287332425) (lf 53332287332425)) (lf 974947))) (node (node (node (lf 1237127) (lf 3293461) (lf 1237127) (lf 1237127)) (node (lf 8264866511433774596240) (lf 117657945423896) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9371806279240076607646) (lf 1144042961903632460) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15101321433) (lf 8560226107782356140102) (lf 15101321433) (lf 15101321433))) (node (node (lf 5435957261) (lf 3211591) (lf 5435957261) (lf 5435957261)) (node (lf 3288670217) (lf 112161460944936) (lf 3288670217) (lf 3288670217)) (node (lf 59928820162635) (lf 1144046262049177700) (lf 59928820162635) (lf 59928820162635)) (lf 9076870068535266394278)) (node (node (lf 47830836387863) (lf 3342697) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 7822338320538517733428) (lf 16040468655) (lf 16040468655)) (node (lf 12544308438262711230546) (lf 7674566185375712411656) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 13503521126143398363182)) (node (node (lf 120407194820755) (lf 954863185621057590) (lf 120407194820755) (lf 120407194820755)) (node (lf 65425170161703) (lf 8265096210403906191418) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909905995) (lf 7305766419586253045782) (lf 52232909905995) (lf 52232909905995)) (lf 958565))) (node (node (node (lf 756688309946753158) (lf 3473693) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 15235113123) (lf 7822230220953321111580) (lf 15235113123) (lf 15235113123)) (node (lf 14228750468) (lf 126458065109076) (lf 14228750468) (lf 14228750468)) (lf 15772459235)) (node (node (lf 14027202705) (lf 3457357) (lf 14027202705) (lf 14027202705)) (node (lf 90067113590792198824411146) (lf 8264952087519248678956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 792710508485935116) (lf 7449731147) (lf 7449731147)) (lf 13282128667113555558440)) (node (node (lf 7895918115861830975622) (lf 3482023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7583703081) (lf 8855401024664405458996) (lf 7583703081) (lf 7583703081)) (node (lf 103367511432038939215151174) (lf 8191327221019652587528) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9372026984762366017742)) (node (node (lf 85837127663781805736230924) (lf 14630838362) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 450585) (lf 126456320278586) (lf 450585) (lf 450585)) (node (lf 6510321755) (lf 8191210140623480274976) (lf 6510321755) (lf 6510321755)) (lf 1007675)))) (node (node (node (node (lf 286731) (lf 2089185) (lf 286731) (lf 286731)) (node (lf 6375858207) (lf 8412417942723020161048) (lf 6375858207) (lf 6375858207)) (node (lf 104466155454634) (lf 1053965465221333064) (lf 104466155454634) (lf 104466155454634)) (node (lf 123710025195727) (lf 1044957166320730148) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 918828891648401540) (lf 3440941) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 100617059377319) (lf 8634040082585348653084) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166964745) (lf 131955757547606) (lf 48933166964745) (lf 48933166964745)) (lf 65427989127239)) (node (node (lf 46732801155093) (lf 3440987) (lf 46732801155093) (lf 46732801155093)) (node (lf 59926672416811) (lf 1144030865128063020) (lf 59926672416811) (lf 59926672416811)) (node (lf 62128917192777) (lf 972874284790382640) (lf 62128917192777) (lf 62128917192777)) (lf 109412288176132714901618730)) (node (node (lf 84122774184073) (lf 9060286475) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959873587) (lf 8855473082258443518004) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 7305631306099873546252) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 132507192074417))) (node (node (node (lf 2483101701) (lf 3326217) (lf 2483101701) (lf 2483101701)) (node (lf 6509830173) (lf 8264979098121896673304) (lf 6509830173) (lf 6509830173)) (node (lf 4228341815) (lf 119860458373196) (lf 4228341815) (lf 4228341815)) (node (lf 9371954918370892693662) (lf 8781587021274110623786) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1433745) (lf 3473723) (lf 1433745) (lf 1433745)) (node (lf 3288670247) (lf 7895981175048344272936) (lf 3288670247) (lf 3288670247)) (node (lf 99740291179273090748661770) (lf 125359358771296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407277777063)) (node (node (lf 99516339626117) (lf 3391845) (lf 99516339626117) (lf 99516339626117)) (node (lf 3288719399) (lf 7822257255745224917044) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 5903588682303826657288) (lf 1728595) (lf 1728595)) (lf 7584194605)) (node (node (lf 50031738724379) (lf 10470088732) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482930) (lf 119858981978166) (lf 1482930) (lf 1482930)) (node (lf 103971162662587912732344344) (lf 7969786154746709934100) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1007667))) (node (node (node (lf 22541666164741) (lf 3277079) (lf 22541666164741) (lf 22541666164741)) (node (lf 1008894837687255184) (lf 125354526933016) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 499761) (lf 8634040113371674230868) (lf 499761) (lf 499761)) (node (lf 15101272273) (lf 8781623065464292442182) (lf 15101272273) (lf 15101272273))) (node (node (lf 3288604689) (lf 3342663) (lf 3288604689) (lf 3288604689)) (node (lf 97318121824393) (lf 119858042454056) (lf 97318121824393) (lf 97318121824393)) (node (lf 12249124504285802504204) (lf 1144046262183395430) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 9076870067985174806694)) (node (node (lf 84023517546404981246148614) (lf 3457387) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819226791) (lf 8855355988668131672116) (lf 12819226791) (lf 12819226791)) (node (lf 12544308438262711230484) (lf 7969786148149640167432) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 132507192090831)) (node (node (lf 981871590655615122) (lf 117656804573256) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 135802505322663) (lf 1144030866067587130) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608357357961242) (lf 8781695096670051434518) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 7986798679))) (node (node (node (lf 614411) (lf 3277089) (lf 614411) (lf 614411)) (node (lf 55528894308389) (lf 8633886960198017777692) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687899719) (lf 1144042962440503380) (lf 56630687899719) (lf 56630687899719)) (lf 15772442787)) (node (node (lf 1812127763) (lf 3244369) (lf 1812127763) (lf 1812127763)) (node (lf 102816082665643) (lf 1144013272941756460) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 972854493581082636) (lf 14027448523) (lf 14027448523)) (lf 128108608659625)) (node (node (lf 1253401) (lf 3424627) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 8412697181293080428596) (lf 97318524526761) (lf 97318524526761)) (node (lf 122610110882003) (lf 5903624713299868942348) (lf 122610110882003) (lf 122610110882003)) (lf 9372026984762097385646)) (node (node (lf 88521223348365) (lf 1080989263955099748) (lf 88521223348365) (lf 88521223348365)) (node (lf 1405152774043533336) (lf 17047175226) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 6510321749) (lf 8560262115688654241824) (lf 6510321749) (lf 6510321749)) (lf 893021)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 14966595743) (lf 85772107743256) (lf 14966595743) (lf 14966595743)) (node (lf 855786745484361882) (lf 1080989262411497544) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025162911) (lf 7674701309857208188966) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 253969) (lf 3178801) (lf 253969) (lf 253969)) (node (lf 127005875298467) (lf 123155772080156) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729796874249) (lf 123159932829786) (lf 57729796874249) (lf 57729796874249)) (lf 61029808136231)) (node (node (lf 83418980840616371656237060) (lf 3211615) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 90673421238059478307651620) (lf 123156845821996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 101553901350691461298454544) (lf 972886379418288198) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 129207851638955)) (node (node (lf 119307280507017) (lf 83571943997464) (lf 119307280507017) (lf 119307280507017)) (node (lf 12148170899) (lf 128654940913716) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 8560181039900245147660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16175145137))) (node (node (node (lf 10000375941) (lf 3293453) (lf 10000375941) (lf 10000375941)) (node (lf 88521357631641) (lf 1080947480969412632) (lf 88521357631641) (lf 88521357631641)) (node (lf 140200551866551) (lf 123158993305676) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690018337) (lf 7969885249331675054128) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1695879) (lf 3277119) (lf 1695879) (lf 1695879)) (node (lf 7046766631) (lf 98967321215016) (lf 7046766631) (lf 7046766631)) (node (lf 129206509478091) (lf 1144042963245809760) (lf 129206509478091) (lf 129206509478091)) (lf 131407143526599)) (node (node (lf 6641530511650192507012) (lf 3539301) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243499) (lf 102266661453876) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 5903624711100845686792) (lf 14430150867) (lf 14430150867)) (lf 1957999)) (node (node (lf 85232590957989897410068490) (lf 139649251344395) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1499191) (lf 128655075131446) (lf 1499191) (lf 1499191)) (node (lf 123709622509721) (lf 8560181044298291658772) (lf 123709622509721) (lf 123709622509721)) (lf 111830139851395718072385586))) (node (node (node (lf 79791760605869319544422404) (lf 3195163) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3422855203) (lf 131951596797976) (lf 3422855203) (lf 3422855203)) (node (lf 5033746499) (lf 123159530176596) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976446263456) (lf 8560262142076933308496) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 10805715085) (lf 3457353) (lf 10805715085) (lf 10805715085)) (node (lf 96768366002312) (lf 128654135607336) (lf 96768366002312) (lf 96768366002312)) (node (lf 114362968260748) (lf 17047568490) (lf 114362968260748) (lf 114362968260748)) (lf 57731273498665)) (node (node (lf 100615582834835) (lf 3260783) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450033) (lf 8043735278220454035508) (lf 1450033) (lf 1450033)) (node (lf 118761551708308) (lf 7674737322161552801800) (lf 118761551708308) (lf 118761551708308)) (lf 140203907735727)) (node (node (lf 1286173) (lf 17046757448) (lf 1286173) (lf 1286173)) (node (lf 1107989974220161190) (lf 119859250413626) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610245066907) (lf 999883785980117018) (lf 122610245066907) (lf 122610245066907)) (lf 17114783959))) (node (node (node (lf 81000833945388945089052676) (lf 3211559) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88253503491431971867082756) (lf 100066027552796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 8634058128869695373398) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13134604257418583777378)) (node (node (lf 12013707411) (lf 3424597) (lf 12013707411) (lf 12013707411)) (node (lf 129205167038635) (lf 1035922479140896812) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198023) (lf 792721503199559712) (lf 13893198023) (lf 13893198023)) (lf 131957033582760)) (node (node (lf 48930482233367) (lf 3252619) (lf 48930482233367) (lf 48930482233367)) (node (lf 132503030833321) (lf 119858847760436) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804653084887) (lf 6493920523659648335884) (lf 135804653084887) (lf 135804653084887)) (lf 62129856913489)) (node (node (lf 86321998758028) (lf 139653412872294) (lf 86321998758028) (lf 86321998758028)) (node (lf 34638576115755) (lf 13690830920) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820701) (lf 1044931877552914468) (lf 6241820701) (lf 6241820701)) (lf 17114783983)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 12819095703) (lf 94568200896536) (lf 12819095703) (lf 12819095703)) (node (lf 4094124061) (lf 15704342600) (lf 4094124061) (lf 4094124061)) (node (lf 140202699612367) (lf 7674755353052736733222) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 385035) (lf 3424565) (lf 385035) (lf 385035)) (node (lf 8486322021408760414342) (lf 1144039660147474460) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12101532535098123534344) (lf 125358956118106) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 108202919607636519910162470)) (node (node (lf 117108525670547) (lf 3342687) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318390292621) (lf 126455380754476) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178579089) (lf 1044949471014486096) (lf 132505178579089) (lf 132505178579089)) (lf 129207784521898)) (node (node (lf 119307817394313) (lf 1035911486239457304) (lf 119307817394313) (lf 119307817394313)) (node (lf 12550824099) (lf 17047126068) (lf 12550824099) (lf 12550824099)) (node (lf 48934106603545) (lf 7305604288900155785236) (lf 48934106603545) (lf 48934106603545)) (lf 974965))) (node (node (node (lf 188423) (lf 3260687) (lf 188423) (lf 188423)) (node (lf 123705863938201) (lf 8412670144302153367576) (lf 123705863938201) (lf 123705863938201)) (node (lf 140200551833759) (lf 125358016593996) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517664) (lf 8191327243009885143088) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 927837191354318982) (lf 3440961) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 57727649128485) (lf 102265856147496) (lf 57727649128485) (lf 57727649128485)) (node (lf 128656686547147) (lf 8855491123045232099428) (lf 128656686547147) (lf 128656686547147)) (lf 135805726941351)) (node (node (lf 7822230220957683957892) (lf 3178857) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449600047) (lf 981883680853655604) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 7010438362724686807048) (lf 14430134419) (lf 14430134419)) (lf 13503521126143666995278)) (node (node (lf 102814874558611) (lf 981883683873701940) (lf 102814874558611) (lf 102814874558611)) (node (lf 7986470967) (lf 954865381221662778) (lf 7986470967) (lf 7986470967)) (node (lf 123159866687640) (lf 8781650059574266019860) (lf 123159866687640) (lf 123159866687640)) (lf 1859795))) (node (node (node (lf 6198790635083801870468) (lf 3326235) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11476983971) (lf 6641602571436743295004) (lf 11476983971) (lf 11476983971)) (node (lf 14295867525) (lf 8855464092651374805076) (lf 14295867525) (lf 14295867525)) (lf 7181492323)) (node (node (lf 11879456905) (lf 3260747) (lf 11879456905) (lf 11879456905)) (node (lf 1044931881915957384) (lf 6862999537914772619308) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6376005711) (lf 666609718919331852) (lf 6376005711) (lf 6376005711)) (lf 62129454227497)) (node (node (lf 118209782161559) (lf 3375473) (lf 118209782161559) (lf 118209782161559)) (node (lf 62125695672361) (lf 8634031088580233429044) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106488855) (lf 7969930263337716285448) (lf 48934106488855) (lf 48934106488855)) (lf 140203773485263)) (node (node (lf 18143888187405) (lf 1008923973335646294) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653868811560468630) (lf 8855464078357723643962) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244826) (lf 7674611234566125731872) (lf 122060489244826) (lf 122060489244826)) (lf 16577650871))) (node (node (node (lf 112710479126669) (lf 3326247) (lf 112710479126669) (lf 112710479126669)) (node (lf 88858040197222780681601030) (lf 1008892084880998428) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117661570228358) (lf 123159664394326) (lf 117661570228358) (lf 117661570228358)) (lf 13134604257418583777316)) (node (node (lf 14161207443) (lf 3359063) (lf 14161207443) (lf 14161207443)) (node (lf 837765199746654370) (lf 8412634126500250615852) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16040714439) (lf 1044923082735419424) (lf 16040714439) (lf 16040714439)) (lf 59930564976683)) (node (node (lf 2214797333) (lf 3375485) (lf 2214797333) (lf 2214797333)) (node (lf 1080961229026328744) (lf 8855446060660679245876) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122609976631495) (lf 7674512144379207122956) (lf 122609976631495) (lf 122609976631495)) (lf 62129454063665)) (node (node (lf 2214846487) (lf 16107044871) (lf 2214846487) (lf 2214846487)) (node (lf 94905178124558541550665770) (lf 14227767368) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690001999) (lf 1071965570347876388) (lf 53332690001999) (lf 53332690001999)) (lf 17114718399))))) (node (node (node (node (node (lf 286725) (lf 140203773386943) (lf 286725) (lf 286725)) (node (lf 6375596059) (lf 2080779) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276699) (lf 1035947767908483144) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913153249393488019486) (lf 1044949469739221028) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 112711552966797) (lf 3309867) (lf 112711552966797) (lf 112711552966797)) (node (lf 96218610196643) (lf 8634031075386093895708) (lf 96218610196643) (lf 96218610196643)) (node (lf 57729796874311) (lf 1144040763551432790) (lf 57729796874311) (lf 57729796874311)) (lf 57731273482311)) (node (node (lf 46732801122323) (lf 3342681) (lf 46732801122323) (lf 46732801122323)) (node (lf 1417261) (lf 8634031084182186917932) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 999890384593862694) (lf 53331750395977) (lf 53331750395977)) (lf 109412288176133265261609002)) (node (node (lf 5972959257) (lf 3506557) (lf 5972959257) (lf 5972959257)) (node (lf 1466419) (lf 8855464075059188760628) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 7305604284502109274124) (lf 135804653068439) (lf 135804653068439)) (lf 13577312604388730732592))) (node (node (node (lf 1089541) (lf 3227913) (lf 1089541) (lf 1089541)) (node (lf 18143888220177) (lf 98966247473176) (lf 18143888220177) (lf 18143888220177)) (node (lf 4094074909) (lf 1144030867275546700) (lf 4094074909) (lf 4094074909)) (node (lf 8265145767599913156766) (lf 7969930282029413957674) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 81605370723245044590002182) (lf 3359035) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 2751782949) (lf 17046929436) (lf 2751782949) (lf 2751782949)) (node (lf 58829979623499) (lf 1144042962843156570) (lf 58829979623499) (lf 58829979623499)) (lf 128108608643239)) (node (node (lf 99516071190661) (lf 3490145) (lf 99516071190661) (lf 99516071190661)) (node (lf 11812577420) (lf 17047060524) (lf 11812577420) (lf 11812577420)) (node (lf 8855446076609906966672) (lf 1071978764957499486) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 7315742765)) (node (node (lf 972865490711134344) (lf 810733703893778460) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094074917) (lf 8265096208204882935862) (lf 4094074917) (lf 4094074917)) (node (lf 53332287332377) (lf 8191075026037589147668) (lf 53332287332377) (lf 53332287332377)) (lf 974931))) (node (node (node (lf 1368199) (lf 3162391) (lf 1368199) (lf 1368199)) (node (lf 1008894837821505688) (lf 8486484142194890063896) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 516145) (lf 131955086458956) (lf 516145) (lf 516145)) (node (lf 123710025179297) (lf 8781587036667273412678) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 2214731785) (lf 3227975) (lf 2214731785) (lf 2214731785)) (node (lf 7046832169) (lf 116559507521576) (lf 7046832169) (lf 7046832169)) (node (lf 12249124504285802504266) (lf 17047519332) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 8781695141208057757862)) (node (node (lf 47832447000599) (lf 3359083) (lf 47832447000599) (lf 47832447000599)) (node (lf 11745452199) (lf 8043699249423435006004) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632852) (lf 7969714090555602108424) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13503516619794991923246)) (node (node (lf 120409073901723) (lf 12214919222) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841255) (lf 8486457139288823463994) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 7674701301061115166742) (lf 52232909840411) (lf 52232909840411)) (lf 958549))) (node (node (node (lf 106507) (lf 3490077) (lf 106507) (lf 106507)) (node (lf 1017911383730471075) (lf 8264952078723155656732) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 15302492292) (lf 1144040763417215060) (lf 15302492292) (lf 15302492292)) (lf 15369789603)) (node (node (lf 7674638256168252833928) (lf 3490125) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 90068884478223274941366282) (lf 8633886968994110799916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 891789700288266252) (lf 6375989319) (lf 6375989319)) (lf 13282160193960348811304)) (node (node (lf 7896026202252887867526) (lf 3506545) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 62125695639569) (lf 117659824472116) (lf 62125695639569) (lf 62125695639569)) (node (lf 103366625961301253300994070) (lf 8560262102494514708488) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 9372026984762366017710)) (node (node (lf 88521223397525) (lf 15033491552) (lf 88521223397525) (lf 88521223397525)) (node (lf 434217) (lf 128655343566906) (lf 434217) (lf 434217)) (node (lf 6241869909) (lf 7674737335355692335136) (lf 6241869909) (lf 6241869909)) (lf 1007725)))) (node (node (node (node (lf 548875) (lf 1974497) (lf 548875) (lf 548875)) (node (lf 10805829787) (lf 8486204919017992585240) (lf 10805829787) (lf 10805829787)) (node (lf 104466155454618) (lf 1080987063388209224) (lf 104466155454618) (lf 104466155454618)) (node (lf 123710025195679) (lf 1071984262045827108) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 918828892453732493) (lf 3457325) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 127005338443943) (lf 117658213859356) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259986953) (lf 1144046261109653590) (lf 57729259986953) (lf 57729259986953)) (lf 57731273252903)) (node (node (lf 29139004465157) (lf 3473755) (lf 29139004465157) (lf 29139004465157)) (node (lf 24741897609229) (lf 117659287601196) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843385361) (lf 1044931878828441648) (lf 62127843385361) (lf 62127843385361)) (lf 131407411962059)) (node (node (lf 119307280507029) (lf 702645113813434392) (lf 119307280507029) (lf 119307280507029)) (node (lf 12282405043) (lf 126455917625396) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 7674566187574735667212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16175194289))) (node (node (node (lf 9463472261) (lf 3178765) (lf 9463472261) (lf 9463472261)) (node (lf 6509830169) (lf 102264782405656) (lf 6509830169) (lf 6509830169)) (node (lf 11732412989545260630046) (lf 1144034165810479180) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9371950412022486253726) (lf 8781650071668893925418) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1695889) (lf 3506491) (lf 1695889) (lf 1695889)) (node (lf 26940786663433) (lf 8264916056523206393896) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385855918090) (lf 1144039664710877280) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 135805324288199)) (node (node (lf 117108525670533) (lf 3424613) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228259887) (lf 8264979113515059462196) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 7453115184498247565320) (lf 5839167571) (lf 5839167571)) (lf 7315693645)) (node (node (lf 50031738740763) (lf 954855489039663144) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148162708) (lf 123157516910646) (lf 12148162708) (lf 12148162708)) (node (lf 12691792317210438467608) (lf 7674701299961603538964) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 811091))) (node (node (node (lf 79790579942186610048679940) (lf 3293463) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1335331) (lf 126454038577176) (lf 1335331) (lf 1335331)) (node (lf 499745) (lf 117661971955796) (lf 499745) (lf 499745)) (node (lf 123709622460577) (lf 8781695123058330501190) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 5436088337) (lf 3375433) (lf 5436088337) (lf 5436088337)) (node (lf 128104984289447) (lf 123156577386536) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027432139) (lf 17047535718) (lf 14027432139) (lf 14027432139)) (lf 1908841)) (node (node (lf 84023517546408279848181766) (lf 3506539) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16040452263) (lf 112162266251316) (lf 16040452263) (lf 16040452263)) (node (lf 14564368595) (lf 7305766411889671651336) (lf 14564368595) (lf 14564368595)) (lf 132507192090799)) (node (node (lf 981886983952629915) (lf 123154362794056) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 135802505322647) (lf 8486466146488078221370) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825608357357895706) (lf 7305631313796454940698) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 7986798647))) (node (node (node (lf 1155085) (lf 3195173) (lf 1155085) (lf 1155085)) (node (lf 55528894341157) (lf 8855247889082935050268) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687883331) (lf 131955623329876) (lf 56630687883331) (lf 56630687883331)) (lf 1053968771944571042)) (node (node (lf 82814444134824463330082835) (lf 3342673) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129204361732267) (lf 100067101294636) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448519) (lf 936830094608564244) (lf 14027448519) (lf 14027448519)) (lf 132506789404841)) (node (node (lf 1677910037) (lf 3473779) (lf 1677910037) (lf 1677910037)) (node (lf 132503030849709) (lf 8486484157588052852788) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441748167) (lf 666609713080860684) (lf 119311441748167) (lf 119311441748167)) (lf 9372022478413690945710)) (node (node (lf 720662262378037388) (lf 15301927012) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1531963) (lf 954875276826345544) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 936842186350477348) (lf 6510321741) (lf 6510321741)) (lf 892989)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10671579287) (lf 6862945483724127797272) (lf 10671579287) (lf 10671579287)) (node (lf 499771) (lf 15301640264) (lf 499771) (lf 499771)) (node (lf 122610245099727) (lf 7969849215037097885734) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 385041) (lf 3211569) (lf 385041) (lf 385041)) (node (lf 127005875364007) (lf 8486529180390187106332) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 1144037465284935770) (lf 57730333745161) (lf 57730333745161)) (lf 65427854647335)) (node (node (lf 86321931657363) (lf 3277151) (lf 86321931657363) (lf 86321931657363)) (node (lf 90673421238059478307651596) (lf 8634103141776224976940) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085573325) (lf 999907976779907142) (lf 123709085573325) (lf 123709085573325)) (lf 130857656139978)) (node (node (lf 88520954912905) (lf 954846692946640920) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550856883) (lf 1144042960293019700) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 7969903243938975268876) (lf 1777753) (lf 1777753)) (lf 132506789224625))) (node (node (node (lf 1155205) (lf 3162383) (lf 1155205) (lf 1155205)) (node (lf 123705863954589) (lf 10201137176) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200551866543) (lf 1144037464345411660) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332689952801) (lf 8781541988576371720240) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1433759) (lf 3309887) (lf 1433759) (lf 1433759)) (node (lf 57727112241161) (lf 1144013272673321000) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314784459) (lf 131956428636256) (lf 129207314784459) (lf 129207314784459)) (lf 131407143526567)) (node (node (lf 7822122132367603810436) (lf 3359079) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468971) (lf 1144016572013559860) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 7969660047360073564168) (lf 14698586323) (lf 14698586323)) (lf 62129856929895)) (node (node (lf 87421711769747) (lf 11543830572) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228309043) (lf 1144042960427237430) (lf 4228309043) (lf 4228309043)) (node (lf 123709622493337) (lf 7969930269934786052116) (lf 123709622493337) (lf 123709622493337)) (lf 2023651))) (node (node (node (lf 79791760605869320014209030) (lf 3244315) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 2886000675) (lf 17046896664) (lf 2886000675) (lf 2886000675)) (node (lf 5570617411) (lf 1144037464882282580) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 8781623070961850581072) (lf 1859683) (lf 1859683))) (node (node (lf 11879456909) (lf 3162443) (lf 11879456909) (lf 11879456909)) (node (lf 127555161366694) (lf 1144042959487713320) (lf 127555161366694) (lf 127555161366694)) (node (lf 1695823) (lf 17047617648) (lf 1695823) (lf 1695823)) (lf 62129454243913)) (node (node (lf 118207768879251) (lf 3285391) (lf 118207768879251) (lf 118207768879251)) (node (lf 3288719405) (lf 8265096207105371308084) (lf 3288719405) (lf 3288719405)) (node (lf 1761367) (lf 7969885227341442498568) (lf 1761367) (lf 1761367)) (lf 140203773485287)) (node (node (lf 18143888236565) (lf 13691314252) (lf 18143888236565) (lf 18143888236565)) (node (lf 1107989974220161174) (lf 123157785346106) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122610245001371) (lf 7969849208440028119066) (lf 122610245001371) (lf 122610245001371)) (lf 17114783927))) (node (node (node (lf 81000834017446539126980612) (lf 3227943) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88255274378863047984037892) (lf 837755297430192156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848774) (lf 119861129461846) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 107598678076773038304280612)) (node (node (lf 14161191059) (lf 3473749) (lf 14161191059) (lf 14161191059)) (node (lf 102816082649251) (lf 1080958476085690412) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972619) (lf 792721503602212896) (lf 14966972619) (lf 14966972619)) (lf 131957033566376)) (node (node (lf 1677910025) (lf 3449251) (lf 1677910025) (lf 1677910025)) (node (lf 132503030833297) (lf 1144034164199866420) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881943) (lf 7010429357724455305228) (lf 122610110881943) (lf 122610110881943)) (lf 62129856913457)) (node (node (lf 87971467526284) (lf 1080992562489983082) (lf 87971467526284) (lf 87971467526284)) (node (lf 34638576115739) (lf 1008922871206674504) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241755165) (lf 972881979022753828) (lf 6241755165) (lf 6241755165)) (lf 17114783967)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 14966579351) (lf 810731500642664472) (lf 14966579351) (lf 14966579351)) (node (lf 499765) (lf 139653681070152) (lf 499765) (lf 499765)) (node (lf 140202699612319) (lf 7969930279830390702118) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 385031) (lf 3473717) (lf 385031) (lf 385031)) (node (lf 8486322024707362447494) (lf 126454307012636) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 99135754527527676485877768) (lf 8855473103149164445786) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 108203214755541699262988326)) (node (node (lf 117110136283283) (lf 3375457) (lf 117110136283283) (lf 117110136283283)) (node (lf 96768634470540) (lf 8855491092258906521644) (lf 96768634470540) (lf 96768634470540)) (node (lf 132506252353681) (lf 999917872787210328) (lf 132506252353681) (lf 132506252353681)) (lf 1071985919098699946)) (node (node (lf 720660063086346376) (lf 1080947482513244184) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12550824083) (lf 8264979114614571089974) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348809) (lf 7674539170375017906196) (lf 53332287348809) (lf 53332287348809)) (lf 958563))) (node (node (node (lf 319495) (lf 3293455) (lf 319495) (lf 319495)) (node (lf 123705863938193) (lf 8634031073187070640152) (lf 123705863938193) (lf 123705863938193)) (node (lf 860289795624386718) (lf 126457528238156) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12986944728738600452128) (lf 7674737351848366751806) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1187857) (lf 3522881) (lf 1187857) (lf 1187857)) (node (lf 2751766537) (lf 1053934678895558696) (lf 2751766537) (lf 2751766537)) (node (lf 128657491853515) (lf 128658162139236) (lf 128657491853515) (lf 128657491853515)) (lf 131407143297191)) (node (node (lf 7822230220957885309060) (lf 3211625) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702699) (lf 1026919677798449204) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 7969669054559328321544) (lf 14698569875) (lf 14698569875)) (lf 13503521126143666995246)) (node (node (lf 120407060603027) (lf 12080701492) (lf 120407060603027) (lf 120407060603027)) (node (lf 3691307031) (lf 1053944574500208698) (lf 3691307031) (lf 3691307031)) (node (lf 123159866671256) (lf 8781695095570539806740) (lf 123159866671256) (lf 123159866671256)) (lf 1859763))) (node (node (node (lf 684626317392527492) (lf 3375389) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12013854883) (lf 94568469331996) (lf 12013854883) (lf 12013854883)) (node (lf 15369609349) (lf 125358553464916) (lf 15369609349) (lf 15369609349)) (lf 6913024067)) (node (node (lf 14026940553) (lf 3342667) (lf 14026940553) (lf 14026940553)) (node (lf 127555161366664) (lf 810742495758942252) (lf 127555161366664) (lf 127555161366664)) (node (lf 7449747535) (lf 720652914447876108) (lf 7449747535) (lf 7449747535)) (lf 57731139051561)) (node (node (lf 118209782145171) (lf 3408241) (lf 118209782145171) (lf 118209782145171)) (node (lf 3288702993) (lf 8855392017465150701620) (lf 3288702993) (lf 3288702993)) (node (lf 52232641470535) (lf 8191291192222633558024) (lf 52232641470535) (lf 52232641470535)) (lf 140203773485231)) (node (node (lf 85837127663781805736280084) (lf 1035945571099918422) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 450613) (lf 125356808634426) (lf 450613) (lf 450613)) (node (lf 122060489179290) (lf 8191147090228696973344) (lf 122060489179290) (lf 122060489179290)) (lf 1144050110474928310))) (node (node (node (lf 112711552868493) (lf 3162411) (lf 112711552868493) (lf 112711552868493)) (node (lf 88859811084653856798556166) (lf 10469572636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 126457663250566) (lf 125358687682646) (lf 126457663250566) (lf 126457663250566)) (lf 15638241507)) (node (node (lf 12013756563) (lf 3408215) (lf 12013756563) (lf 12013756563)) (node (lf 1053937981860438178) (lf 8633995055385167888428) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 16040845519) (lf 118755510911012) (lf 16040845519) (lf 16040845519)) (lf 61030076801099)) (node (node (lf 1677893641) (lf 3391869) (lf 1677893641) (lf 1677893641)) (node (lf 8855234388183685070992) (lf 123157382692916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609976631447) (lf 7969660049559096819724) (lf 122609976631447) (lf 122609976631447)) (lf 13577312605488510992464)) (node (node (lf 4228128799) (lf 16107233392) (lf 4228128799) (lf 4228128799)) (node (lf 94905178124558541550665754) (lf 1008923970718318664) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001951) (lf 936859778536783908) (lf 53332690001951) (lf 53332690001951)) (lf 17114587327))))) (node (node (node (node (node (lf 548869) (lf 1148553160883421374) (lf 548869) (lf 548869)) (node (lf 4228112407) (lf 6641530511643681980440) (lf 4228112407) (lf 4228112407)) (node (lf 105015911211163) (lf 14630469704) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913148743045081579550) (lf 999917870841004068) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 774704907479523460) (lf 3326251) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 100616656707747) (lf 116558702215196) (lf 100616656707747) (lf 100616656707747)) (node (lf 44535120453641) (lf 128657222615126) (lf 44535120453641) (lf 44535120453641)) (lf 61029942616135)) (node (node (lf 29139004497941) (lf 3359067) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941055131685) (lf 8855392013067104190508) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 936845487368699952) (lf 62127843418185) (lf 62127843418185)) (lf 109412288176133265261412394)) (node (node (lf 5972893705) (lf 3539325) (lf 5972893705) (lf 5972893705)) (node (lf 3691421747) (lf 125356405981236) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 7674539165976971395084) (lf 135804116066455) (lf 135804116066455)) (lf 16175194345))) (node (node (node (lf 872488965) (lf 3260681) (lf 872488965) (lf 872488965)) (node (lf 2214830105) (lf 1144013271599579160) (lf 2214830105) (lf 2214830105)) (node (lf 4094009373) (lf 117661435084876) (lf 4094009373) (lf 4094009373)) (node (lf 9371954918371161194654) (lf 8191291210914331230250) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1187975) (lf 3391803) (lf 1187975) (lf 1187975)) (node (lf 22542605918217) (lf 6641602578033813061672) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979639883) (lf 131956025983066) (lf 58829979639883) (lf 58829979639883)) (lf 135805726957799)) (node (node (lf 117108257235077) (lf 3514795) (lf 117108257235077) (lf 117108257235077)) (node (lf 1433647) (lf 100067638165556) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670224) (lf 5460866824533992112136) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 7584194661)) (node (node (lf 972865490711117960) (lf 85770967253020) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3557072917) (lf 116560447045686) (lf 3557072917) (lf 3557072917)) (node (lf 48933972287513) (lf 8781370836397368541204) (lf 48933972287513) (lf 48933972287513)) (lf 1007715))) (node (node (node (lf 1630343) (lf 3211543) (lf 1630343) (lf 1630343)) (node (lf 1008894837821505680) (lf 119856968712216) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 516129) (lf 17047322700) (lf 516129) (lf 516129)) (node (lf 123710025113761) (lf 8191327255104513048646) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 3288473609) (lf 3260743) (lf 3288473609) (lf 3288473609)) (node (lf 57727649128457) (lf 117659019165736) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947084) (lf 128658296356966) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9076843046387410583718)) (node (node (lf 84022336846697872777953286) (lf 3391851) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226795) (lf 8265060178308352278580) (lf 12819226795) (lf 12819226795)) (node (lf 12544308436063486623764) (lf 7010510420318724866056) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 132507192090855)) (node (node (lf 120409073868947) (lf 12483354682) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642841239) (lf 8855392020763685584954) (lf 105015642841239) (lf 105015642841239)) (node (lf 50033349713947) (lf 7969849206241004863510) (lf 50033349713947) (lf 50033349713947)) (lf 958517))) (node (node (node (lf 221195) (lf 3522845) (lf 221195) (lf 221195)) (node (lf 29140078370853) (lf 8412526031313100505116) (lf 29140078370853) (lf 29140078370853)) (node (lf 15302557828) (lf 8855491114249139077204) (lf 15302557828) (lf 15302557828)) (lf 15772475619)) (node (node (lf 1204243) (lf 3178833) (lf 1204243) (lf 1204243)) (node (lf 90068884532267569981440010) (lf 8855247897879028072492) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 936825696159399948) (lf 7449731143) (lf 7449731143)) (lf 13282160193960214593576)) (node (node (lf 7896026205551489900678) (lf 3359091) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7583703057) (lf 1144031965176578100) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038939215151126) (lf 5534689831825006821388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8855513644349823500462)) (node (node (lf 88521223397517) (lf 1035953267681312868) (lf 88521223397517) (lf 88521223397517)) (node (lf 434201) (lf 131953878499386) (lf 434201) (lf 434201)) (node (lf 6241869901) (lf 7969885240535582031904) (lf 6241869901) (lf 6241869901)) (lf 1007709)))) (node (node (node (node (lf 286739) (lf 17047617760) (lf 286739) (lf 286739)) (node (lf 10805829783) (lf 8633778871607937433624) (lf 10805829783) (lf 10805829783)) (node (lf 104466155389082) (lf 15033172040) (lf 104466155389082) (lf 104466155389082)) (node (lf 123710025162959) (lf 7674611237864660615206) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 918828892453707908) (lf 3506477) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 127005875314855) (lf 8486484144393913319452) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333810761) (lf 17047404630) (lf 57730333810761) (lf 57730333810761)) (lf 61029808365607)) (node (node (lf 46732801187861) (lf 3490139) (lf 46732801187861) (lf 46732801187861)) (node (lf 59926403964965) (lf 119858310889516) (lf 59926403964965) (lf 59926403964965)) (node (lf 101553310987325458780586000) (lf 972881981371777086) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 131407411962027)) (node (node (lf 88520954929289) (lf 756688302966505483) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550840499) (lf 1144040761269731380) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 7969714092754625363980) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 132507191877809))) (node (node (node (lf 10000343173) (lf 3195149) (lf 10000343173) (lf 10000343173)) (node (lf 6509830161) (lf 963853888912949272) (lf 6509830161) (lf 6509830161)) (node (lf 105015911309487) (lf 8412724216084984234060) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 8781695107665167712298) (lf 1843297) (lf 1843297))) (node (node (lf 1302663) (lf 3522875) (lf 1302663) (lf 1302663)) (node (lf 57727649128487) (lf 94569274638376) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291233317385788735498) (lf 126458870415456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 135805324288167)) (node (node (lf 117110136348821) (lf 3457381) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 8412553066105004310580) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 5534689829625983565832) (lf 6107603027) (lf 6107603027)) (lf 7315693613)) (node (node (lf 85231410240267290920763402) (lf 11275395112) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12148162708) (lf 125356540198966) (lf 12148162708) (lf 12148162708)) (node (lf 123709622509781) (lf 7969849205141493235732) (lf 123709622509781) (lf 123709622509781)) (lf 811059))) (node (node (node (lf 79791760533807327459983364) (lf 3326231) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2617548835) (lf 128653061865496) (lf 2617548835) (lf 2617548835)) (node (lf 401441) (lf 8634058127770183745620) (lf 401441) (lf 401441)) (node (lf 15101272225) (lf 8191291228506517274698) (lf 15101272225) (lf 15101272225))) (node (node (lf 5436219409) (lf 3408201) (lf 5436219409) (lf 5436219409)) (node (lf 128104447402121) (lf 125355600674856) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758980237) (lf 131957099724906) (lf 13758980237) (lf 13758980237)) (lf 62129454243941)) (node (node (lf 84023517546408279781031942) (lf 3162479) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040583343) (lf 1144026467618357300) (lf 16040583343) (lf 16040583343)) (node (lf 14295916693) (lf 7674701293364533772296) (lf 14295916693) (lf 14295916693)) (lf 132507192058031)) (node (node (lf 981886983818403986) (lf 126452897726536) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 135801968320663) (lf 117660227125306) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584816600607743361050) (lf 7674566195271317061658) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 7986667575))) (node (node (node (lf 42334217805837) (lf 3309861) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528357404677) (lf 98966515908636) (lf 55528357404677) (lf 55528357404677)) (node (lf 98530627489893313900199942) (lf 1144046260975435860) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1876069)) (node (node (lf 10134659219) (lf 3375445) (lf 10134659219) (lf 10134659219)) (node (lf 102815948431523) (lf 102266124582956) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 936831193717538838) (lf 14966989007) (lf 14966989007)) (lf 132506789388457)) (node (node (lf 18143619768329) (lf 3506547) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030849705) (lf 8634058110177997701172) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441748119) (lf 6124985642184786214924) (lf 119311441748119) (lf 119311441748119)) (lf 1974385)) (node (node (lf 87971467575444) (lf 15436144742) (lf 87971467575444) (lf 87971467575444)) (node (lf 34638710399003) (lf 1008918473160097864) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510321693) (lf 972870983906312228) (lf 6510321693) (lf 6510321693)) (lf 761917)))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 1106053) (lf 1106053)) (node (lf 12819095707) (lf 756688305114120216) (lf 12819095707) (lf 12819095707)) (node (lf 4094124085) (lf 15435874376) (lf 4094124085) (lf 4094124085)) (node (lf 140202699612375) (lf 8560145025396877279270) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 647185) (lf 3309873) (lf 647185) (lf 647185)) (node (lf 6715398561535624495238) (lf 8855464061865049227292) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12101532535098593321030) (lf 8486529214475047567450) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 108203214782563847118798918)) (node (node (lf 117108257235091) (lf 3293535) (lf 117108257235091) (lf 117108257235091)) (node (lf 90673421238057828838834188) (lf 8855464070661142249516) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132505178595533) (lf 972891876573773904) (lf 132505178595533) (lf 132505178595533)) (lf 130857656139946)) (node (node (lf 119307817394325) (lf 963853892201398296) (lf 119307817394325) (lf 119307817394325)) (node (lf 12282388643) (lf 131953475846196) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 8560262104693537964044) (lf 53332287348821) (lf 53332287348821)) (lf 16174948529))) (node (node (node (lf 1220741) (lf 3211535) (lf 1220741) (lf 1220741)) (node (lf 123705863954585) (lf 139648177864728) (lf 123705863954585) (lf 123705863954585)) (node (lf 140200551866527) (lf 8634103159368411021388) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332287299617) (lf 7969930285327948841008) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1695903) (lf 3350935) (lf 1695903) (lf 1695903)) (node (lf 3288670245) (lf 100066832859176) (lf 3288670245) (lf 3288670245)) (node (lf 129207314800843) (lf 17047486560) (lf 129207314800843) (lf 129207314800843)) (lf 127008828350631)) (node (node (lf 7822230220957885309074) (lf 3424615) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4228243495) (lf 918833285130944564) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 8559955857719852957704) (lf 14295916691) (lf 14295916691)) (lf 62129856897103)) (node (node (lf 102815008792731) (lf 98965106786356) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309031) (lf 131953610063926) (lf 4228309031) (lf 4228309031)) (node (lf 123159866687700) (lf 8191327227616722354196) (lf 123159866687700) (lf 123159866687700)) (lf 2023635))) (node (node (node (lf 92919001325701) (lf 3277083) (lf 92919001325701) (lf 92919001325701)) (node (lf 3422871587) (lf 6862945485923151052828) (lf 3422871587) (lf 3422871587)) (node (lf 6644359235) (lf 8486529211176512684116) (lf 6644359235) (lf 6644359235)) (node (lf 6913040483) (lf 8560289163674697580624) (lf 6913040483) (lf 6913040483))) (node (node (lf 14026940557) (lf 3195211) (lf 14026940557) (lf 14026940557)) (node (lf 1044931881915957384) (lf 131952670539816) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436465227) (lf 972852294557827080) (lf 5436465227) (lf 5436465227)) (lf 57731273269289)) (node (node (lf 100615985504407) (lf 3309935) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288703017) (lf 8412670159695316156468) (lf 3288703017) (lf 3288703017)) (node (lf 52232775721031) (lf 8560181037701221892104) (lf 52232775721031) (lf 52232775721031)) (lf 131407411994831)) (node (node (lf 18143888236557) (lf 14228185172) (lf 18143888236557) (lf 18143888236557)) (node (lf 1107986125593821334) (lf 8486529196882861523002) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 120410684874907) (lf 972865486348124192) (lf 120410684874907) (lf 120410684874907)) (lf 16577781975))) (node (node (node (lf 112709673787525) (lf 3260711) (lf 112709673787525) (lf 112709673787525)) (node (lf 1368103) (lf 7822257242551085383708) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 1144034166481567830) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13134604255219359170596)) (node (node (lf 10403111059) (lf 3490133) (lf 10403111059) (lf 10403111059)) (node (lf 129205167055019) (lf 11543314476) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714443) (lf 936836691678330912) (lf 16040714443) (lf 16040714443)) (lf 1925227)) (node (node (lf 48929945346057) (lf 3187075) (lf 48929945346057) (lf 48929945346057)) (node (lf 132503030800529) (lf 8412724202890844700724) (lf 132503030800529) (lf 132503030800529)) (node (lf 135804250415303) (lf 7305577262904345001996) (lf 135804250415303) (lf 135804250415303)) (lf 62129856716849)) (node (node (lf 1302559) (lf 15704580202) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 1026937269984591944) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 972886377069330468) (lf 1826911) (lf 1826911)) (lf 17114783935)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 14966841503) (lf 7822230218754297856024) (lf 14966841503) (lf 14966841503)) (node (lf 499757) (lf 16107044936) (lf 499757) (lf 499757)) (node (lf 140202699579599) (lf 8191291208715307974694) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 385055) (lf 3522869) (lf 385055) (lf 385055)) (node (lf 8486322024707295297670) (lf 128653330300956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532535098593320968) (lf 126458467762266) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 108203214782563847118569510)) (node (node (lf 86321931657349) (lf 3408225) (lf 86321931657349) (lf 86321931657349)) (node (lf 11812577450) (lf 128654404042796) (lf 11812577450) (lf 11812577450)) (node (lf 1080987069898670284) (lf 1044953869060997208) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 7584194667)) (node (node (lf 7969714099905612644488) (lf 10200743943) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 6863008549520194945170) (lf 102266795671606) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287348761) (lf 7305631310497920057364) (lf 53332287348761) (lf 53332287348761)) (lf 958547))) (node (node (node (lf 581639) (lf 3326223) (lf 581639) (lf 581639)) (node (lf 123705863905425) (lf 116558433779736) (lf 123705863905425) (lf 123705863905425)) (node (lf 1144019321196232862) (lf 8855491109851092566092) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 12986944727638820388896) (lf 7969885257028256448574) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 1140957193) (lf 3547567) (lf 1140957193) (lf 1140957193)) (node (lf 7046766629) (lf 1080956277062434856) (lf 7046766629) (lf 7046766629)) (node (lf 128657491869899) (lf 1144042963514245220) (lf 128657491869899) (lf 128657491869899)) (lf 135805189808295)) (node (node (lf 1237015) (lf 3228009) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 1053941275965325364) (lf 11879702695) (lf 11879702695)) (node (lf 981902380739747986) (lf 5903651732698609958920) (lf 981902380739747986) (lf 981902380739747986)) (lf 110620845065368920025317422)) (node (node (lf 120409073885339) (lf 139650057429044) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307680295) (lf 12482838586) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794139) (lf 7969714098252183502870) (lf 1794139) (lf 1794139)) (lf 1728691))) (node (node (node (lf 756683911430455428) (lf 3391773) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15235080355) (lf 6862999529118679597084) (lf 15235080355) (lf 15235080355)) (node (lf 15369674885) (lf 1144039663905570900) (lf 15369674885) (lf 15369674885)) (lf 6913024035)) (node (node (lf 11879587985) (lf 3375437) (lf 11879587985) (lf 11879587985)) (node (lf 1400875) (lf 7527082324569524437036) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 76974068629516) (lf 5302214727) (lf 5302214727)) (lf 62129453998121)) (node (node (lf 118209782210711) (lf 3441009) (lf 118209782210711) (lf 118209782210711)) (node (lf 7583703085) (lf 116560312827956) (lf 7583703085) (lf 7583703085)) (node (lf 65427317907527) (lf 8560226073697495678984) (lf 65427317907527) (lf 65427317907527)) (lf 140203773452495)) (node (node (lf 85837127663781805736280076) (lf 14362402902) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 3691421737) (lf 1144039662160740410) (lf 3691421737) (lf 3691421737)) (node (lf 120410617757850) (lf 7305766425083811184672) (lf 120410617757850) (lf 120410617757850)) (lf 1007723))) (node (node (node (lf 95118293049477) (lf 3195179) (lf 95118293049477) (lf 95118293049477)) (node (lf 88859811120682653817520134) (lf 139648446300188) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 126458200121478) (lf 1144039664039788630) (lf 126458200121478) (lf 126458200121478)) (lf 15571132642)) (node (node (lf 14161240211) (lf 3424599) (lf 14161240211) (lf 14161240211)) (node (lf 1053944579064430763) (lf 8855355984270085161004) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8781650092566125297862) (lf 127551604064292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 61030076604459)) (node (node (lf 5972893717) (lf 3416479) (lf 5972893717) (lf 5972893717)) (node (lf 1080961229026328720) (lf 1144037462734798900) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118211661586583) (lf 8191020978444014092300) (lf 118211661586583) (lf 118211661586583)) (lf 13577312605488510992432)) (node (node (lf 6375612447) (lf 16107044875) (lf 6375612447) (lf 6375612447)) (node (lf 94905178124558541550600218) (lf 1053959967663112264) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232909938767) (lf 972888576092618788) (lf 52232909938767) (lf 52232909938767)) (lf 140204310388959))))))
set_option maxRecDepth 524288 in
private def p46588 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2084424804d1faa051a7ebc7770a213f5615083b3052d3f4e0348f6e9fa32304410481b807201ac40d8fae9f9f214c4614fa788a63e9a791cf2301493f361988f289f9717d47424ca181c63f1a604cca108d630227e4c8c311af25e446b4fc7867a02ea7e2c039014a20d44bb882100a200147d14fc386ea02ea7a8c0a51ea20522462c0a5106a20e44bb897310422314027800708dd3f061e484429d4f3a9c2894fbf808a0cfc05d4fb98406019c7dc4fbd8c5e144a7ddc3c11e753ee60758fb787823dba7dac02700e93ece31786049f5f135c01c84531f5d3ec601c8faf890e11c27d5cfab01493eb647385109e673ccc0524fab90722094028483f907e02927d4c03902de05227d3c6ff095d206601c88189f4b20d40524fa39e5a09f27d0c1751e753e567ca80a492d325fc4b487b29f3f1e541c04f9d80720a9c015804c9f3705bc06282ad06563cea7ccc6350a253e5e05480b50e863d663b783809e7700e47ac891910f209ec00780051e753d6601c8829109a3d62791cf2305013e5641d88b392aa22ca79fc015014a3cfc40a4885923222127c9c043043a15d40b148cb916e232a7c8c78b07013e3e48c8858906f20dc0524f4187ee02947a081ae9d4b02942898ea5106920c641288309f1b03ac0a342e387ee0b8a7c5c5e30a6217e42e54f89868210fa7c3c06905c528f610b83da914f25fc4534833910a24644194a0f941e041c0858a84941f28f40878a0e9f0b0cfc14b490992fe24227c1cf53110120f641e80a491e325fc4784f8185160f4a7bfc28f07a507ae06981ea9efb063c0304f7b89e202ea7bcc4fd0c512076068881c9eef0b9443fc0a51e7e21fa43ec97710f93dd6320858e9ee7095434982829ee325cc43a482592e620927b7c03b014a3d440a74f6d819e0292452c98911493dae070864d0491225643f889506d120be4bc882e9127224c1b44e858f661fc474289669ed319d479ac7b31e6a24a27b0c069007a09547b082e510e63d3e4bc887e9e473d3c43a4871807a3d8240ec02d010d206e46580a5103a20fa409c87110f2204c40d882111923c8a7b3c8390149206605288351072204c40c8821118a3c8e79180509ecb25cc4624f6390f224644644f6184aa09f27afc4530ac211da7aec1751e493d6e01d80c7058605d405288351072204c40c882110923d660268003028d22564bc88949eaf13ac05d4f559ea202927a6cf4d01493d4e4b988489ea321247a7c97310713d3641d8ed1028d225e40d88969e47001c23841eb83d63c8a422c97710893d2e01d802b018a05bc792c04d014a3c94410485792aa215a79bcf3710e13d2610081469e8f010402e4f4592ee21c202dc04100b5214e4bc8852918325dc4604f43814a3d064298f3f92f220da434c81310d208c2799cf3310793cf607781609097212c4aa88769e77051c0268f39908a3cde4bb88209e6b26244b34f3384f63cc640d88789e5f0d2c1eb494792fe251a796c879014a206c41e4f2b868e0bfa794c25504f53c9e07b81d0912702944498f2592ee20d2791c033010d0186020806092c31dfc40fc81f12c13a660188e989e4313e43164f1f84ba097c3e04f1d82b60f5a78dc1ab03b93c660908f149e2f1f2c23585629e2b0e341d64f13843e10fc05c862a9e0f1fc431e8f0712f93c46784863a9e1f0484786c38f07593c2e31c8f0991e23c1e4bf891e9e0b08e409181ee9e0714cc2d88f018246154a77fc38f02520eb24b5c59d08d6392a483c96b0f65218643088f392ea23ca42ec9071312217277ec0fd0f813bee487892711593be64778ef79312241a77ac0df06f13bce3d9890b12ea25aa778c56311de23ee4c488fa9ddf1034207839b05f9226e4ba889a9ddb00843364eeb80f608f40f84ee984c60d2417e4ee7868e0bea294c34505f9147e28f80ad0a513b963e285990a5a150a771c01908c53b862c1857b02013b7e27984be9aab03bc0994d539aa6356c2428d549aa73b5c6af84891aa53b761b48edb90e225dc4494ed9815a02dc1214ed7891e120c6ab4ed5808e11f43eb847a9da7231c768c95510953b3e23e86ad8d461ab43e04ecd871e0eaa765c0b300453b263938ec78f8619ec762c7f1125a25d44c0458b8fae162c761c04709e611f2760c04709e611ea75fc4f5097d3ace02080e11d653af627e80ba9d7703d429f4eb98f6a1eec2c64eb78426189275ac0d900823ace0cd805c922325dc488424b814e02bc1234245849602a41224eb18c8e3abe27785269d5b0e04755c0b5048d3aa606f837e9d4f2304752c97711cd3a8e3e886f09d430d0c3b545918b221edc2c54e9f8426090274ec4ed0c4f011c23e46238c4e02dc3114e9b89da149a74cc04101ba017a74bc2130c8e13bc3144e95808213b423e4e938082037402e4e91899a13ac25c4e8f89da11ea746c57d0ad60682745c5e70fc212943918e898b923a1e3f889071d0b26244bd4e8386920bfa740c25b05f524ae4bf892a9cff0c4c73ec7f1111a258c4c14e7b8f7e1edc14783d69cf31f842f384a50b9d39de35e8e669ceb178c2e54e7381ea03fc0f74e7181fe072a737c537004539b63958e6b86be1e12734c7e3071610ac20a83fa9ccf096c1a2829e9ccb178c3f085f90a621722731c59d0a0a396a730c7290bda131272fc35f0e560c4a72ec5070a1630ca72dc46b092d) (q (ReplayFast.packedGroup 6 0x722831c0db0062418a83bc16102d215d40d35075891e1b92839c1c9039a03fc2ec5071860e094444a506f90420142799c067007a0cdc1018f329ebf0cc412a83f707823d7a836c66b00451ae635986b90f8141ae1a0837ea0d3232c2374f4180d20ccc7a0487f80d20ccc1fb887ea0cf3d3c17350659e6e09f2831c2d100bd41867c182e69ebf3d7c173505f849e3e7479b827aa0bb0e341d54f9f81c63e7a82dc043043602ea82ccf45209d415e41588ed0a2541561de8146a0a71dbc39f505186861e2c1be504f876e3f327f1c0431fc541364068380a09702e429050498b7e06ca823c3f7040606ba822c43f0882410e1ca8410a0830d0410f8fd89d7b087c75e503f826a04f407983aaa07b036c7a3503b8e9602ea81cc8b710f540de0778168a06b207c4204ff18436010c7f850338d02189a818c0191e8d40be27e9020a05b13e480d502b87660a02814c32b0d121dd439f4ebd869e3af2813c3bd1e9240964258280a0471ddc3a05021900a404280fc3bd1e9140761c483faa037160c23d50198ae211ea80ac927107e20844659014a02f124402a501580a2001c2374edd86561a243ba8edd04f9404e2b0814e9f5b249c7d65011869e1daa807c3b3087940362aa86810901402e402862ca0132094028500789f6189a7afcf5f1101401610d900381de0582800c8bd0fe13ffe1a78ffd89f602ea44ac329112a0b927fdc34f0ff610fa7fccf7111d53f76402834f08813ee676286789f6b24044b34fb1908a3d227d4c0d100bd3e9e1f6843c9f4b05f40264fa39e7201327cdc04d1e723d227ccc34f0ff611027cbc97d124a18e27b9c0e10a413d86472897c9ebf3dc47e643d982de3d221e8c3d10f720f627a5cf6308e120e602288388bff082c2ff4f2389d23e5a76bc03d1f453b3e01e8f229d5b011c767481b89be206a409c03f102539d60fd8f4a8b17162c2c64875807a21d2171c06905c5398626d8f989cbf01ac7d34d5389d2181a4c4c3371f71261e01f8f72930b13847af49838d9a354a4c0c0df1d592126023884892ff011c7ee497b83f63ea24bcc1fb1f3525de26c8fb092eb01947da497386623d824b1c4911dad014601c8050809b00e402640538072014a027c039009d015601c80548e171f7c38547078fbe1c1a384c7df0e111c163ef87048e071f7c38145cd8fc217322e4c7e10b9119de3e186768cf31f0c33c41af80ce06ba13dc03d04f501d6032807485cb01a417241b180ce06c20d9c067036511ce01f847288e300fc238407180ca01c2255c06b095511be01f846e88ef00fc23b4475807e11d213fc03d04fd0a0e01e828284fb00f413e4281807a0a020a7c03b029d052601d8148829700ec0a5414d807605320a3c03b028d12a603584a8895b01ac256407380ca01ca4acc5091cc10ea63e383a88a8f1f142a3454b8f8a152a2a4c7c50a9115163e2854485cf01a417344af80d612ba1fdc7e307f5173e3f085ce8b971f842e549578fc239d2200c7e308010ffe3f183fe87fb1f8c1fe45438f8a150a4aac41f1cbd19ee3e1867a8ce71f0c33946758f8619d2483c975120d24de4ba893691ff25d447f48d192ea2342496c9751259253e4bf897a91c325fc470485f92fe217a00ac973002924fe4b9893e924f25dc7d2481192ee204246ac977129d22fe4bb88d481db22fc07648bd917e22f2457c8bf115d227e45f889e912322fc4484867917e219a492c9271249243e493890e9203249c48048f7924e23da472c92711c9219649388649297258c4a5493992c624e2471c96311c5234e4b188d2925f258c49748179312205a4a2c989128924d64c48934916f22dc4ac4943916e250a48dc8b71235241645b890491db22dc47649199232255a4a0c9191281228e48c88a290df2464437491592aa2452481c955120522864aa88a090d72554435481592f22052436c97910d91fc64c387f092fb26143f8497b92fa1fc24b8c97b0fe125be4c187f092db26043f847b392e21eca4b3c96f0f6521064b687b2902f259c3d940ed908203b200ac8170029205640a80149023204400a4fcd807a3f327a4c0eb00763d227c2c0451f093e2e3f08f8a9d1f011c7474e9b81ba3a6a758c0e11d6139de0228e76852f011414b429f808a0a7a14dc04505350a660228298853b011414e4161808605820b3c04302cd05a6021816880c701040314165808605920b1c04302c511fe023847e88f7011c23d4ff780623ad2733c0451ccd3fd6404862a9fe700b40688f469fe30d3c7bd4f3d841e010c0c48f3c9fdf08ec407488d92c622327f6c6630e353e56021820f031e058202ec043031e036402e4f8d840600f41e08f8c88fb007423e45ff8bfe053c42688b5085917fe2ff8f9508593fae32685269f4319141224481808e1202794c2ad1e513e3e314862b0a72177a7b6c0e10a4522d648c88b49e53031c7d048799f1e21e246ec3bd1e7521d619b820307ee3ca4216887512e622c2434c8b711b921464bb8850906b032c0358f6d0c6e21a441a4fe984323f627f3c01908cd017e020805e9fcb0e2420b8e849fc7083c05d4fe182a6040243fc87f05cd3f7e0188e928b8f0d243b645c18b8e1704742483b89f21b2a052c83b01493db626b8f6c9fbb038c7edc4ed01753f660718fd589de02ea424c2d100bd20e601c80a5007220d441c897712e6) (ReplayFast.packedGroup 6 0x4242917c52d1e2d27264e4810f134d05ee021804102f548b639391bca45714b42a149db834a068c090824a939b27342cb85a3139527364e6859913b5366602380430a66163a69cc1791a7105ee0be8d9902f605c46974d99808605f40208d3902da34ca0bec18102fa05d46cc52298506212c0a749a9837e07ba4c6c9a91319489e022804308660e541ed438d808a010c1c683d69f6b1f2c7da8f16a44b14b478b863911f62472911c827118e121c2378007009d488612d918d06e60bf290fc17500aa3ce40a6521d86563b5a46ec17511b9204e409827ca4371eec3df8264a4330c0c90bc395081948561279213867209f2804c50f201223aa908c03100c1483e7658626a41b02dc05681910491482e3ab86670d813f061a58fc0a41302b405588050ed9481e26784b88ba7174c0e852059e3e0a5a901c5c503654806105833b085947fe10080eb029d47f601d8209107947ee0538037004547e60c48162a3ef0cc414151af806e1192443c0fb0afe05a21b2c207029d0d86258861486b301ac37f825506b23b5c13e897310f60d8445b873e86b30d6417288871e9e22dc41b83650e7d0d661ad8359235e1cfa541c3e907ce2aca51dc4f70e1a12ea511c96f12961c0a505c94b121926564ca8a231416042c5414a23820e043c51d49959446299c0848b56931b26344ca810f132126a68fb89a5021626a28fbc109020e26e28fac043017547ce02280baa3e31cc426251ef8a6647b63ed87c0a3d7196433951e982b61f6c8f3c5390bb23b0c2c951e58422450287ec7270bd6168c36c90fca3c71eb433c51e1898a477e4728930a3bb198c1768716a3b725bc47184caa3b31f6c2c451d78966134a8eac5ed1ec225628e9c7350cb61c0a8e8c0850641473e0f188610a9147362da90fea39700d404751c986a61dfa8e3c92d12bd41968328050a38b17dc31e51c38f9a196c74251c18a0e1df28dfc5091f2d46f68a2863aa377259c8dcc8f70a8546de3de83aaa36b048c0f9489d925e22728d9c10303e546c62d790e8a35f246441e41e18fe2219c0f051ad8cb219d28d5c6cd0cfd46a62528702a34f12942e451a58b4a468e2978544a3431f8c881519f8a6a177a8cec02700991a8635087c0a33725bc40f877c92c325844b7519992de465e4978672a32b252c382509389be424a864d0c90e0946063f184192301464e4b7881f0f014646394897c9b0f076c0ea8d86a19f433c4b6518fa206150a6c7c1d91b1d46361a2825b0531462e79c8146a31300d404547a38f461eb42b1518782b614cc8c2c58d0b1e460e27c8626a3031c94170897122ff22941fd517d84c2098c3e0517b873645e63e08263082145de034832910793f2626f845308ee3f2425751758c8a18aa292c0e30a49204601e824f102145ce27184530d2611da8b8c69308e945be0758f50a2db445425f516b80d613844935169866e082c7b34273854e093c139417782ee05328b3c6310c09459610b84070391458e06f82110175458606f915f842602ea8aec4fb0901456e393911ca2a7010c8a951598a7243428abc6590cf1421e843846ea2ab35f40bb8d66a2a7011c2c8515181c2034c6bd508f89b2121c8478474a29f1bfc838514d890e11d28a5c6bd053d452610080eb035d451e4188070a28b24944be51438dfe1d028a0c347017544fe38b8edea27b03a40758d68a27703f40e84f5180763d4289cc251061a3e1a89bc7d90f8144d605680ab100a1da2899c32904a20c1c172513189ce1a1c238512f817202b414c912d8036017a895c21501ee05a2894c571224f13e42404f5583f63d540a65125842e101c1a3843c8707101c773437b870602ac1bd5123810a07d2890cb9715661b6c5c3511f884229da88ec6570ce9446e29685970a89446649a89289ed3195c7b4511782420eb288ac5390bb504f607881c8826f04f400c813690bf217c48f5113868e1102888c60b0975443e4968948a21b0214192510b86be142c36c910992de207c3c2510781ae022a882c035099e118a881c8f712f944062f1863aa1ff14d42a9485d90ba429287ec8f1125619cc3d68542a1f7021487cc1bf03e543de470891e8e0f25c44a28706a1eb056c879c7db0b2543c63ed83d4a1df23cc2a550ed92de252c38450eb8f7619fa874c5330aa522264a28888a1cf06fc872c4b50bbd438e3ed815b07a943861798410a1bf17dc2ed50dd91e622a286dc6630e29436625a85d8a1af21944be50d5923e18e2869c7db02b616c42c650d1837e176a867c8f30a8943361a3843ea197199401150c9928a25c2863c5350bb13f0e1b68fc2a14b179485247538ea602ea862c23d046a02ea861c12f075d43061af8314a17f12d42588766a17b0bcc38b50bb8cc619fa85cc9710712229420050b785e6102a85ac8e3121942ce1c7840aa1630e2420050af825e0ec2856c803081942ae11581dea15313bc28e80baa14f196438450a58a5e173a851c7d3100d428601e88c91eca3cc47b3800b04f9427e03584e3124d427606980baa1371a6484cc9391081425e01a8088a12b0fdc216509388a61234848c471211f3f44028508d842603847ea508b807615844c28ed3029d42263338714a10f3f440275085805a0222841c0f71f29185630a90818a72176283fc21501ee072283ec3b9028d41ee1bc837f0f160b6283cc0fd071e))) (q (ReplayFast.packedGroup 6 0x91a8e7c5f3239d40260649008a0ef087483b4f4184063d0243fc20310fd488e064922291bb0ac446e5169807a45a28b3c4db22cd423e064908ea30f16c48c3508b8412422a84ac33321293b761578edc9e530cac794481b8192206a78dc41b1e3548861a29220a34b17948d25203840a480a93ec72123d509ce0158272a2e3139c8b851638682458a8bac21322e941f6103907c85c70ccc1714e61819a398272fc4df1cbd354e1058d52930f0cd44c34985807e261293cc19b24f9499610c9278a4b7086493251f9841e47e28abc72122ad3f0610d8fc0a3a71c7c8e9515b8d9e456a8a5c34d22953f7610f8fdca23717ac88d484981b621224bac0bf12e9174e10c85d292771a9449d4fa9805a3ea2774c70f1dd13a061a28e809c5338a4848808aa49b1bb4313521f83223b62848c01b20bf0bf405c84baa0431a4c40950198f5a173a7d2c1bf0bb939f60df8e2b8bb61efc2084e29815a12ea713c4fd1c4b0d2405d4e2189f24062707c5090c7137b63e387e3082e25ba6edc26d062d37060df928a9b5339f418a4d49872a0f4a4eed1d91e79274e19f829c918b2314000800d210d272e077801921d2119a4cec3bd2545266e39386729333424413f49938f7a1b1a074c0b301d2264a4cbc0c7102503a60228e0f00823524059801701d20ac44d740e9808a010c6e08e0f008e38840208d49091612340ba8e2513960f44074869308d638ac81089970fb60f5c3df90f3100a268a074ce29008637040228e0f077a01046a48175056226640148da90aa249342338ddb0dd637b406289d320be0ce47154029877a05d415880e90052266c0a3809f01260a0479b804c933700a4158884d1da23cc44138281012a3e924ccce29008637040228e0f077a01046a48175008e38844ee85510b6a496c6d4899b0ac21f6437686eb1c4e0f5c1c6899d133219143de89911bb61b2c1d389790e664a5a4eec0431b82011470783bd008235240ba82b1008e388423386eb1bda266c127802b0b6609fc4ee8f450ac22084713927b0c8a376a810c0411a92011c710848b1c4a40842d989dea043011c71080451c1e1a4c7158681008637040208d49091612347128e291396274c2d889de93a7011402183d1008e119c3779011204216dc3ea92ad0b25272e1de89c49327011470780431b82264c4e0c3bd1381264e0218dc1008235244e581751325272e4e583b3008e38840228e0f008637040208d4902d64abc1e892b1032e376c06281fb243e3cec2b083391c4e38ac40289d2a56305ac0238e21008a383c0218dc1008235240578da9033a03a40148053104221147a281470296496404f85551c4e0a048ba8693100a38aa957c0451c1e01041588d489397011c710804500863704712855b13961f6c2c792ad8f7e0f5a955c38f081940de0b39037034d4aa606b808ca54f13dc1a487110ecd204e8488812a54b05d402952a3849e0a9413d52a189fa087c4028628a3ef09548fb511f8fa614e430b85889ba3185c88a4d8f882a447a61ccc391b1e1ca43938c369b1f30e465d872d187d30e638f87230e4230e26c4cb050e56319a69ac425084e2ba20becd891b1e37420b6c17d1a7a05b469a529f8f963332697c17d02f205fc697529d81c6037c32952998db24a62925c6d90daa32e24c1c7d90cc21b0212cc2591305357e06d838092c709646af89631ac909669258258a537305494cc6df159d451e36786d9182d009e01391469e4315ec79052978e4e19ec8e3877e8ba703fc2e952958146028413d929390960532948c4890d1a09fc43b887b1da2232c0a680a108e94a3e127833704f542160689084a51b0bc4191528b8a6a176a944c21902793c6e2f48f1aa50f1f04942c66900454a0e2088442a5031aa4803452984b614a293fc337076e3b3a8a3c0bf228e013293ec0d900c549ee0c080c5009949e627a85d50c51413606f904d049149de02183cf24eb3c7c0114765843611023b1c76301721d9249ec2f3063d24ee3da87bb059a3c7c19f82988ce313643bc868d0ce2093c370893d127624fc43688c11e8a23ac238827d000e025413a87310a213a9619680cf0ef63a92939c035010d49c60188f46a4df1cb433952138d26484a936c1e7011149ae2f2852f0a8549a6478891f0c7d49061279240a28b451431f52678c8216fc31252658baa072a931c1fb01963d42930cf87110a45da92fc55512f536260ed81d51b114976110863ea4b746c42da8996a4b3082492bc561029149562668e9121fe118a364c2070d91494e3ed83daa4a30f044bc524f808e010c3dd87b50b2549360cb864f0b79492e2458487091a394a924c2551dad21c61988870a48f0a9c82f51878fb6461a922c35f13f9490e0088476a4830a8c90e5217837e485a913c7d5244d1e8e3d18696a34717948d1425984b212442498e4884b3390424a8e4284af096412b8816a47f231c7b28ed11ece00240a4523d8cb21c8433a523b8cc219fa91cc7bb0f6a163a91bc22b135548d646b8872a467195c33946c9866e3eea362c6c90f6a1b126e6c00d08ed362e2ec81ca9b0b36146e681d91b1536160ed81d51b0945be42281469a7f12d438a4d31840245ba695c7d31b3134a66948d331a4e075c6984d299a5234ac0ec8d3e9a53076c0ea8d28a46309b4397867a82f702bc053816b049205ea848c013000a) (q (ReplayFast.packedGroup 6 0x4acc6d392bf083a4acc6d387c7094227cc6358c5908ba276401149f3a566369c3e384a113f22a8422e8023008a011c3658a010e3e26dc32d89f295431f1c96192db15422ffc0878a9a97ff1f7c88d8cc311ee1c7c4be4aa1a58631fa4fcc9f9004632cc04184291542043c1158bff0a8a23e445e92ed08a12ffe2d1859717fd369e20e87c70942369c63492c313ae4b2462e4da788661fec25092cd25e2117409d8023008a011c365824b13ca27f44d5923713de043c39a8da6a5e31f1c96192e987ba2eba966c3dd17654ace404841d09624bac82d87c709424acc011845d1706334a959c045015e2ed61eb8440937f176c177853d05be26fa56ad12117292a160ce8a8516f926fe4fa8b7909422e4c96189bd137e008a4fac42114dd26fe22e8b868b7312c416f81a90b72203440589bf20fe4b749658ad50f8e10745da8cd50e3e27d45f54bb5a5c62ed259ac6eb07012b5652f8b792566128416f8b95166a2e624dfc9bf083a26fc258880b05be128450192cd00fa4ba419283710f8e2b545c1d2c319892b561f28ad4937f202c40689bf14e3108453849bfa56612c416f84a1137e4b3403e92e9170a273419287c5253a2e0c4be85950f5a46e25dac3dd07a22ed2977caa3021e31b2975c07d25cd2de63e28b5e966b1c7c3f889b7115e1ebc2008b3496ef083405d45b9835212c42dc8b7720fe4b7497192cb25d62de2976c35306494bae1ee83d117592de625082df165a299495c8b5516f2106c3e292eb16f61c7c3f889b7115e1ebc20052eb90122dfa5bbcb7713ca4ba617781c7259311740114b7785be12849648b770f8e32cc20e92daa5cf0dd419252dba58632b25bbc2df09422ddc5328b790f86108496152c985be128440490ed19623d5620e8f54a1db2ddc5328b79170a1f0c32c8421136d28ae0cf8bc3145629040b64f5599561f1c9614a419a5e28c42cc8a4098cf00ec7aa45b9899e16e24dbc7df21d916e64db84b125ba319c2dc4b8f8e3e25bc4a591d3171d4af64538e68a56b08ac8a2524fa5863172890d2c31711369639387f099ef1fc44b788af12964af24dbc5b9096226dc0538c678a4e1e5c1924991808601040bd819d132131669618c5e98931c7c6604bf98b46305259ec5a31835298620e92c2936f4b340718324934f108453045b98bae06a416f85b925ba4b7c59e89a7136e1ed44e48b5f14ee2f2c96c907f0fa64abc2db81a11e8e4b6a59ec5b925be4b6496e907f0bae269c4db87b5255e272459e858b101e1f4c2db8db70216043c0d08a12967b1ed440787d30b6e0c9433f9063033a2a169688a2493930c944e1c7930cfd26de8be89ad86060cf419249a7a5be119a4cac3490f3126365f289eb13e916e625881c7080e0bbc2dc898d132a11740118043008a26e41e883dd1385265616f84a1150a119c3ce8017006e00c4966832501be0dd45ab89cd101e1f4c6248994931b0bbc0e381a9167a117496c8023014e4abc4d2898d136e269c4e489ac931b010c02085a3131a06742de4b3d8b7212c42508ed508ce005c01b8031259a0c9406f837506e22cf420e87c505be203c3e992e5132b16dc0d38db7132a4b0c5074b3d85be2cf49738b910cb210845334b3d970a1f1416f880f0dea4ad489087d3167e16dc9618963167926b6430822b1b4a18c46d045b985de101c20481c70bae12c43e086550b722a1422e867d00460104021804513720f6c4e183df05b226b2542c2df0942119c00b92cd064a0d4c06f8375150a2d5e20e842114c52a164e687c716ae2a1462c8bf918ce1c9c36c850b045633dc8844b578fbe4b2487649cd96ae2d6c359c7c3258516e620485d70f820bbc0e384b10d66117496c80230082010c053924f139a4abc2dc898d808601040cf898d1b6d1ace20485d70f821954177840703520b7c25084670cda005c966832501be0dd4359841d25cf1fb45c88709129224b42108a6714c229b4967c6d924f92e462108a6a8d671f1432a82df101e201c39986b317224b9497387df0e1625244a588f312de152c08792cea5cf218454f52e58b2a447c96b4b918f8a2e1495a8707167f29ac5c88b3f0456142c67b914490c3043c85c88610a9542e611581dc9897142c8844b83a5662e144b6896f125a252c3848b8317222cfc36c8672934b107421089a49893312c3ef90b9189216745fb4c4b97f21674625458b8b2a162c96b4a07845a281a42fc22b0c7e217c0ee52e384b60d1418152e1821e08ac6d152df8036006418180b503914b7605580a9060600840e44bcb98da2f2c63452dba5a605b451f52d981e204ea96bc5a30b2e300296ac73512d54b4e6978a3e8b7306742dc52d18b4a05b2967c71f0e422a5a966c2eb038a02ea5e5c71f179529de20b842514ed2f2e3e389f517954b2e1a39165042e007405d52c98e3e1c8462d52c78e4e4b02962cb5714c62cac5ad92b90f861c8432c841b21d94b0e3ef90b98e4242e26dbcda31b6a18d46db52c1882e27d285cc65921d927d63f190b883c31f14212810f03c127ae6678727197927a64f4871f0e4227aa4f4c9e90e4e27d295fc3490ed14af638487af0cb2100459752bb970e1c845c952b98fc61f7c59852b78b2e2d9252fc421082a297a383c7df0e0d4ad62d18b40a5671f7c5ca52b18b4a28925c2d2b117061c7c5c252b18e4e1c845c852af841a) (ReplayFast.packedGroup 6 0x21745e34bcb89ee1da24fcc5950b11217640582ef05d63b7c16f84a1179621747aa903716ae27e281bd037083a1f1c9618a98a06f1f1c21292c3021e1f7c660871f12da26dc47987ad0a8a446c2ca85a518fa1644525815b25d12176634841d153e32c40878ca3259a10cc90c81a910ba42e2800c1a921712f2e2508bca9bd706a42064de78456078a6ecc8f70a91369e32b86cf0e4e4662642c50b228931e64a3895d0ef92e3e32d89b694ff10c41ea4963866e23722c5c17d0b1631e2430c023073a19c629d87c08b17145c05b80ad016620244068c8506e60bac76f82df0942091c5c7801917361f1c6d389f300be1e4c33f87bb0caa1ed43309221083a26dc33885b704b22fec2c58cb68ce3164c2c481550b79162e2c58441198616dc96b82590ce208ac53f467184b2375c6f48de71bb237ac6a282b50ce1162e20e839d003210340d492d901ee162c2c988610b6e09640cf92d11411096612c8962991b14bc64690a49b4f0dcc5e14c8d9df2150a5c7c37305de0b7c250802308ba32345c74d8f995233346108c8f08d617e47234bc798ca2f1a661c53b02ba43ca646c7c717062f0a642c4cf064931e60be84be98cb1f1c6698b83883a2e0a5c7cb9516f229bc16f8b8e978f2de45e38b9498b30f745d44bcb96f22e4c5e3ca0d14dd2f0e1f28ad297333bdc48e4b8f88424482506c42117fd26fe4048cd282fb12c40be8085137e28345e181a903722e645c78b63010a0b7c62c8325067a3f1c862929d22461654081880b178e10743ef87c71796152c47b897d0e3e2f9a62ccb63010a0b7c4058325067a3f1c862929d224616540818be5178f105c8588bc717952e3e0428b8f06492f5e9618c5917b61cd45eb4b8f896202145068bc30372175c0de8b63137e0cf47e3830301be036c00d9123171e04e262cd2c30e0e1c7c5ed4bcd8f8e29845ee4b8f971e203a5e3d0ef11512e3e5c7917c973312c40428a0d17862e645e2c80b17352f0e0f981f10bb614f41928b63067a037c1818fc7003608cc09c4b99937e283425881bd0bae06e45cc880e977740dc0d24b99810a0c945b1833d1f8e0c0c06f80db003645f48918139171f1f543e9912b0b6e06925bdc417216126363e38be5082e26325b1c01f01620c0a506c085096206fc87d915903e2176c07a91f90f6e1efc2068a0d008a0f5c5a8c9bd150b0f744e24a77883a29068008450941b458c19249bf810a12c42dc89bf0b7202140f981f10bb603d44068a0d00364b9c08f8303016a0922506ca0f027208cc38549bf837226b4385c01f1f860c922dcc08505d606fc87d915903e2176c07a91f90f6e1efc975840d101247941088045176905f62dc85db222a1edc3dd89bf02fa28343858b6114ee31ac3e384b1257e4b8c16f84a108f61b2c637871f0e0e1cd4632470ba22a176c3db87bb137e283497184b105be12846c7870b0f8e31a4405847b14821b2c3998a850e0d29062db87df0f8e0b7c953880708523134520901d115e1fc4542c71f18d929065e28bc717864b545dd470b9b1e4b8c25882df09422d6c5ae871f08f628ac3658b590e6a1c2a515c2df09421ccc5bc8706941b0b7c2508d8f10122d8463589c913f31f1c927470b96a22d6432d87cb258a1c2c33f89490d9a24dc59c898188d61a5a0bec5b9137e4b8c2ed87bb0f6e14ac88a84b105be12844fc817d1302283495f847b0d9610743e28a2b14821524772810f14fd29063ef88ef11ee25f438f8be919960e2432d87cb102d28ae6468c850e3e284639a8706941b272420e87c505be12845c14981a5c612c42508981257e297c3ef87c508f61b2c5c78b989303297c16f84a11302272626789c893031f14890417d937e4b8c2ed853d0f761edc295911509620b7c250817d083a20244058b7b08ba04ec507801f05d219fc26684cf064a11ec2db906313021ccc40386cb0852458c379837120b6069c5068a2b1482407486e8542941b069c97292d10a8636dc47a810f129628448e98a0c930316dc25082df16f610743e287070e3e26041b886eb254e201c214916320b62a145b181a70b2e29024c0c5b7130232d497292e115452dee20e87c525861f7c62487070fe21ccc4578807085240745ee4b638f8a1c1c38f854311de229480e8be6950b2a142a1854925ae043c5444a8591ea23bc4a588a50e16407432d8bcc82fb26fc52f880b094212c488a85db0f6e1eec4df880925c614f416f8c5908ba04ec507801f05d219fc267832508f616dc831817d100e1b2c8b186f306e2416c542417d8f8a0b7c2508733254e1c1c375871f130229b45b18b7b0456165c0be8da298971c7c6254c598f8a2ffe9618b8693f316e488a85db137e27e46694aa188f61b2a545c597021e08ac934911a941f0c0c500c0b1004527e65c9853d0f761edc295880b083a4b8c25882df10122804545845d100e04ec21483470606007c33f84cf064a11ec2db91630d961bcc4fc8371141e416c0d04a8b94020d249538303003604ec33f86eb099e16dc1928981151632c42cb92e1153d2a2e5458c79167a4b82500c41d190e32c4500810f153d28063e2911b17ca27ac8d049f98a922f94477838922fd2766087846b1b6126fe2ed853d0f7e1eec3db852b222a0b7c177840d137e276440584a119a6280c011845d13e710743e38b8293b30bbc17584b105be)))) (q (q (ReplayFast.packedGroup 6 0x27360e389b985de253622d80228b173bec200417d82fa162c042894d137231ac59781d103e607c4637823b139a31a45af8c71206e4b8c76f82df09421f1c5e48c5118da2dac20b8b2b14a127360428c6b165e07440f981f118de08ec50889cd101d32fe3ef87c512da23cc2a44c6f82720c9400d833d06052cbe0108b2e98d702dc25f4c5b842e10fa598c90921a9273681b880b0f8a4b8c76f82df09422cc44e68b6b1656316c20e8a518e3e1f7c38389710e6a3bdc4528be3195e399480e8a511905316e76f852f101602142508cb5178e0c9460f833d06e2168c1818c6f004212fc05b81d10492150c0f98189032e23bc2c88ef7179b39946454bc787ca2b5a5b5ca61179a1c7c20b8707136e4b0c39a865515aa32e24e6cca717a6273438f841716561c1c39a8c9e966340dc40582df0942328c5f28cb1199e2cc448e8c1b167a142c92e8c6e9663105c77b88a51cca40746438a518852428a508c7c514a22e6c81b92e31dbe0b7c2508b2b16662e4c5cb8b8d0e3e10545084a51970a0b7c2508b9318b62dca4dcc17d129a162c5288b5f16621f1c16f84a118d231744dc8bc894a305f42c5894d14a22cc65b58b3097070f9456c4b6b810a1e4c1924a5189420b7c4df87c517d220245c149b9882e4b0a4a6c58b02fa2f1c4a68c7114a225344dc87c705be1284405841d16d6493a4a6c9b905de29a44a68b6b101631ac659c3e714a9253652889b905be12844a689f2993314b4483494d85be128481b8a97139a2534530871f0e1219649744a618f8e298466049cd8f8e2732637c52f010a448c0f881030352151477c90a494a329444dc82ef14d22dac6448c6b8476448c08f811500452dae177808516d529464dc8c6f194a31ac3f087c7010a3b7c2508a51196627ac20e89711dee42940d481f1047632261f38a4e94a3021429787e10f8e334465f8727083a25b44b888f31dee429473281a9191207cc0f88103234a151452885950312164264bc54b0a860e9c8f14c6fa06e2a5c9664bc782fa162c4dc82ef05be2f1c40489bf094227ca536c721214d27365308c9a93732e6c1778c6f139a1fb4175808505be40dc4058c97137229b264bc4a117262dcc76f894d0e12195432d90ee929b14bc04284a1129931be4e687ed05be12845c98b7316be316e2978085170e1964384894d92922534479890f214a06a40f981030a912ffe11980ba97d320245cd4bdb847204e24e6c9cd17352f1e042880d16d729b4534c0b3097d27364e682ef05d63b7c16f84a116f240dc5c9880914d12a5e2198bc694db117425f8023015a02dc0dd81f303e204541244a69972e1c7c38389b70e6a195487749cd85be12844e684a105be1f145ff8b9290bb2dbc9618b6a8b17162c42e89c9883a297a42ec17d0b160b7c250885d139229b464b8a69154a1f7c54b871f141606ac5f54a9797d206ac85888ad121e42946374a69992e1f1c81b92e31dbe0b7c2508a69152e2cac551871f0e0e1cd454e4a978fbe1f1c54b871f14161c1c4db81ab0e6a195456a8be2952f2f9c0d590b1115a243c8528c6c94d31f1c96187df14d21c7c5058707136e1cd432a8ad517ae06ac54a4a6998b62a5c5348bda992f0b7c2508c5115221f7c3e3810f2566329a5aed2c319321c7c38389b70e6a195456a8c9694db162c42e8a6d16ba2a7a5e3c7d5100d2d7616f84a117ca06ac85888ad121e42946344b2b8fa219843654a6d82fa328a4e4c7c705be12844e4880914da4b0c62f89c9101229b425082df0f8e4b0c64d8a9b09420b7c3e392c314d22f72536c80918d6328c16f8a9f09422f94534c1ab214a3bec8584a638a9228ae47b893090bb162c0be82df09424ae442e89c914562cac5a98a6316b62d740d5871f141729a43ce879f0e12282c2e74a6992e226dc77b9018945705f42c5885d13924ae42508a2b172a44845ba4a2b90ba1f144e492b925c63b7c16f84a117262f1c67b8a6d0e3e1c1c4db8a2b0e6a195456a8a68a24329bc67bc7c516662e5c0d5871f1d0e42925e3c2df09422dc438f8707136e28ac39a865516da2b563e886ca93932b54181826313912cc65358b2f86062b5605c84be94d7098c33f485d85be128496287c510ba2e144048ad490bb1f1495c89711dee21749618cf7165e2dac0d58a6690bb2cc45b78a6b035642922c5c17d0b1621745e39121257f2e6c2128aa4a243162c0be885d178e31c4890858b02fa21745e387c705be128466a8cd30fbe1c7c4b689b7154a23cc3d6810f0a9144862c5817d10ba2f1c5cd50dd87aa36ee10a80f703952f1e890841d22421f1c5e382ef05d63b7c16f84a121ba31b438f8707136e1ccc39a86551b76318a86ed1210f8e2f1c17782eb1dbe0b7c25090dd15461c7c38389b70e661cd432a8dbb1539437625082df178e44843e387df021e4374959c71f12da26dc47992218f5a152286ec10f1016128465a8ca7244243743e98c8b1cca3be488d5221886646861ee8bb6a2ff03842935121978e0bbc1758edf05be12845bc8b9713ea1c7c4db87070caa196c39990ef971a36ee3e886c10d96201c3758433052d2f1e6348a9f10162e4c087841d0f8e333c6588ca304561f845e390dd0f721f4c3f9840d08ba321c96c85970bf22a2c8de87711b754376403903789ee12fa7aac39525992f1e21992cc90bb162c0be82df0942) (q (ReplayFast.packedGroup 6 0x29c473e81e115492d3e264830d861a455a0f0ccd314e216e45a787df188e1c8c0f08b24a20714ac0d485daa0032034715900116250786715806f03c12bee3908afa969f16e484887df0f8a2bac213897d11ca12845a7806f09914246392872315bd417e0d490aa976b417c8488e290a5212ec0df915903e202e405b8ecb0bb607cc77782610f6e47e45da50b18fb2352261bcc370e5e1cb457e4c37962a1cc461b4afb8e4a1c8c57d4a718b7229c282fc02120bd2f5e037897d11ca1322538d09108c516e64048a710b7238ac0df880d17ae493c6294bd78bd617cc85845b997ae12c453885b922064484927c5ef150d47660218592a243440c4068c54a2072f5c53884b10bd617cc2dc90b097af2f5c53890ef98322a1c876c5f5184530662f885f315012d5e5de8b5e94e33064634817d17ae306454387df02fa2f5c60c8a7116ae2d7c3e38c230e461fc4876880d18a543b677d83951779227644e83a89833202460c50d587ba2eb2858c80d152530664068c1914e24064853cb9516f930666698a7102fa2f5c60c9019206f299c5374c1994e205f460c501986e60c7a60cc7df0f8a10841158b9b021e311c39187f110ce30640f14efb90ce22f411584210822102c0d48429215611440368353064107860d481e09db31c8c3908c3a983301b41914b8f8b46305a538c80914e12d661ee8ba294e305f460c8a7105be2f5c67b8c6916ae12845ac87c718462e3c6314b5996f22d0c5c78b5894e305f45eb8a711726310454f810f1db13be687991d902b616f276cc80d196208ac59e8c1b0a0a49a42a54cbf85ba42141924a71983205f465f8a709d470f945614cbf8f8a0b7c5eb84a119ee311c3918cbf153a10745c74cbf8f8a109408789b70f5a32fa6efc1a9222933de3308cf694e330640be8bd705be12845a78a710e461f145c789b7171a195467bc6e90cfd334629e81c70bb531be03683249833202460c4b8f8e462e3a632d1030a95306660c84a105be319260cc4a102fa0b7c5eb8c10982713cc25d4c11970e27d43598b9297af06fc2ed8e2b0a7a0bbc25d880d015a02dc765807f03e607c408f8248977b0f745d34b9587ca2b325c8c3dd14e52e161ee8baa96d72acc59fc3e1164d2cbe1068211081d2cae1ca84310815299e1f28a5882fb05f4530c4cf0645288e3ef86590e422836762867493cf3f0c18f49dd9f86008c4e5c083064126fe3ef86590e42288a4d2c9dd0b2126363e987c08e0f090c40482df09421c1c4df494983260b4a383c9f31349090e383845b14d20bbc12180850ecb1d9442ece6f0aa6046c01147658aa2008c0dd81f28487116416f84a10486279c121885d05de1c1c534845b1cde0b7c4a4880f14d2116c73784a100460e7420687f70f8219545304243848616be4058cd2848726fc383824316562e4c65887c70b2a2cfa121c9bf0b5e0bbc3838a6908b639bc16f84a10aa6133425f8023015a02dc08b8243131a28322d7c85d05de1c1c534845b1cde0bac76f82df0942272c2ca85b10b5e008c4a4839d097e13ac76c87650fa61f0432a8a0d14c3299c3e38a610e3e2ca620e89b694cf2e144f489f5136d28366448b2e9397164422d89cb0045252638382eb05de2174404845b05be26fc4a4876514d228341ce84bf081a02dc22085bb141f045c7f04a0d85de008a4a4ca691dbe12842a984cd097e008c05681171e8e28343e18721258629b44a4892d23d61b3412c89a7883a269a506c9f313d22834533476594d23b7c2d88a0f02661d92507cedf073a330c25f840d016e11023b2c023073a040466187650819263660d8cb10b3a321a42ec2ef0e0e29a44c68e6f08b21c1c59482df09422dac42e89e790164afc4f3485d8e0e2ca45b582ef141e101c0d482eb1dbe0b7c250880f206e21745aec41d13e9217642e87c70d661f7c54b88070fa20a7c5ae8c49141521763ef8b8513d2282c42e4b29841a2ca40e5864f01e2154a5b5ca0f0e0e2dac4058b95172216d46444b91899a194a5b5c98d05de29a416f8b6b01e2008a5b5cb2b0942154c2ca84cd165e32c43e38b3f953e328c60d89eb199e08ac3f08c84965f2cac5c289e9167e43b2507c2df1012116495f8a0e965710745c84b29841a091c52fc0ad097d283e40489bf0942279e3598cc4931b006463581ca8e171b6460d47078a6a12c42ed870716c626344f38085037a06e422d8a0f05d21c2c19280bb01be448c2a8929d101d294620e8415165128464a4892d23d527a63e18b8693cf14d42ed8707131a0b7c250845918ca12845ca89a594be1acc5c3498d8a6a176c3838b63035212c416f84a1131a02140de81b91012279c174917d134a116419280bb0fa23b5475180df01b6038c891855104b227a420e87c717ae4b0c960871f182527a63e38bbd18324b1c60849e788b6283a4d2c809010a2d8c174917d08b20c9405d8ed51d46037c06d80e32246154412c8b40931b14d42ed870725c606a425882df09424b7496f92cb1012202c95789a500420c0c1a48459100e428c76a87d50fa226324d2c80b25c60b7c2508a0f22fa3b5422c87d30faa1f443f9898d934a1f1c5b5898c934b2ccc5378b4116fa2e345b28b27045611ac2158dde8e0f12840df89cd14060b7c404845914222694023804513d227dc4db87072586195432d873315aa279a508c7c71379) (ReplayFast.packedGroup 6 0x222e1af888b1176255418c82df00da102c0fa842904421142652c7e1194946ce3e3896d12de226c44683a9062e01b48d95325844207ba991c39508661032990c2df263f0e54219840aa5db1f84976531d872a10cc3ea8c18a637142403784c6976b39f49598bb4a633333c3958b1ea62f48c48e38e6ca62b1f44943531380de337a61fc02307364a1a58ec26d1d8d2bf657e8c3f0e622c7265dc26d0cf12bf6394872b15f9242e2b188ff12152c5665d872b0e4e2c5265dccbb0e5e2c72988c22b0c7542e62f790b880eb202403a8cd290bf17bc42f530f86de0b4a986c291085e0f42985c42303bf09b47dc4075901a01d40ef84bca6130f9c52352e5a5ca4c062f385e318654b9664985ed18551ebe44d87af07511d962118a5c83bf20245cd880903bd090e12c8c2083bf090c972808502fa01d422d8a6903be1d92972c17d00ea4b9260ccc1908154b9620e87c70fbe116466287210cb24b244b68b2504da030a964cca90bc632da95dc7d9235f19a43e050ab9936178c655424382fa01d489c90ab048644e420e87c70e421f7c4b6892d22ae29861368b248487090c5305139a272324c2f48a92a273178c2f78a90a15705f422c8cc4968f2d1c2f38b68992b14a420549f58f761edc4fa4ae3883e2b8a61ac411081a0d1c17e4c2d986a178c2f68c2c986b30d42f38c949823141431c4a71872a47ba4fac2930d95270e010839b250e102c3ec8440821b1ef420540c3925a19e203ac17d0a6a176c0d48cd11b8201d44e1880d01862fa44fa8809154a20243e38425196e20243ef810d10ce4b243f849f58f8e1f7c20e8809188e1c8c4be8865196e2c9455289f380de42aa4e1c17d08b201d2419c6650cfd1c1e1d3831883bf0bbc191410d884242ac03684bb08be3b2c1928665138501d60be8dc100ea202455240c3901a4c0a03ac075101a17bc4048cb680eb05f46e087070a6a176c0ef841d0f8e1f7c186872113e627d425085350bb61c8440684c1083a1f1c0d487df07da01d49728b1280eb1c843e387df12da25f44df86b3125a219419a90ab2172040c08685530b2a4ad48ab80c304da44e4419807493e70c34390817d1b821c1c29a85db03be10743e387df13e627d69728a5c93e705f429a8dc10bb6203418686590e421c1c0ef84a113e62c4c619826d00de29c24f9c5350bb606a4404930093db0f74576430d901233120efc1a909422ba452d880d13ba29bc5c392bb13d21f7c5be896d12fa3044115892d10ca0c340ef49e78fae1f024e6d1af21fd1c1e0be85350bb607146e089f309621c1c4f385ef135627324f3c4b1101a07144f289cc93bb2df42f78a6e8e0f27cc258817d101a14d42ed81c519a237043ef870713ba27d44f689ab13cd27d64f289e693db10743e387df13da1c843f88efb063e0e541ee89c51f8527b64f689e693bb27a495d89bd16fa27d453787f113ba0e6c77d49cd939a279a983c395260b10bc20549f382fa202440685350bb606a46e08be913e64c0e9818a810bda2a4a981c5f50bde30ca4f9c53513e643545c893019db21f7c3e3841d12fa219485c81030aa6165495a8c470a0a30824f9c7df083a1f1c76c87f109420e544f982df196e3bec55252ff8fb24a1a97ec5950aa505f6404817d18e14bee1ca8412a5f30dcc192417d901205f297bc72f129d4bd68dc91eaa5e749f48dcd1b912614bc629792db8a5a31d252dc421083e296a968c5e50be22d120bec17d19a5410e396918e83c3168c2a1417d901a0784821817d097e33dc05b80b90fbe1f1425092d117362c946548ccd083a1c9432d897d136e243c16f92da82fb1f7c0f092d1173605f46238c21195232dc39185a3083a4bb6297918ea5d7021419150b1851e42c2973c42325cb09b48fc52cb88464b2a821c1e109422e6c65492d10fbe1f1420e8cc513e61c8416f89711dee0f748528bb90352410a96fc41f12f94b6e85281a9208a3bba96cc3e515954b562f285eb16d130a62f285f10bd630a2968c5e50bd63252965c26d14454b263918c46a58f15846bf52c585be29b2961c94111914afe00d8f84a57310c48a041e190120782881c3870f9a205a6efc67f08ba432a0f0c1e118e116e6116914483c316e40f08ddf2566440c55252b399a212c40df8e7d0bb61efc2068347099e117417e81f117b6007c8f25103901a440a92ec395249f1f641eb5103973616e469a8cb7164a440c2d18c20a20708ac0878cd30be61f143ef87250fe225f443388f703ba440c2a24ddf901a377a8c7c7c5231d377e6698ddf03c2334425885b90942331492781bf1cfa176c16f87bf081a0d1c17e801b003e2f6c8a084311736107435985eb21a9493e5378a5d04da107439087df0f8a2a4c2f591f992de24bc8ab512181aa1e625edc07b03e22f6c0f94ddf9bbe334a876c53920031f6c0ad858c9bbf16e45cd84250be61f142508ddf25860b7c3ef84250f8a17cc39087f110ce25b4496810f2002417e13691569bbf043c21287df0be61f144068cab16321c944b687f111e6219c88d90b91bbe31f262ac37706de02ea60cc5291a912c2e11582271441078640481e094e313248ef867883c329c473e81e116162a1c0f08a7121da2c2e73e8c1883c329c473e81e1150e078463481e114e216e43ef8b61184a2c2c391806f084a1f1c3f88867101a38ac82f8c5483c3))) (q (ReplayFast.packedGroup 6 0x6ec89581e5003e04e40d2804905a2016455880bb16de2df45af92d50a962b8447a84ff11a6140424f8b4096df4b4c3e390d5074a4dac2f5854b11e64c649a64a6996423aec9b287c1268a0e740f5c0410086029c0598a690272069429381eb09a52cae296918e943b4d549a2840b0fee4d924c8c17b164216dc50e8991164205ec40492d3143a2df422e9355268a4d943e887f50fee1fcc23f8e8b081606a40db82f5138607d45958249015a03845b3c4bf09a52cae110823906fe02ec5af92d515c213fc280863f123e23c42a1852f16e52b862508e91191a2b845b84a1d88ba1f7459085b7143a010402181a3269d287622e87dd10122c8496985b726aa4d149b287d10fea1fdc3f9847f1d16102c0db82f5138607d49a7823906fe2874558cdf1088a37d250ec3a71b5e11146d549c380f6441426884ff01751f7621987d526c635220bdcab10c462c842db880f138628740bd89bd0fb928760be845d072a4d9c20881bb03ca04e49ae8041008606924e1c17b164216dc4e187dd1323010402180a7015e26440d182489387117455893670c462c84407817d02f64b4c2db8395165610444e18b6f26be4d724e1cb2108ba4d9c1ca8411037614fc205842f1656188c0be899103ea4d749a289c309a23fcc0b1847f04b205b450e4ab196424b4c2db817b101e188c0be86e90f221bbc3c9847f09a62dfc7d48b671c76358c7238e511c0e121c15c8ab0a5a74cd496b92d2a6d72fec6368c51189a142c9ad53698bca32329b3ca6b146d4d96010853f18854d8e022852926c34d542055347803e099417a80baa66b4cd4629530d8bc6314251bd34726891f7659087dd101d268e23d86c482f705ec590880f150a1f7622e9355268a0084332853f0f8233dc3ee417b964211749b08a37003a04e40bd89a2946f4d843118b21101e05f422e9345004204e4407839523e206dc5b781f51fe600840b1845d0a7e4bfc23f8623261a4d8c51b4b6f83ce092428d84d2946f16dc0fa84d104b2303c5b7816d146d4d8e3c8878709fe134c03d80baa6c30e543118b21101e05f42db935d003e01040218c3526be07940d2535f808601040d1535da6be3aec08a8ddf072a11743c886ef0cfa134c3e08fa903d607a49ae81a4a6bf0e5422e93450042199429f87c10cca19fc3c886ef09a63ea40d381a303ce4d761e68e8aa6b7178c9ad5335981e166463d52d3989a16745fd4b6fa5ae4b4a590ce4f08be2c849af8b6f0a661f4c62189bd26892dbe22c933526be20245908b7d26ba2dba59bc5090a162cda782c1231e0a46240f9535f96422e6a9aecb410b3a2d929adcf8b0bf22cc299ec4a50a0a4d6a71cc65b0e6a1c125b7cb4517262dcc5a08b97169a4cf45b24b6d8fc21f7c5b74b3b944a0f8c5934ae195c22dbc59d8b6d06be142c39a8e3895bb107c56e535b8bc618e45cc85cca6b31b545c64e4f871e430a5bac4a51c9d2d9e5ba85f916cd2bae20f8aeaa6af107c5724aa7883e2a9a9a3c0b105f92b9e20f8ae6a3e34d242068d2b842207ba5a4c73116912b7e484894f083e2b9456f8e7915c12d162f685e316892c865908d2b0a6a37040df861b23e2177a745d355081934ae22f845916423a2c9a385330fa6310c9a280a7015e34ac8c482490aa207d29a9c53313194d1e98a934ea68b4d540119333837630d298ad32303764c8c64a81b702c53a2e590841d08b21f1c0918f0326664c7498a85950aa614ac745531588b2048c7819315268a088499985f71642202420e8afd0f8e4b9499f91bca68b07d40f79189036e4d0e0568624a6672c84404845915fa32c43ef8c2d985a324a98ac1231e062c8422c845f26a64c745429355268a06ec0119315268e154a98ad3570a9a16543e38b2108b2202428f841d26a64c740918f03097a2bf422f801f00420e6c98a840d081611fc0d481b722560b7c17a93330fbe4d6411c80bb09fe1ccc97289711dee251438287ad0cb64d0c64f535983ea4624068819ca6af2c8422c931d0246117c9ab9359047246240f981bb150a008a9acc1f503de46240dd80a700454d5e590854d0fee310a999d33f2666328c2fc8c86a6a74d4c86a535587360e740115353a63a2c829a8c123269d4d1e2959346a69f0f741f38a28a69b4cfc4b6534b8a1639b29a3c7c7268d4d260f781f301a609229a3c41d1d170f747455345824607cc61a8f050036022a9a1ce791f16309a9a0c35f163d4cfe3f087df19453a2e5d58ba917462ecc2fc8e8aa67b142c2528afea6770f9455b517b867a0bf2500c1bf0fea1ff48bd8a011ddd32561ca84330faa32541ed5339872a2a5c21987d508163ba43e0533792e23bdc73c4b2196424cd629a8dc1037e177c27a91f0a37f17b48df5333a6321f1c6678c41163e14242f684231f2d47c622c84ba98870e6c33287c0985b1f1c9728cb518662c4c60784a50846141c7b091f0964330b422c8b0396421c8c3928b0296432c843988c42985b32dc22c8c2d19521f1c99887e108b225bc4718cd3188e2c9461084a50a0a47c2998c42316492bfe2fc8b311cc92bf657e87230e4a1c7c57f45b98b5216e298cd3190e4a1c7c591532fa65e1c8c3928b00a65f2c7c3988c409c9f1414727532d8fb20a3c33086eb0d853dfe3ec8f7ea65706a416f8a0aa6531b1c361932789f611ea60cc0b5043e3bba45dc3951831) (q (ReplayFast.packedGroup 6 0x2d6e09c8b3c96a714142d18b499e1649aa5a3c92512c92c8601a81f295fb14243c04ae78822444c206495b86be1dfa3eec6990c5324d44ad416d964205b431481bf15ce2bf43ee8b79169a2d7c5be8ae917262e5c2f885090fbe2d1c6e892b7083e2d4a3eec16d0c5206fc5908ae7265e10743ee87c7168e37449918bbd234217ac5ac850916921f7c5a9859718b12d4e4a7891f037e451431c82210bee07c47158e290bb92d2631481bf168e4c8c9664b4782da2c843148ae7101d2cfe3ef8cd28fbb18a40df87dd196d2b9e0df880915ce2cfc3df8b458bbe2d0e27a84ba95f3040c0f74ae7837e2ed42ee4ae58a724ca2571c7df129d2b7e08591a494d3056c64a47dda6464352314c16d0c522b94590856b0fba2d145a68b4116be2dcc5c9852f094a2be23eecae50ad62d1c5aa8ae316d118a6534816d0fba2b7c614862915ce1fb42118b0f163e2c0457b8b398a5e1294588c5a315f314142a184c515d7238c47a4ae795be30a45c2932f25da0f742b94ae187ba2e82314ca210c5232c44048c2c95bf2c845de47dd964231c46148cb726621f743e3932f12fa23dc56f8c071856168c282854b228a476c081822100da07d256fcc210b464bb2534c16d15c22c842b58b7915d64c8c98f81a9101229a42fb8af916222dcc9688ae516da14bc4ab8adf121e247c4be8639166e2b9a57ccb4316722d4c5ad933d16a92bae5908ae10ad605b457c8aeb25a22dcc9768ae5a1222d245724b11a5a22da43148ae395c64bb257ccb2116c12b860b68b2115c24cfc972932f0f8e2be4991931f035210744be890f124a2c4453485f712ae30ac60385050b4618e24abc52f12ad29a654b834914d12c4661989c3192639e46584af996422b84972932f0f8e0e5420e8cb7162214a457c8b3f946e30d259ec1ef03e6034c0454af9a67e25f448788f7072a06a42038af91856301c28285b91dca291c63a815b24a52c4699787c7267e25f44878395082206a46548af9a14a311c2528cd295c34cfc972932f18a231a45848c2308461294638932326564c7a534c2fd146f006c2314a218fc21f7c6484a1f8afa1f0250cc03105ad26ee330913693232fb42f68bf48fbb1f7c65246298c521c8c3928af88c5330c43988b1082f7185c8ac416d82da20240bd87dd1ba226443e2862916da4b5498c8b9716822df45748a1906be142c20f86cd221118a64c8816d02f61f746e8845d264618a450f817c932305b44048b21146e05ec3ee8dd1144e288450c47dd82da20240bd8b21037e11744c88a690fba2b843e28a1f16da15ac96a89bb0a8623cc98c8ae9083e25b24ddc52b0a5e26344dd9354943f2c1c4048b2126324cfc20e8a01143e2cf4295852f131a278c9aa4b3d8f8a463c2b985a3167a0e1c8e18c16960f1bac33f4ae182da20245908a37037e289c0bd845d132219fc510c6cd14411f760b6845d0fb92ad620e841f15d116962d2817e946f362438f8725160d26463e987bb0f7a19943308991146e1ff42054a6982da20240df845d0fba2c845349319140205f42b58ae916e62ac620f92ec94d32c845ab4a278fc21f7c6274a2198a22fec5af8c6d18a62c2420e835f0bc6142c3e39108943f4cfc3e38bad162632bc4e18cb1070e108c8e145a58b4a169c6074a1d8736102a2b9cbad0b462e820b6c16d0ae6286633f86298f7a199461a457388ba05b42b98628940317ac2f28c928c531034207839b146d15ce40786ef02f615cc3ed8a008ae7203c377817b0cfa05b422e8b210c521efc29d84110ae614a478e8a0182fa2cfc55a46298f82100c9aa80af016241122b9c13923e105b60df81b7037605b42b986290166377a2b9c17b101e11740b6857319ee26443da867e9387324c2978c528ae705b4875456b96822df42d18b5e85232d041f38a3482fb0f7499d416d82f6203c22e8b210cfa1e44377817d24ca134c0f481e71f5206dc0df862901664d5414887c10ae61f6c2c281a7143e34bc0b642918afa15ac74682911a5e270a148c16d0fee289a0bfca49146a168c51f417d901e1bbc3c88b2102fa134c7d481e703d20a442ca81a7138605fc0c381851a65270e50087f787ca2862148c80f0dde05ec3c88b2102fa134c7d481e703d201ec37487870cfa06dc22e82910fee26443dc87db081628dc17a801f138615dc2c381a702da287a148cfa903ce07a43df8a1d22a6069c9a282910afe05b45138b951b6e0e9c6eb8e070c6a380250fd34f14490a468a981bb036e16441488160943b16f42b7819c852301ec0db84ff13860a449a34a01943e4ac451049918376310c90791d926891fde0db84050f821f6c22080b101720d2c9a3934482f72c840bd81bf143a1fdc3fe840d0f7e0e7422e8a008fef2c840bd8a1d037e306431584ef0962134c22e85df0a7a02cc01187bf082229ac40786ef1f521e4c27c852b0bee26440818b9b25a616dc5ca87f718e217ac2a588f1123e18e422783e51a9638cc2438ac0943b4acc7d24991964205ec0df81ef03e608848828fa50bbe17dc29587bf082230d4535880f0dde2e6c3fbd2d3172a31c42f58f110a851fd627a862a83d70d7c884417b82f620244c88b210b6e11743fa9367143a00740f547f588ba05ec40487dd1642264408192d30b6e1b3433e8a690f721f443fa87f70fe611fc379840b081a28dc17a81a9036e) (ReplayFast.packedGroup 6 0xe544f68bdb083a196439087df14460e543e1826d018625b42f18b8514461efc1da83951b8206fc71d910b8bbe186c9a881f3099e12ea5edc3b514460e3c3dc87bf137a442c5b98dc1037e38ec2ef861b17b612ea8daccb50db2303a8d9c7df0bce4cda8c9c7bb265144de1f38a489e171f5c9434a2394463c2c86a931d196d42ce4778544986f39443ed8c369e17288c6978b7c9d0f44dc7c54a21a44e47bc781931f1442098c09693449b134aec9a24c37837e42cc8ac4a23876a288c7818d2f186e1f6c6c488bb086632ca6c4ce87173530de1da8a231e0634bc57cd34f1675288e7858a231a5e2be42f187e1076a289c61b81a915f210742f187e1144e1f0c4b88ef71f164c746474c37883a1f0c9918411164a0b7c3f8889107ce376c52a806d23692be62f187c317262ba45b28bb5121e3e2c0d493231735288e7858d2f22162be40d48a2295f3178c2df87c307ba3622511cd2f1e16442c20e85e30fc2289c3e1841105be2be432c8a2304da2bb461b8b0c95f310745138b1f23262eca511d10b0bc61f8432c841d144e1f0c4b88a23128a1c144f687c30fe2224457c83130eea4ac2885c5e30fc2289c3e18ae9083e2e6c4048b9722162d02785c3b523663c2c78192b29e173c2c0df931d195146ce69792c5076a4d3c78191b317094b161da8b9b258a2dca785c3b526463c2c65452c5837e374478552b3876a4acc29987db1ca222ec0df843319514ace1da9315195246ce0df8f0aa1671864573505fa6122dca785c40d0a6a370471d88031ca134be86183b4992b107c5874a21992a4c5429990e90aea4ce21dac3b502da33141da8cb7076a2c945108ecd144e0ed42f587c3167e2e6c9738cd295f32e6c5dc842323252b7e5cd83dd177129a63ed8f1c944f1cbc3908b1e944331c41dac3b502da31740b68b191d9a2e1c2118cbd0e4a1f7c65585eb0f8a25f447b890f0776326c56f8a4b25d229a49918d2f18f9270e21992e8877706fc99192e8876b2be40bd83b514421f4c6298c93138628041dd8cb10cb21c8458987c31e162df458986590e421f0c86a9323144e4c7a785d2ab2166289e0d482df083e2ed44b8890f128a172c785870487770ed421983bb12af43545be43bb876a10cc5d6838f07c6445c52443b595f2289c76685eb02f61f0c99f83b515d22c7c5878721083a25b44798adf143629a44f643b592ae2be40bd933f144e3b342f587c30e5e4acc20f896d125a23cc1dd83b520be18ce4048b9687772e4c56f83dd149e29a45d943b582f64cfc2f587d3076a09b48d943b5883e17ac32c835f0f861cbc29783bb076a22ec59343bb8e5e17ac3e1841f12da23cc2978632876b253c45c8451076a0eec74252b382f63b343e988bb2349255e766843312ae27b4574495795f2289c766843302f610a44ab92b190124762930c6d1168147668d08b9692af4cfc8d28957162f4b345c949578a5e1cbc2f587c3083e0d7c5da894f11ee22e422886338a8608842f58bb5121e14bc319863712ae17245b881a90dfe2c5c0f84b5996b22d328d2cb8516e528465088e789e1717dc399880699330ca49304b05819e1ddc1978892944f2be40bd8a27160a2c246348c5119322d7c13684230bc63c2a64cc7d319323a1e21988ba99332e9c1c7911723b12be67668af918a632c45898c7b16fa09b464c931d175932661c387cf23492be60b692b11d0e3b3464c8af92566165c1ee931d17514ace57c931d0f8617ac99f841d12fa23dc5c2852f0a8a040c1ee933f175236242fc81a9264a46f257cd33f0bd61f0c5748b6516e64adc5c9841f176a17e447b890f237a255c88d822103522be264cce871d9a06fc99192b3259a3b3474392b3083a06fc99185eb0f861f7c32c896d125a455c1368b0d19322bb2959c5eb15d22d9495b8b93083e14b43ef918ea563202458a51f98f861f7c8fc4b058e5e1c845824e879d9a1f0c6268b0918d22d7c397841f0fbe4ac40d481bf1d0e3142958d3231779494e29885f90a1212945984d8997662bb45d48d89175547661f18a3ea16b42d42624bdb837e2f6c22d9354a387140426951b38e421f7c78851a58cb21f7c3e1852d102e24a48ab519f80424cca040c08103e94656496915aa32709b41c391b2a2f30e1c3e7890699330e1c3e78c98a26f06a40f75113925a248287bc39d186943ae2fc8562a14b14248a250918db23b1a788c41f1e171f0c8fc4b1780da375a58acb150e3e1c943908b169d1b1b6494b4e878bc63a1c7c54e798cb21c12728d179186938ee0df90d10bbe30643fa4e298fbe3b148f54317884609b491883171c0f22444994df1823e02040f94dd7883e0d7c6d44db7a38e1e126d7c96f0cb246526d5c92d111536267c5890f17692f6e6b18c350822103400d801f00420d1c8be8437017614d45ed4d638c3612c42ee4d4b89ea1892699c0471ff934be0d48f8a994b06fc8cf4c91a1ee1312646c4a509892b7620e8adc989f1294935936911ea06a44a592c5082130de1c3853118631f3c7424afb95f630da616c7c3144530a6515867a96b7006c0108b5a97eb141c26245678f9e159a5f6c0ad0c552ed63ef872525bd2e562d48bfa82db3b340b645258a4a038c05c837e96ff2d1c31c4b7186be107c8c94b318bc62cc42e4496186be25825b7cef70b952db609583ae96d3152c5b0c1030759))))) (q (q (q (ReplayFast.packedGroup 6 0x1e622d2c5050c7d05fe2d2817f172a314a825d04b060506d601181b5248a13fa0dac023017608cc0da81eea48b188c0de85de984b17ac2f68c2496731c8c59c41e783ce03dc0ce51ad837208cc0f7519f86920c0c3c38a6a97072e0c5cd51598fb614ec1cc87c0a22307d40f9823303a143ce0ad86270b21363e6c78cb6a1870214269504582b60f42750c121076138c63df83d29c571f1c9604def8ad60f742b9c573174d378e6108c710b4632da6eec23b0ca5375e6eb8445089e378a6ebce31088e3772462c03f11892a0e01b84628fef4acc54187f69b573e7c2694d9995b20f845dc4d89958a0f945af4d2f8372177a0afc15f21e503ce07980f50f81341e05680b704912ffe11c8bfe992b084421f4bb5842607ba5b5c1f1032e07ca2d3c6630cfe198c38d84f7063e1e2c2d34b4f81f2163a59ac25510fd2c766839108949f010c057843f07a122ee29e85da8b4f0c8c33f831f00f20d0c59a8ea08a2b198c17987170a2a06fc715840f069e201410f90448a2b169c28a488b82fa2daa444cb9706c62aca2d3c2f325d5145633182f304871c5c38d84f7097108d640087c083cb108c58e416d8186203412185950b4e05b428a8235162a0e5486192c5190e333c3858c1b172616845278123163e09b48d6888a82db05b40f28b24846b08d41ca80c3236214cc3ed91ef025a39446cc8d891769079606182430b2a14542d38235072a22248d885330fb639446cc81b703d207945a7842f117522260b68cd51112090c28a8b150b4e05b41ca8b9b04da107c6108c8f0db216846d5812314a9222628a85a7072a430a28ac16d19a605b45928b150b4e22241214235872a030c0df82351dd6104461a840d0a2a007c95c48898b2a05b464a87c3156a31c44448ca9173617949658cb399aa1b646104889872a030c0df8889046a3bac208840d248a145495c4235837e104461a823505ea34ba64ac395075530663298ebf09a5169e2d3816d15bd08d60618c19046a194a5b7c52f0bca2dba2d3c16d071e090c7278c71222e29542d38c2098631f5c36143df87be2b2a5dac66d036e07940f4917d260a2d3a121c0c3101a090a1ddc1bf0bbd090e8ac816d18620eec0618def072a467c12191b10a662ed43ed91ef025a39446cc8c3f0cda06dc0f281e90ec645f4205842f169e12f46698c9514c329845cd4b4f876a375a121c16d19a60eec6f78395048644440b68b3f18622ad458a87c3173629846599157125e24b44b78b4f0bce2c044458c44996730c40b683bb1736048c6595111818614d40df9110a35b24b49184243877637bc1ca91ad02da456406192cd024608ec2a981ef03ea280c22d84d1036e01ec9a286530c5a3c8427e80b913ea0dfc378824300be4b4614382d4a59b30c40b68e08a35b030c0df8dc1081a30d42088eeb235a182c00f91409bdf0eec61891591bde3c0c57c4defa59a37bc8958af9024606826f7cdef03dd4b36061823b15f14b1620e9356a5672a0c51251119b8244442ef52b1815602a422051f9963609b45c651598776030c0b68c310b6a38225e1cbc3172538266598b9a9bff09b41358aae9bdf048c57c4c959bde37fc37f8e0896772cec5cb4c4f8cb21c0a618ce4f07752da63688cc8969f3254587888b194d2bee2528c26956320340614a218fb21b0a1ddc3bb01860e541c7880b15bd270e32c8c30936f1cd44c043bb8186270c1dd8afb176a26dc5588b1f194614bc5da933f186e2882558c9b70776270c0618bb5186e030c5da933f15f62d3c6278ab116012d3e3e18c95161e25b48fc88f304da2da45b949b793860eec0618afb1612308c6348bb5186e2ed462884a50cb21f7c3e1841f12de26dc49788e3169d2ed630491588777270c0b68a27077631c45da8b1f1946107c788c5e525d92ed6061880d02da31c45da83bb1951375e329860f16cd2ed62978bb496b70f9c5af49c382da3c4457d8b3f18e22d6c61b89c3129a2cfc6238c4f14422c7a4e1cc9513852d6e061880d037e104416f8c3518e22cfc3e180c31d9a2d6c11d81f100da2c9466a8c470be2375a788c16d1e2146b60db8c1896df2dbc4b84f119e22334a885ce0706313c460618c8f18e214b44068bb5964a107c59f8a270f8633541af8889195217945da88f70a8a040c788826d075e2e6a444c0c3037e103420882df068e34bc30682351f4a07c4250806d14da222418a4dab9b5646b27aac6d925e937ae056862c9a5f030c0df8c351dd6007c05d84b10c163e9261bcc370bca179c6114c3798a217c46154b859e6a456a511c437036e1032510cc69083e463a4e1cb2b18e92536297853118990ed628c8515017505b640580c3818605b4655816d01860ed465e43bb837e14e461b43b582da030c662816d018625345c383b5072a4ba21dac0c302da2c644a683bb2156326c5c383b5138631f47818a21269d270e3ef84230f8e1c944b88ef71f16270c6f543bb82da030c1dd8b86929b0e3c69740c3818632c40618a230fbe1c8432c838f16fa2c4c5ed8cb70186288c4f283b5073a0e6c5c2894d25c92e160618a23071e2df45c283b48187442c0618f551445442e0618a23071e2e4a71dc26d084622748ab4bdb8f864c2a59dc6d91681030e1da80c31e06288c1ca934f14460ed40618f03072a0e3c59d4b8594461efc1ca8dc1037e442a061cbdb1446) (q (ReplayFast.packedGroup 6 0x27443c189f716c622ac404852713fa142c38f914501d217bc2f682e1135627544da812323a202141a981f308a206a49f488b89157010c020822127ce48da3c1c04500860f5c3df89e50f0620244fe478393a2489c4e393df008a010c1e880470f061b3436a93a313dd1e0e4e8850b08521e0c455890d27c640740d482df0e2e1c6c40284a11cca176c4f1478393a2011c02288d3103e1e0c3998ad51cb627ba3c1c04500824f843c153f58e921c5a45ec9bd27e227940228043008216dc0d281a30442040c5a883d10852277c022804107ca10744eb89af223623e445e93e108a14fce47888ce8497010c02081a51e02092a9f8c9bd07ce26829f7c0c700a14fb633390bca3ab1ca48ea50ad8f721edc0df90ad21a12a164de8a030faa2a127a5c4e7049e3d2a9f5c4a10e294fa645393e2a7cf048c0ce4e0f8bda383a9f2c1ab1f154f8e1c4841707f94f861a982d29c230ee4708454b8be6152a9efc04500864f763de87b507ad41be3f18389102d2046015881120dd4f6e2b09086a7b339e416f831ea7af42f4179810ca7ab0d248be9218a48b1af492250b9884242e2911c4d92445425610190949e530ef4794533d8dda4cf2627c721189d39e63908e7894b7107452d49e98f8e27a22e0c7e10b8117fe01d85fe9e470cec79152918ab64a42916c7c324593d3601d8f4ca0f70d0c83d523f807648fa9e9c3b7251d3d8e34991731ec60a027a5c6931e96484a9e8c877104e0134002827ca10f05bc91184871da225ec0088003210d34c60338d30a5ef1f0c97b53cf81c23dea9e6c5b50aa51d4e20f835f08a11d463a88752a79712c42ec53c9868645829e3c22b0bde18ea9e2d3c5199e1ca462053c58e3e1c8c62251b7806a00dc0f64a6b815602b43b44a558e2e3a0436541b594aa1bbc8db8a55036a29ac9ddc08525f129ae4068a6aa763316c1ea518582ba4612535ca6b1c113dce96092d694d729ac7b993b10f7a1eec0da8a6b14aa1bbc6ef8115277604040a98adea7771ed43de80f727762b7a9e1c3a725cd4f060a983d6a7770f5c1ea828b18b54ec652a93998dde19fa99ec36f0e9e1e628cfc7b70f720402535ca55277e030a0daca550dde20cc0da8373203233dc33f83250cc600d403c880d08c64cf400e91f1233e29aa0dac80d03692c0e3309106836b29543778b0308be20cc9e080c31ee64e6452a86ef16064f04419845f036a19840618f730046217408d8b3d01ee03f49dd8af90b764ec497690f0a7773c0c56f91078fb20a3c99440d181a2022a7b9ca4f16a106d652a8b032782030c8838a4f0dde117c419802302363dcc73793bb03693dce7b983772761441e5818a550dde2be49e084bd16a2117c419867f0f7606d609185531e0611fc0da910705ba3ad40fa41b586ee0dbc0da53c194aa4efe37790baa77b323c610859918e12c0e5818462a77712ec25e92db1d952c0e4068a550dde19fc3318037006a030c0f981a916053dce88381f51ee602ac9d853b98cfe4ede3de87b507a94ed633293b3850e09920dac7970f1a06d29d8c08b167a07d41068248a20f022c883937ea75f214c41153ad82ae10fa9d5c6bb0f814ea62978548a74f066416d53a5843e10fa5f7c5d90bbe185410c80ba932326442f585f117dd4e8e3ec86c6a3e34d548f853a18a6a14dc0e851f19cde47c4011539f81ea07ca9cec79709a54ace10681d09ee7341c7b992b2827300dc09c539b873207429ccd2db00454e5e01181bb1d154e561ca8a68a727074405780229e3304547f04d9986460c941b6830294ab2e0c6cc8ad91e320fa452a4ea39d462d329c8d2d916e50c4e170831295b7105456d538f824647329c6c46b191d4e2e4688e5a95ff178c57f53898e8e1c5a9c3c1bf03e119c63eb8670a70b3a049ba5383890a305a7b0cf6118a617b46114f618bd617c46194b118a0a17ac58884c50f523d829c0c7310a0a17b48a2537fa58a1e629bec21f08194dee96091eca6f313bc31553778bd618fa572c7b715c94dd63628c311d8122ee0de88baa6e70cf417f51ed8a7247b24d1cc3113454dae05c936aa6e30cf41a18716a6df0cf417d536d842a058a9b5c0ad06f14da610a80f702c14d9e10b81d095f731d457d8c86a6cb05240048926a03b105c80e5363868e0c0a9afd2e715d14d7637f82e4a6af0f5c1e9821b02c5169e33185a69bd702a46f5535195a20f945c64b798f8e2de29a7c34b05314d363fa85de9c470d3c3b64c2588d6388a581cb03196e2e6c5f592df184a38aa96fd2df16494d1e2ca859125a54d161fb8a14a67b3b2c011852101624aca99dce9d200e1e6299cc53b02014cde0aa819ea5b714f40de8b450bb2176c25d81bd1d9525364a692db18a14cd605d8619266706e42ed4d8f8c46363a8f8c85d023606ec08081ef032247c21d6d2d507594cc63ec92c10f814cae96a87c0a64b1cc418c531587ca2b02985cb6526130f94563530587ae4bd607d87c0a5db02ac054843ea5cf2ccc1708b92a5bf334c1708beaa5af1f6c33851b7a36e19fa08cc67f0f7a19941d7811900454b561c8839300454b061cb92c0949f01140588a4ea59b2bdc58985a316114b2e0a9819ea58b02ac056876c8b4f169c38b52c18732008a95cc4ef0a414ace3b68798a48b0d3414c435986720d62825c22d176b17b42d24b95976a4d22535ca6b2096) (ReplayFast.packedGroup 6 0x35ac6b387091ade1a4c151873f207209f2384c04303ee1ddc067834b079202ec06c8d27058653d483894131ae10c26006832f0eee033c26c803f107e3eb447688b70a260c243a04457857235b2184c5ed08a6115c00980cf09b200fc66c8cdb0e46132446f88e3128a25bc3848309082a3262a7ec2c50eee0cbc34384d929fa25443a154fd8eee1a1c242893f0dc953eea7a8d72a9f323244149131000e0142a7bc9190e8553d619780cf0542121c8108d6f0eee13646b6802b00a2208441488d5112e0da418283071ae214a437b8740a9df086ca77816702c215d400c8d7d0906122c6bd8e931a4d53be0d494ef1a4e064c0c78d7d1ad61224a79cd8120c653c62278d72a9df086c024848b090e12346be8d7b1b0206442ba84ef0c8241dc3158625003203e407d88030f8219f423284cd0bbd53b61528d6c912b095444a8d770556484a44ac255067235b4151830704fa1a047618d790dfe2254a75ce951af553a62278d6a912b1ddc44a54e78676137423d86270aaa160c2bc86811afe35f410594e58e86459c48a8952a9c71dcc3ba8d7b1ae60d044bf524d901638227d9c5550b0649346bf852709d2082c7d946a789ba0324161877720ae0152350c6a70d41538603c81f4a9bf154c780813c97a31f7c5e854dd94720f9c5a654738a6651caa6dc5770ada1f026dfc57b0b023c7a44ac0cf1129351616e829c9a7334e46a281751b7d34e60c38d389f070b8c7c191fea9b34fa487854d78b0e1f02a6ad2c121e12f463f087e317a1534e1968a84a9a305bc0a654cf83f6156c0a654cd89b218dc2418512a997056c2db413b806e04eaa64c339056a3f120a8c1510201531e018805ea98b463419154c389d239d28a1c335228553060e292aaa56b108495a53e78e8e4f9aa5fc411042e102aa5ec7bd0e1e4a0aa5dc7c108061c6a53ac421082a29d28d9c723236552e61158f1aa96f14cc4f354b58f7a1042852c5ed214952ce284863ea963108c037810f03c5290620a8a40937f1f0c4df54af8f721ef436054ad851e0b5a6cdc5310b9536166c28d9aa56b17bc95a49938f72264aa55c55108cd1b1e14786c70f7a0f4a7e7c9851f9e480aa2dc7d10cce516aa54c5390bc1529e33086c10d961baca0954a5851e0dcc37682d4a35f1f448d74b6386460c945b18fc6a947177ca0d85d8937301f44dc8322a9432a1c2f58a92a93f52741779360a93b008c0e38e8aa93712c430585d8a933198c179839d217a3fb420884f7038e12e2a4bc2f3127a525619180d50111524e21385ef129d52463658ec10e29523e165819c92eb13dc8084831906225d2a46c4b30e29522e2ea8eb6a913093c153827ea90f17dc7834f359e6a19caa42c8210099520e7e8805289a3134484b51998cae4662a40c0df064951fe0878a7ca8fb01d42ec4e298e4238a25fccc5d17f232aaa3dca87021629baa3cc16100420a7a1b7c36f05160b6aa3bc0d503e951d623c859087b71f641ed5473a00e164a200c38905c21002a38c6670e2d51be33387550e2d51b61b88324a7b30d4c9ec546b8a0e4422703c2e1247a381c4aa54698ae23b02a33c5d1097d51960798022a8c710cc85852898bbe4a242ec546188520fea189c4190625517e8be82fca8bb0bbc208545b8eaa1b02a2cc01b08c9023e019808e9ee73dcc01153c989fa4f226dbc727057a0b0c6db867aa8af12d47d2537d84324df2a2ac7d10eaa1b0aa29d2c125fd514629c84b8936f1b544db4a0f8a6a0e540e38a0ea89f14cc068c7db02b6163a016c02d01a1434e29990d2a89b00dc8d84ef1a45614b477851a78a62469aa25c15b034551261bb82992713199c9c454478f164a9aa22c7472111510e1a493ce8b37320c526859b18c5510619b82809c631edc718502189ce4082a1fc349060550f62768480a8770a3c16a4d9f8f8a17cc4a74d9b9aee367c0eb8d9a84cf099c1348b86a8731b74660542580565092a1bc2c700a950d6015804e9a7b05c40c081851a7950ce15693d0a86303cc099542fa2fa0beaa16c217080e41caa15c48b091a36e2a14d17d1dcd509e7a9907ca84b0ae40264af18e561c9c578542381f605a2a10c4eb0975507e00c8464a83b0e2c1fe541b843207227afcd751ace35a46b78f5f1ae15066127827c9c230ef470854179f2a505600c8f7ca827096c1a28296a823036ca07c33f070150369a4820f03dd4db607b936c9aab00bc6aa540b81b209220b2c16702ca02a4818540989e61202a03d0a108e2501600680131dad2c1e3308b06a80713a43a25401869a0a729ffc15b034944062fc9100a7fb4b0453453fb8bde46f29fcc28d01754fde3dd8b450bb54fc627a84b8a7d31efc3dc858ca133426434b53e78cce1b0a9f0ce6705a94f7e20d894ea7b3252c9ec4c7998f21c0a95cc617210136be3e18dae95d717c42cb895915d648aa4cbc32b132d496e65e872d1881489e5d883dd1719404e17b82eb01853f5e10680e11ead3eae0678fd6950b00e47d549fd8d62189a4fbc0dd0082087c7ea49e39dbe44fc333848093ab0d1405d49b589be114c237426385fe0bec1318714935703dc92d490d8412404a45ec0dd0c824ae2455c6630e2d1e0e2fc824b8a123c1a074ca03137a277c45e87c727e22a144f280b3014e011402183dd07ca10744e289af244e0f441eb89c708521efc3f1824b0b2a))) (q (ReplayFast.packedGroup 6 0x35b2a05c19b0c8a084ca05551783ee07ec0fc8d671ad2064c2ba80f702c5534e1e48d6e9d2754546b5848529e50a8e151824f0656033c27e84f71afe35e474994e8a99f359c963c1931af93a4e03584d9007e545474988c91eca3cc47b3827b041208141d98d67210635a2749c4531d264a56238868d1b01490ea8a803f1ae6033c15c802b00a220844608f45248635bc195824f29ea09ec6c183b309fa13dc6bf8d7922d626d410482050aaa359c8958d68a48754546b980cf057200ac028882b11da20a444b882111821354921868124aa360c27e84f71afe35e403589b50aaa15842ab8d671afa0644a3c936d079235a46ba820329a549566b982b9019e0cbca7d8777231a0da41838d70a48713540678faf1af213dc6c1877706130c24289506781b245446939515057200ac7524f7d8056424a799c1691acd2ab66b6912d0036097c12e8f3304b602b406c80dd01b635cc18e825b1ae20c1c6be8d7b1ad618dc23d86271b7e1ac43298d8105762ab2799d4db08f602b402f4c67a9e235aa4fbcebd258d0ade15b89f6955713948338d7e93ef3ccc6b7817913ee319c1938095013e028c194832d065e05346b88d751b063b4412d8827284a349c7be8d7b090626d423a8d790d021c4427b829f1c4610cc97149f7918e232c768882b299e052c0a68d6b0006024c1038209009a35d46bf8d2706962aac4fb8d8120cb16b46bd4c679e6635bc0bc8c671a4e031c2459425104221140a5814d002202842374c6782f2419426c8483019e11bc0068c671ad62aac2cd8d80a0cb35ec7bec59500623a641678d81091226d492a8d789e6705e419583bd2486093c9518d83252a21dc43d8f451da2232c41094cf029605346b580110006024c103820908de01346ba8d7f2a2a349c1a7906495570d4c75a8d8301b20104234834d0d560b3c8c68299053a49e46b8801b072e35b418e8d7d00b63df41838d67056e156c55585911d7a438a75acf331d6a359c8318d73243a05ac9218d6f059e505606c94c6a4870cbc27395010d260ef4140887710f63b4446592430295487606c9270a3eb1bdc8998d709d6b036475a4f3381b23ccc6b38eb5831e49c2749c45309be26d423885551d26360c3498d6f059e49e46be855b1ace083c0c7941502c53a4e2aa8eb51e66359c1078e929e67156ca894e9381b2063c0b1936d02ce47d400c8d6907660d0c1a78349069a3a4c02d8d731aea35c46b78d7b0542033c12a8f329d6b155405b84fd1afe155c2b08d7d1ace066c0b180191d693a960648050920b0cb46ba45adaa26166e06c95150082136401f80312a36003400984531af2166ca8b84f7243a1a342368d6f069a3f8c05d8d6703ee084c1088d7f1aea18c47528d732a3a213c0bc89050b59487606c95150082136423a85550ab6155c6b38d7f041e063c7be936d23ea4f2475e82a11ad20d346b98d75040635bc067921c8b3700c42ca86cd2a2a13642348d8329fa1a1c6b9951f08ea15542ad8d67041e063c7be8163059603ec2a986c50b35547e3b986872a3d546ea8a951b1b061a1c89887732a3f23244a09075057f0afc6b6551b81b2545426c951708e211bc346855b0aae35bc6b38d7f069a083c27e91f4aa2f0364a8a804109b2231c4648f651da23cc4475951b2a3a35cca8b9518aa3b036402083432792458c05d8fe31afe35d41068d67227a0ee4486551b9eca23ac4648f31118e245448180d92a2a136427e8d7f0aae18c4a8c8d730b5a05ac02d8d6d05420b2c6b7868d049e09f404f9166aa33033c3bd8512aa2f18c46bf821301760c9c1a4834d1ae235bc12a868d055e09f2a8ac4870906349ca89cff71af91c2618382a306d10c2624384e712ee3ebc23a83091af217f43848d7ea57f0b2c95f805eaa230b2402948d98d0e114c37f8e5f1f9223642b085571eca359c6be9131091a349c0c98fdeaa1f1214a84550d85e601d427a9466aa17055c1ea55099d8235da8a4c1711e913a7e97183ed080e35a489e92031e9245246bf816b02e2074c74f8d6aaa0b00f441f8ed710d2004c2575503aa06349c2278d732a0a35a40338ed72a0f093c6b6550581b60d049248d71008209dc10b80bb080e449462d83b31d9e01ac4f88d790ebe13cc362880905a20e02924c0692491540e01e81812a0652140348067076635c48928d68aa07249c76b8821000a49eaa42c2811d9e3d140009484aa030a8c6b654ff8d26139c7b28f7108e2004c90954f5819e0ce415694c9890e4082a10c4cd284125ce151830712e541c602080dd1d79419e26c906593ee35ea81cc5d51dbd3f16195803d1dae20f4449824d04aa24641828d710e7e0e0c77386f7080630d27ddc6891f5a532276ec4f3008e45046b882551dba0c1c6b64fad8002002c8324fab8d02084c27c80470d7a1aa46b78d8106560abc4d5908d017635ec06c8d2709263eb47d58d789f5b01ac26b8fc49f5713e41098047135602ec06c8d270d7a35bc76085831e533ca46b349ab869e25462228d7491d3359c8aa8fba847b13044748d750406081c6b48d67135608f43fc926491d313d4049809f03ee20148178e23087e1dbc37b871107da14446b8906711d11c2626c8fad12a223547b288e708e23eac00984c10e113eb6197877709b21d0a384c4f5065e1ddc26c93f11686175437b8d69040607e41008d6d1aea) (q (ReplayFast.packedGroup 6 0xc9c19f83411ade35d412a83c12a7f0a0c42591feaa7b360c27384e909c635dc6bf8d790ae235f4a3885711dbe43a430486171bc50d662718358a8331a042aa8d6f04aa35f46b3953d1aea0d3c3eb82091afe25cc3dd857b0d9525ce6b382091afe08046b486810aaa09546be953d1aea0d046b9834f1b061f5c2c79419207235e437f89731ad954f619380ab040e0f0414188771da205340bb816b1e8e349aa0cc2df0eb251c2554c6811afa0c9c0188d271ada45540648491286a20847a28aa91ae20d146b782a728312aa66b6868105be502c6b7833f051a35cc18e830705722aa2a9dc1fb03fa54e66b394d1879235d244cc0690d7a35dc01f86ab1b0202f405680a90156534469380dd01b245246bd8d6b1ae613643bd8329060e0aec449836903fe22646bf88ed2a2e53346be54d18d7a35dc3558d810d0202f4056802b091a0b040289093104220a46bc887d29a2225c6b98329060e44cc1b486f70ef635ec26684baa9a3038c6bd94d109b213746bb86bd1b05534606f8d6b01c635ec05e80a9108a2304015868100d253446bb908f12ee15540089539013e0ccc19a8d751b061ad435d92f51ace05bc2b081471afe0ecc7ee52f5879205a407c92f4aa7300e473a89271ace07e40fe8d691aea0f2489554d181be35ac05e80ad007201a435e8d83066a39d44938d6703fe512677e847aa817094419882a704f947b60718d7b09b2136c26e8d771afe360c2c193269e6f3cdc0284fbd81b6349c01580df1ad6038c6bd80bd015607ec0b791ed1ade3ef426b84d9241235e46bb8299053e502415083b30aaa013479c94d09f7b3ef4a058d769f7b037c6b580db1a4e05bc0fd80690072038c6bd80bd015a02a424390870ac250d42aa8d7f104220ac412892711da510c19a8d751b0640bc402876f1f7a18aaa05c0ad0c4d482626b84d909b635e46bb8d7f1b7e50228f6c1fb066223727d3c16b02de05846b34f8786520c1c7d38f86a10713dc2758d831af61a1c6c082cd059e53ec6934f338aaa15847994ffd841208140ff8d671ad235ac84192431a4d05e61a5802101fa05e43e092d70fae0a7a0bcc0e7004204fc10b8555069601143da86b5053e0ecc8f681790296213c46590071aee330c75e902f241251243868d731af2113c4da8d6b2a2a45420bccd6702f205c40ba8d7d1ad6349ca0580d91ffa164a8f6c217078a0d2c12d840706061c3c8f692d703a154de46088452a660ecc1e48d672a6b05d40a655339cee399c6bb86810d5611d42468d80aa630ecc1e491ff1acd3bf62c18d7e906b087c40287110bbe18b22c0c4070ba6011c10f84f9228202f42c08d7301b6349c41a8a5f91ba35ba41ace8106e2504c8c687d9078a1adc3e04581880e174c27c821f228220d46bc8ec10baa297c2c081d10e263bf241ad183080e174c27c821f228220d4a97ce211af94b7637b8302906b00ec2038173106a074c8b292dd224a00643339330933b155419c952d133a35b2a96c8771da20ef40a6552586720ef414055238022004c0a4884b04f9548646388c91da23cc40a4951f801e09f29b2c8eb11ce3d4c9b252238d6244bc31351cf890e26648b5c6810d1a1dac3c58d80a293010406d80ba95130ecc1e491491acd240e21985ab888e35d222ac487091635ec3208d7c84af16ac6bf84550aae35f40c88d6b03fe15742af8f451f260ecc0b58039017a111c6ba83c91ade0ac402a8827105621ac4768257124e002c13d425783fe02f405680a9014e336466d832b19420ce46bd86351cc208c4287844d0e5217d44a7897112ba095c3bf868d04fd16ae6bf84550aae35f40c88d6b090e240a22acd7f1f2600e405e8a8908aa121c6bd915101c635ac2d58d7303fe35e4035916b2a3e0caca698d74951335fc488862f047e35ac0ff86048b5723544888f93015a1154243848d1af636040718e91099a147c3c48d730b7e12ec3b78d830dee354c1978d750e7e0f243498d6e88ab056c7c988c108aa35ac2d589039af6038ca7845ab8c6a2ff222ac16b0442454411c80df047e06442438d731afa18c42ab8a89244611bc481844b08aa473c2d5551f83fa0cb449355099ae605ac05e951a9fa3123416484711fa20152a21c06906663d9a7c9c157008605ac1d984d52a4a349ca848d7d2a463e4c6bb84e72a42360c6b7834d01753e4e0ad84d50902010c0ad95252a12069ca958d7b1afa349c04b815702d60ecca218d8309c613a46bc8d7f1f26423414a8d6ea8871a04a2186bd0d5235c46b78d8123ee0ac424a951eaa57025c05084d909ae136c26e8d771af235fc6c1940927923eac6b9550989aa056ca848d7b09b2549e23d8d76aa1313540ad815708f635dc27284e71afe360c32087f90c553e4e0ad952b1afe5424280815302ae05ac1d995271aea54740218f9322a254846be552b89ca5422650c32b066235cc6508d70aa5313c440286410c55549e0ad81570086135427284e71afe360c4028ebd0c561904a91552582b6063ca928d7b2a3a35d47478d7709ce2aac1a78d82aa4b056ca92552382b6548c0d380dd1af6549626c84d71aee3b046bc5523812e02848a880df09b2135c26d84dd1ae635dc6bc8d7f1b063eaca045521812e028c26a848b09ce360c05d8349068635c46b98255055a09eca8fcf3700a954762238d6a9f2706447c9551ba84a) (ReplayFast.packedGroup 6 0x1cec3a1833514d908c605b84d90056124c752882b11da208445f88511182032419f84f709fa35e46bf84531f5e26d42ab85610aba1a0434586850aaa35f46b382310a2239842618d6b03220fba118c681016e02b401584931d4a209c435882310da208445f885101920cfc66c8cdb0ede1de436783ef02d606446b581ff0c6a08c4804844d0bea0dfc742830504a609d21f7ccd919b6058ca3c936d01ce0f246b492031aea080c2e283ef07ea06c47e584a8831f0a841a68501059e0b343558d271ae635b40158f911aee121c26c8ea5104221f44608845117e063c05b924329d1063e6b9834d0ece1bdc8998d711cce4a9c1d98d7908a626d425785bf031e3fde6b38f95879225420c7c5551ae6349c0228175031e15847a48d7d1afe35a410c89d50c4a19140724f918d56401a7c1c7730eee3bd66c082cd1ae53ad616582cf1ae653f46c04e9b819e53a2582c0cf1ad62c1434694f2960b093c0678d6b019a05c40fd804104fe21dc768814d2a06113c2b083391ae635fc6c180db1d792ab61688f9e927f0b2ca784917a9ee3602373c3b9049e0a9419b827b10ee3dc47688f670b5b00240a342c5819e547215bc3b91acd063e2ad82b6819f166c74d82c51b0249e46be80cf127e35da067c0cf058a0afc6c040cf8b36033c107818f0b5a35cc165833f209916b6373859a819f166c0678d7501b216b46bf821309f23efc89746e7819e25422d6ceb51ace3bd437386810b36033c6ba85f7040e49e46be85590b5a2ab448b916729d52ab62cd918d1ae23bd46c184e9058a360448c8aad09da13cc6bd8d790ee6450a556c919116a166c8c68d7100d23bd46c184e9019e35d419d820700760b146c080d9155a3efc14d8d7307661dd4900874105c22c14a754ef58b363ad455692449d6b166c74dc0cf159235d2373c59b019e35d43738ac9859644ba373cd8309d2166c0678d75067617dc6b38207058a360493c8d7d0ab216b437384ed1af61dcca7246e789d2166c0678d7506760b146c080d91f7e35cc3ba874312a624548b386e68b5b49e42cd80cf016a2ab414c82970d7e201ca6c8ac88b37544c74d8d6f058a360490e818f1ace0ef42d68d7b0b36123c6bb84fb264e3bd46b98ba12a9e41122d6c2c51b0248746b7818f1ace0ef42d68d770d1a12242ad8c17174230044c98a688b5b3a6c278921d031e359c2d6816b006216541508d6f2a8a3a747478d710d02155477a88712a5a35cc0fb941912fd3a6e2d682a11ade0b146c080411b061a247fb80311afa48740b5818f1ace0ef474d9525091e122443b8d7b1aee3b4474e8e8f09da1f5c4d185550f761ef40a580e7250d3a6e1628d811fee35f490e8d6f031e359c1de85ad02d600c46c18689054235b4127921510f6250c94886e50dc635dc3b787730cde35ec2338e8f23623a6a2d6cd6f01b216b46c18063058a360434483390336063c6be8d6705660ef4140887b12863a64aa68d7a8b5b16b46b98eb51aee13ec77ac0d9008255244d580ba9d6b0b146c092791afa24fe2cd86e79d3235ea2d6c0d90b5a066c03145ad9ade1b9c1d98d7d00820b146c093c91afe0d0c06c83811dea1e3c1828d7b0b5a35dc27d954522c645247f18d711aea08346b382551ad215647c146e79afa01041628d81279235fc1a180d9282e359c2ac83811dea1e3c1828d7b0b5a35dc27d954522c645246b88d75041a09541e08f831ad10b1649f8d77058a1b9a759c3431f2124fe49f8d6f181b0b3c911493fa0621b9e6ba954328290b1675a8d83019e35bca0a82d11ada35cc7ca84f1054635ea067c0d90062017c018834b0422036402082a105960b3c6b98d81019e02ec6bb82c509e24192162c0411b0616b434387751af6423475984eb1afe35f46bc84890aae26d496186e4819f010406c8211069602ec2768d7b09f6360c3b984f91afe135436694111ae61e6416280cf2a26123c318851311d624fc37390750cde1a04018846708fe46c4606541180820364108834b017613cc6bc84f91afe13ec27682cb2822413477a819b031e203440494c51afa359c2698247192a51d4844855903e6101c73e8afaaa9f0d0410880db0082553c826816b031e359c8188d8105663ffc8b184f909f635fc6c182090ab20ce4812d025029940c68188f94aa9f0d0410880db00820a841688d6d1b02093c7ff827f22c625fc43d84fb1af6250c6c1954d8ee641d2aa5cec31af155261088950aa8b13ec06c804123ca0d246ba80bb1fc60cdc1068d671ad20f04aa2884d1e62551e9518d6caa8b47fc2aa9326aa870b44897c4451ae53e5606c804104223e546bb8eb51b060d3c05d4f95808203648f28d711ada50541688d730662093c15082771f2a09ec4398f4f22661bdc9408d830dfe35e47618edf0dd63fdc01890ff08cd40c68188d6f059e1ac4897503189e613b427c84d52502360c81894f7a0c635ca818c3391af201ac6bf8d7b0556033c6b6824f04ee0364938818f1f2a359c13d8f3123f93ffe34686891aee3ffc6c14f95876603646b783bd1ace3e540c79030a9cf0fdc0d952299b061ddc26e80cf0d020c9c05c855529ce359c01d8207001e35bc1a28d7129ee45da007c20700760f0476d8f671ede3dc400782829db7002400592288e131ddc067832706960d1c6b78d712a0235b44388edb0e1149069208d6caa83)))) (q (q (ReplayFast.packedGroup 6 0x1b9c0b88d670436085410e8a151aea35a46bf8f7100ce462c8b446e7812235bc7c68d7f23161b9c03380091ad2085410b8d671aea27dc1e090549f1b3e3410e8d669f1b08646b4821f1aea02446b783c11f1a41564259054a31713948c58d76a0ab0244aa38d6e8dcf35b40488d6f007a07dc052883d1da23cc450a86e71acd28560488d6f043635d41db92a28dcf35b40488d6f007a07dc4fb913d042e1b9c6ba49f7812235bc0fb9054927f02446b78a151aea086c10b89f71ace35a449f8ed1203d24fe50a8d7513ee08446b580c5012224fc6b7518b89d241269408d82927f209c49f4a15942a359c107951c9e4711246b54a15a82a02446b783c1066e07dc7918a151ad6031446e4f23812235bc4268f31056202446b783c115934a3c6b64ab98f1e149a4fbc211043635ac0b78d66927f3e746b6429da2fa0c0a075c303097e0fb48244091812203ac6b580cf041e504469340eb81d62b240c0809181d60a74422893f1ae60b2c0488d7513ee547250bc0b70152149a4fbc20f056e28522acc0cb018e0f666b580cf1a4d024614e884507b203ac0fb821b042e15646b3913d1aee02440a48d8313ee452a49fc44f088a35ac1088d748ab307dc10d8217043e359c89e92571afd0a7607588210ab20a74693455981d624fc6c082cd0ab235ca49fc0eb248a35b40158ab924f6014c6b5848d041e35dc6b386bd0122360a2acc0c72a350f662ac8d2701d60a3c1d992451ada00ac49f8d73059a360455c8821108a0f6450b4ab9809a014c064848d1af63a746bb4a179aea0ecc422951d142b083c1068d671e9235a249fc5591a4e00ac1d99245018e0134410884512a20f66108821b042e35ac1ec8d668ab303ac14ec0cf127e35aa075c0eb046f083c6b5821b0b5503ae9228d67046e360c9a2829d01d505de358829881d7359c92281f71a4e505407580c5231635f42ac81771da2209c832804c846f359c9228237142e285452bc1751a4d28566b380cf061f05c46b542378152006c02f8d671a4e08dc6938d67044205bc8c58d7d033e4a4211bc17501d735ac1088d75042635fc1068d69248a02d411b8299052e285c34083b31b063d24274833b109a03ac48c80c71e4508de6b582111aea083489e8d69248a02dc05a80af19b2336c126825d04b635b46b8841307ee285411b8bff1572295c2f7842103c6219c3f8830f05c6509c440518b9a4e4914062816f2316360c50b8d6d0056013441088450b5607dc10b89f7227a05228c5cd27243a41940b79245053a03140fb9469009a00248c55469a82a00e492281f7018a0a747cd8f251ad20cec10b8d748ab335f42ac9474a48b484415080a9298d48461f78d26942f02d414c86ab1b0249146bb94692422349c2468a16a8d302d414b81571ace51a42b094759afe087c10985ab1ad551a605a829702ae359c6c083b305321a040fb814d109e3b444658827268a349c2468053000e11ca9a2c0cf0992319a948cd2703ee35b40159291268a35d4108821b042e087c6b58d67227a35fc0628559009a3ce40a453459a4e4a4412d8d7104ba10a4a348d6b041a35a42099344a8d310a42d552919ada0b0415c8d81252235caa0cc20f030a35aaa0bc915118d50560c08d6b041e50460ba8d66a6df06046b5521d89ce13a42718d771afe51a46bc4f239e4635ca77ac56108e90246150809104223bd46b54ac9927e349a048cd7515920242818d21d1ad502466ba82a11a4e40c40338001001202446b4820d1ad605bc02691439042211483e50319a4e05d46938d750b5635ac8189065805635b2818c2131afe13a4106913d1ad20cec150803b03ee02dc0548f25018e03246b98d7b059a36041dc907d109a3b4445a8827212a48040298d7107da125412d936f1afa0dcc7f54ef5842e35a4033893f1a4e3bd48328d6c9deb0cbc8a18ef4853b0ecc05480b5052e504c14e8d711ada01a419a92c320ca40c469352c3877235d2948c0a90d564146a62905087b30f646b45279889235d2911d2d708f548762248d7281d703ac03381f707723d328a1c0b7015202bc6938095066a0cec6b88d7523ca086c10b821f1ad6359c89e8d7f02de35b401582c1009a2084422897b24b240a62aa95269dbb011c05d9141064e0d2c1a08d711ade35cc12a8fff04fa031c43d88b720521bfc76e8d78a25f0ce426a874290d7008410d834b04be09741e4905b1ada21ac0b084d500560b042aa816b225a35dc44394d6a25b1a1c246948308e941d60648a84a0cb084410f8d6b298635fa818c289225929b602f8d2693ef096c6b88d6d003e29b435e889913ee35da536c25b1ae235b42aa801f22ba35dc2b0855b1afe35f427e8ebd100a087c7de91752a52039246fc3351b060ca46b988991f7921ae10d81688d171a2c6ba873b1ae2028c04a832701c63efc4bf84f109d635dc6c18d790d0e114c2648d270ef2504c1508f7d1ad91de61e48d6702ea3f42345c32d06761a2a39dc329066a1a2e6b98d8301c613c47df46859b0212140b58d670766132469380c9033a0b2406f8055104221147a48d691ada349c160833f008a06741188b768993036c16594c6898735ac1fac3c90b550fbe15e8d6c84a7037c7f1423189b200ac2498ea5105623b441489411042235446080c90462360c3b986870a2614443708faf0bda1cb426488df128a) (q (ReplayFast.packedGroup 6 0x452405d8d2701be0a9c6b5827d02de48fe7a288211f39462e19c803b09ba03241268f671ee20ef41415071803e08240fd82071afe35ac6ba84f922c527d61cb89f525753dee19c85610d2654fa753c03b007a534c6b3490389ba139c6bd897f1aed00461a6802b054203240248063059a36042498f7b00a23efc41080df06ee0dc44608845122235ac0c090711ace41540088ea71f7a1dac6b88e811206399a838cd6b20e216aa83ec3331ae141c61a6806307923f749588d7f1002136c0ff86350c0a155497a825f0d6a0a7a82acd6b00c604fc0fd907d028e06746ba83b3087a3c3457c501f840e209401d80c9288635c441088c100c600240088927066e0cb46b78d730992349c753918d05420b346b68d811ef63efc7c6c44701be35aa7bdc4fb046235da753c6810d7a25dc6bb4e958192013c2438493092235dc6c08d7d12761ac4a6d847e97fb137419d8f66960b0ab49f74af389f6018c2d6c343229112266b7824f1aee484c43b887b1ee23cc476888cb091216b46bf85570ac2533a2d6cd6f1aee093c90988771da23dc4273833902d600f40678d6b029a35ec06489171afa064ca8b8d671ece0ef42d64917819235bc6bb824f242621ec47680cf1ad653343bb8773122d122627383390d2605ac01e80cf1ad611dc23a800d002200c42448d7f029a35ec0648483107a545c6be448982d6033c6b581ff24b23d9c6b380bd0196064c02f8d731afa0b442448d80955b0d0c7bd499d818a060c0274963819e349c6b782b11ade1a040678d270916139c0c3893f242a35b249fc87b1e8a232c4108471000e014a45ec1911ed521ae16882cb0d891d4624380c909ce0cd43a8820b041207fc6ba8d671ad60d04129886b0d0222f415090211ade0b34440cd81046235b2435c0df0682121c06484e7110222f415090211ade0b341e48d8110d60a7a45ec0df0192018c826838103221dbc6be85570c623a9c23a48818d0e1a4c6c08d6f059a0f244e94751890e0324273803f066a01a449388210dcf35b401583ef00a118de8c682991ae209342c0c33526b90b9606480630d020b1469384870b0235bc19f82cd231a47cc14c837d1ada35c427e84f5049a0c140158d831af20cd437f82e51102209415e80508b030b1469386810192018c3498d8309fa0d0c8178d7501760cdc0218d67040e2372247c0ab09ea1c4496294670ffe45f419282fc829b13bc06e85811afa1904293848f0299166e03483071125123e3ca82a4829b033c6b58041029a123c6b9414d9b0203346bb814d1b061a1c273804109de037403180bb064e16046be86410a4e22f40678d6b2a2e032c404862b099a15542ba8d791ace114c91f8476829b010427780dd00c602ec2c08d7d0c82149c0678d6b2a2e03346bb834d06921d446b78d710c56053434688710aaa15d4a968d668b0313bc0668d77019e35ac1628d81091216046b9859b20e249e22cdce991b0235dc6c186871ae6010406e806301760b544ea828d1ae20c746b6830715e5160602080cf1ad6123e82085aa858b3a6ca7b42a59d3635ca066c4f9019e35ac0208063230611ec2aa85710b0635f46b380cd1ade1af43588d831b020aa41528d7b01ba4fe474c42a589ba0a92154c063064e0cbc16242a583f600ec06486370ee6123c9b28512819b460c0678d6b019a35ec15285811b021aa46c1833929da0aa22c0c2a5019a35ec27c80cf1ad6018c0a682a9064e0cac162d1491ae50aa68c1868109f211ec2aa85831ace07ec11b8d75019249246988d710b0235a2152c0cd1af6033c6b584f908f6160c6b381fb0aaa460c34080a309ba360c9408d81029a0ef4812423787824a4ca20414d855235b2066c0cf1ad613e423d85831ace07ec2aa91830d02010403180dd019a360c8388d75078202ec0a68349109a35c410dcf3123ed03360678d6b1ace07ec4ce4091a5023602031c063019a35ac74a8d750436359c0b882171ad202446b783bd203e21347988d6d049e0a9413f420f8aaa11ea0fbc5791acd033611b8d7b019202446b781f70b36083c1088d271ace258c6ba40c9819203341ec42b3819e35aa031c68100c635dc05b862684270ac44094063846e35ec0318d67041e35ac06684d9042a35a403381f7012235bc01e821b1aea0cdc49388e7043a35fc31a82131a4e121c28784c1014a245405b86030b7e171425c8d788427018c6b380a90426064c9384213846e35ec0318d67041e35ac10e8d7f0c6a35f432982130906155c518815917f9084e6be80632832359a031c2371af613640488d6f007a07dc1098d6b019a0acc2b08d7f043e08646ba8d69227a0cdc1e080671ece3d347b8816b02de349c0488d6f0152018c6b682a1251d0ace1598d75046e35ec1098d6b09b203348438d27012235bc6b682a5077a2c12159c2371af6084c6b584d9019a421c1624213846e35ec26c80911ade166c10682130422349c6b48d7f1aea03242b08988846f02446b786e71b020acc11b86e71b0224fc69380911ade35b49e9824f1aea086c6b383bd155a09fa11bc93f1a4e033c6b580911ade21dc76882371ace05c480f8d69042e16aa74ac93f058b0b146934aad8d021a3474a8d76942b3a6c69349f786a60b52373c93f1a4e033c6b580911ade27dc6b9832b01961b9a4fbc0b515591b9e49f8d271ada033c6b580911ade) (ReplayFast.packedGroup 6 0x1c4477a8d71090a1cec6bd4dbf87320ecc3008d830136005404a8327003200740108299054236fc6b98329065a35c46ba870f07920f2c3e08d671cde03fc6b48ed31a4e0b3c85d84669da705d4749d0651f3536fe03182cb059a35b46938d8100221a2c6bd4601855235dc04d80150146025419380210e660cec1978d751ae618046bc845319020f246b3908905320b2c1668d271b0205d43438fd0990335dc14f82970d020a8443582cd1ada349c7be8d808c030cbc6b9833b1aea0aa404d8015064e00840318601053e0a5c166945b0881180604d83351ae21c4c1978d73067635d439982a91aee005404f8095064e039c01083b307320f241e587c11ace14f407f8d690c021b0464090631a4d32060ba81471da23a444138d7b1ada121ca1a460185320a841658d6d1a4e00ac0ba8f9a8553026c00a86011af231cc6c1833b055235d2639c02122961af4386839918e50aa6193801d00c618046bc84f30176026c00a801900420cd419782a91ae235cc389916319020a7c14b86bf06e20bec4308f0d25ea067457c4c818c0235e4279809b066a35c438983992445180604d8015013e025419380e70042128430083b3073232046ba83c91ace36fc6c1832f1ae635b4844829909920a84693817500563e8c0a34dbf9ace1af48ae853b02f20402640c3990136005419d83331b0635c435e870f18e74b5c8ae4905880e35a244cc01d01ba3f6a300c4a1013600541938021053e452c844409b802a0c9c073801d0042018c04d8d8306760cd41978d751ae235cc9718529080e0fb46b48d6d0c020a5c15082cd06e20b2c6c080bb1a4e1a2c0158d7b092608c47528d77104213e427988511afe480c6bc4601802a026c6c183351ae24b8c19d8d75080e35a400e801926aa0fb4073806307660f242198d67020214f43008d771e423b7c6bf8d79240621547a98f49151205d41ec4601803a006400a809b1b060cd46b892e326aa0cec6ba84070792040429d853d1ace0cbc6b98529075e0c9c3008d79097e543475f80ad09d60e046bf8d7b051e3e0c84185611901180600e8019002a026c6c183351ae24b8c9aa833b1aea101c1e481010a7614f40108e6f1ace0ecc6b4832f1ae60c9c0738063094218046bf8fd909a63b8a39cc905029d18062e2856121161ce4639409b802a0c9c0738021013613c427d84fd09ee35ec6bb8d7f1af2180414f83b310b622646b38561121a241676989b49133008400a83270c020a7c07b80fb079e0f246ba93d520f9216e2438e931a4d20d61cc80f707921032300c09b09f635dc27b8d7908a613f46bf84f11af6005405180e70032007434086ab1b02121423888c310a618041f693552406027407f8d688c03026c3af868109ee35e427e8d7f09f635dc00a832701ce008403183031ae20ccc6ba84431f820ecc8458d6681370054193801d0042018c05d809b060635c41948d73056622646b642b38ece0ddc14c409b864e007403180bb002a006401093550136027414f876705321db41bb8433120a35ca04ec6b52755026e00e801926aa0fb400a832701ce008403180fb0a7a03fc29d8d67097e35a46bc809b0d021af46bb840d1f9e402c6bf409b853e1db4219921925f5005604a832701ce006400e802100c635bc19c833706560cc46c18d751ae635c46508d7b002a458c05d91491ad6349c04d83ed26aa101c6b4809d05fa3f0c6b691350ed21d9c01582a71afe200431a82b301f614f46b384bf02de35e47ce93af24050ace34080a3012a1f0435c86a11aee36042439093201235e42608a3a813b35bc1988d71066e35d404d8407003a00649aa80150672360c01080630e1e02746bf82b30a7621842c281008567201441a853d0c5902766b783311ae20ce46c187111af21bdc19b8d750136101c6b483ed065635cc00a801d22c635ac6508d7b0146027c07386350b8a480c42d8869123612bc30084530aaa4c9c6bb409b9ade0cac6b98063064e00548a48d27066e35d400e91631ad632846bd83311ae20ce46c180a3012a0084181870f087a43341cc92d7100a36fc3aa8d7f01f645746b393db1aed00566b783371aea0c9c03182b3087e0ce46c184f71af213ec6bb845309fa35fc00e8ca11af60cc46b8832b1ae60cdc6ba80a3013a026c07383ed080e35a490188551eca35b412780150056349c8318e9325290ace19c8d8309ee35e427d8d7708a613f46bf801d194235ec1988d71066e35d4051809f013a026c19380e700421d6c18183ed080e35b46b4824f0b8a480c42a885b002a246c01586031a4e18d41594ca18672360c03184f119411cee39d83311add36fe400870f0f8130762aa86310c6a35f46b58579019e35dc69384871369302e27b870d22d9268e0c38d7c91cf11fc6df8d7f04ba097ca6d8d7d04b6006c3138d831ae202b42798d790e3a1bfc4438d27059e017a443c6310922302c4058c1c90931a2419c82b504fa21ec45b912e803f19a434087330042006c03180c9003e359c0b48161110e11e43eb816b22fa3c7c4d18d711ada35bc4248d27247e502a00fc4dd019219a43408733007641c400f8d6f067e096c14486b10d7e48146b88d8100d20cd43b9883d124e2464473873f0dee1bfc6bc84f3227e12ec29c84c12a1e144200fd0710192093400f80630672462c034806b1ae235e419e84f31ada))) (q (q (ReplayFast.packedGroup 6 0x13ec27e84f71aee35fc6bc85c52406114c4354229813635bc01e80f71ad2019c07c801501ce0084214820304520f3c2098857077e135427d84fd09ee20fc6bb8d7f1af221a42e2920308a60fdc30184ae877f104c42b8229079e03dc6b482030852026c6b7806701f603e400a802100c60efc34086b90d4235dc6c085c10eda35c446c83c30dee1c446bf8d7909ca1714a82476d84060054073825507ee492443881b309be21cc2df8d791e9e12fc37b82e68b83018c15782b51ae6452469343c391b21c3c38887c10bbe31da1dfc01d00c602ec209885704520f3c07b8d69040610a404d8d6f01f603e407380210a3a302c1df8d79166a236475f8d710b7e539a1dfc2291816254c6bb83cf01ee35a403380150406026c6b7803d01f203ec00e80630176147441f8869107a221420988b310ae10a4073802119b2114c51d88d90eda35c43ff825507ee3d0484a82e30f8221fc0d9842707860efc32a87250b8128ee01e80630dee12bc2df8c770f821c3c51d4c778ffe16143164c0b84520f3c07b8d6900ce0054101809b1ade00f407c80fb003a018c05d851d107e21a420988570852039c0108d7f181635e42e2920307ee35c446c870f0dee1f0425784531aee161c8ae4c0b9ad22cd45efc5db097d2cd601e86f70e2228ee59a8d708a3b14746bf84e509c235dc6bc88dba2ba302ca6b451d80c6254c6bb84d91af6147426f8d788a3b236c28d851d168628ec3a487c10b0a18aa4a9c58322b9104e11483cf01ee35a4101809b1ade00f403380fb01f2005405284131afe254c26c84d71aee35e42c186b92811254e07c80fb045203dc6b4820300ce005404d8d6f007a0f3c052801d00c6135405d84131afe35ec8a88fd92061236e3b3876b0e1a220e3ff87c0882713946bb86b9200d0f3e00e8063017a032405d84f11af508a607b8d69040610a404d8d6f01f20054073801d0042018c6c183cf017a032405d8d7b09da13bc2758d771afe35e434985c50826155c6be822912a6236ca018e5f0c071bdc46c8d70845303246bd84ef1afe13ac6bc85c5012e215c48a81b10c06074c3178229243e35aa209d173282e354a1e7cd83079e026c6b7803d01ee35a403380150406104c41e8f31076e551a209c0f901ee13a427384e31afe35dc6bc8ee128110f3e6c1809b1ade00f407b868108261f5c1e7888309ba139c6bd8e8f1aed220e37b86811b0635a41018067002a20f448c8744879f03dc6b48429013635bc07c802111b235c41db83ce88271a046c180f71ad2080c214809b1ade00f403380fb01f2005407380210f82199c33088d91ae2104c12a83f711060b8c17386ff1af23024052924910ae06cc2df8d6d1d7e09a44038bde981303e407b84e909ba139c6bf8d7b1aee3b84747488380ce005407388831e9e215c41b81b309ce138c2df8d771dbe35e246cc40d06050f3e8fb88771166425204dc0630136054c1e48d75079e0a3c22284471ae61be68268d6a879f23646bb809b079205741e780f71ad203ec00e80630df202f406480bb1af613ac27884ef1af217846bf88070b8a302463b46f980420a6415088d91aee03dc6b4809b079235d41018067002a1be46bd84d9088a111c6b98d6b059654546b68d2700562a1237cc0f71ad2026c1e48d7511b235dc01082990df2360c00e8063279e547237cc03f0406019c00a801d00c6139c052883f10ae245443489a31af61be405d8a33a2a2038c63346f99af6139c10180e719b2336c27584ef1af235fc22985c50362354c25786030aae1be495a49a389ce0a8475a8d2729f6121c16688190d0e360246cc0f71ad2026c1e480f901f60f3c3e0815d0d6e4574a0484811af213e46bf85e1100e1714654409b81f603e4010829f013635dc0b3c6b70d7e1f0204dc0fb01f2008414f809d1b061a0414b80f71ad2005423481670c02349c46c809b040a35fc27a84ef1af235ec64094fa91b3139c07380210192031c6bd8d7309d613bc1668d791afe360422985c5091a11c446c88c31ae2214c46b920310d712bc35ac3ed25b9026e04e86011a4e360c273803f0542019c04d82a88c0311a4067886b18cd059e07d80f900420a7c04e8d83052e007403180bb02ce349c75a80dd1af5059e00e8063017602f407d80f900420a7c04e8d8309ce00fc14b82a101ee35a403380150136059c154d0651e49059e00e8063017608140fc8d7f1ad645448b094fa813702746c184e70d02019c031816b02ce1f5c3e086a51b02123440c82051afe15d44d1401580420c9c00a86011b061ad414f809b1ace03e407d809c81370c9c00e8063013618046c18021002a1ad414f875701761aac6c087470eaa0a5c1548d77013e039c7698a331a4e05d47bec06324b205246bf85550ab618ac6be864520a928ce06782cb01ba01646b58d731af605c43bd848514653c86031890d028e053c6bf85550ab618ac6be8645061d3b4e193801d00c6026c3008d830042005435a829f0eae02ec3558d810eaa1a041548d770146025400c884f1da2232c413873b090a11c477a847508a635fc2aa8d790c5a17442ea90e51b7f48ec232473b9af6454407180dd1ad635cc693816f091a50da35ac6011b060aa46bb809b002a028c073806307660e646df86810d561ad43aa8757013a360496b80fb0a7a359c3168d7f121a422c4278d791196) (ReplayFast.packedGroup 6 0x35cc6ba8d711ade15641fb803d0786094c6bb89531afe236c6bc920309c23d0a129c09b0196360c1a18d73069a35bc155834f1aea0d246b8904f0136032c6c1834d1ade00f407b8d69069e35d41a48d7107ee09541a18d730ab203ac05c8067002a039c4398f711e9e214c7b382e70366137c37b82528787026c0658d83069a35bc1a48d7104aa0d0c6b98559069e35d405c80f71ad203ec07c80150d021ae43508d771b020abc3b6887904f9032e04d80cb1ae60d0419e833f1aea35c46b783c310e60fc434083b723ed0fc61e188730136032c6b9833f1ade0d046ba833d1ae20fc46bb83b7130d0fc604d80b908f90f0e07b8d690136032c6b983411aea0cf46b883f7067e35bc12a80eb017200540738f4f10a60b9c0d986f70dfe094e2df84bf1af1032e04d80cb1ade0d2c4a840cb813602ac00c80cb05420ab453640cb81d6026c05c80f71ad2019c00a80cb1afe13a41148d77206615649248d71068e49fc6ba42298ab21a4c9204225892a35f2065c0cb09ba139c6bd83c31aed032e01e855901d6026c07b8d6900ce03ec07c8015107a3cc40658d7501d603dc6b48067013602e480d8d770d2649fa065c0b901560d1c6b88255112a484c69380cb1aed03ae04d80b9015603dc6b480fb01f2005400e8093014208140fc82031afe35ac6ba8ebd019e458c1a58d831a4e35cc6b782ad019635dc81094f5091a11546bd85270f223602065c0631dba160c6c086ad0901026e07b8d6901960fe46bb809b040a512204dc01d00c6032c05d80eb1ad645441128d8304a635cc3bb84dd07e202f41148d75013635bc07b8d6900ce110c7e240eb844a360c60480ea8787160c74740eb81ee35a40fc8443078635e41128d8307e2007403180cb017602f404d8d6f007a019c00a80e70042029441e8857123249243a28d710dee03aa221c3f91aee032c81943f9878635e41128d8307e2007403180cb017602f41148d75013635bc01e80f71ad2019c07d80150d26139c1fc8d6b03f220f4221891917be104e37b8744878708946c183f1003a018c06580bb017a08a46ba809b1ade00f407b8d6900ce0054073802109c60f0c6bb869307f235ac0fc80a5107a110c9248857123235fc6b892030d6a1d121fcc0bd019e45441e6d5152042349a1e1c0cb08f608946c184e3003a018c06580bb017a026c6b7803d01ee35a403380f9002a15547708d7f040a171405289150c0d08961f8801d00c6032c05d80bd045235d404d8d6f007a03dc6b4806701f603e400a83c309521bdc1128d7908260f3428e87c10e1e52f46b883b302ba09547e688731ee23d3c46b8f6705ce06b41fc43cd8786018c1148d75079a1102209c06301ee03e407d82291aea12a41128d7907861a0435c84131aed08963868711044a1f02254c3c307e2007403180cb017602f41148d75013635bc07d80f901ee005471187690d021ae4350876f1aee36042098d7917be12ec260851b1fba35ec1d984d9090a14447fc828088270fc400e8063019602ec05e82291aea026c6b780f71ad2005407384df082635fc22181f91ad6033c8a895151026349a221c0671d9e501c1d994ee882700f403382051d9e02941d9885708860fb490143c387e2007403180cb017602f41148d75013635bc01e80f71ad2019c07d80f9002a039c0108801100a1f046bf8205078635e427085c5014a20f441f8857122a3cc443492030c0e0fb42aa83f9060635c48078fcc87f31bdc33384af22ba114c6bb43f180c6032c04d8d6f2a0235cc8a481b087871c345ef422590020f3494140cb813635bca7680ca83630ac469340cb813635bc06584131ae203dc6b480fb036235dc27c84f309f635fc2f08d791b0608142e286ff0786328a0d8c2251af6026c6b780cb082635c412a84d5007a03dc6b48067002a039c66c8cdb0956360c27e84f71afe35e410285c510b6114c0528f67107e3b5c42b8f6510d21a4434a9203036226d425784a907e20fe42ae86fb1f9512ae12a84d501ee35a400a801924261a4c43d9249119608142558d7f08a613d46bc42258196104c6b884d5015a08a46ba809b1ade03dc6b4801509da3fc42778d771b0635fc34982052491032e04d8d6f01ee35a407d806301920f3c6bd8d8309da13bc2758d771afe17846bc86930b8a53b40658d27018a35ac45e8d7d0916258c60240cb9ad203246bd84eb1af213bc6bf85c509da360c0678d6b03da032c6b9822520c61b12112c0cf1ad635bc0648d7b09da35dc3498a8f044a29142448d6c8827135404d8d6f01ee35a400a8413040a07e46bf8d6b09fa13e427780cf1b0635dc6bd8d270d265454109441389aa02b404d8d6f007a03dc6b4806701f2005400c80a5107a3d9c41f88571e6224647b28869077e360c20984f309ea13ac6bb8d7b0d2612ac0099213054254046b986030dee3d6439f460380420c0c1d78075070112ae26a80ad08e225dc2418d27258e3d1a209c0f71ad2019c00a84d5013635bc01e80a510ae20fc43483bf1b063d9c7b280ad045235d40738019004235e41e1830307da480c6bf84f909de35dc6bd869308a63ebc2388d2729de054c7a343c39af2360c26a8067002a00f441f88691ece3d9441e89190dee436c1e185c51afe13e42778d771af61a4c229873f08e2141c25543c389aa006425684c108c90efe26a80e70042)) (q (ReplayFast.packedGroup 6 0xd2c066809b003a018c0718aad01d60b347cf43598d0203346bb809b1ace039c00e802100c602f40648559079e02ec6bd8d7301d613bc27582cd1f0a35fc6bc83b3211503de04d81a9233e008407b8d8106b21564209435981ee360404d81a9233e00841ac84139ae60b347c2839907a90d6604d8d670d0235d407b8d810d56360c157803b019a35dc2738201002a019c41e891901f235c40d783ed08264b8a0d7c0cd1aee026c6b380670402039c00a8f6f0ab635f42b08d7f1e9a05ac01d883710a611240d78d6b03a63e8207cc0cd1aee026c6b380670402039c00a8f6f0ab635f42b08d7f1e9a05ac01d883710a6411c0e984491f4235aa07bcd75035203346bb809b003a018c36680eb069a03dc26a84d9017635ec8a880e31ad649e46b940f7813603340d486cd01d60d341e786811ace08040338d7700760054073801d00c620f441f8927014a22d446588211da20abc4868d7f09fa02ec39d848508e2114c6bc9095085a35c41f6871125c503ae8cf94af0d821eec08040cd81ee03341578d74819b026c6b3803b019a0d6407c8d6f041e35a4100801500ce03ac41e89190d62360435e8d830d02018ca71874281d703ac1ac80f91ade0a3400e8063017a032405d822589da35ea107c0fd01fe059a0a4c09b077a359a075c0f70136359c15980f7076600847c29413052e35cc6b8834b0ab235d421580ea81f3026c6b383bd01ed033607b809b1ace083c96181491a4e13541ac801d00c6033405d9141069e03e2066c0dd019a35ec26d8d7e841f052469380cf1ad6026c0b88d668293026c6b3820f02ea0522107c4d506b203dc1d9802100c6083c05582251b020b1c15a8d731f7e35ba112c6b1056235ba107c2a100c60a5c6b782b5055a36046b986a91206360a0a4c20f012e028426a83590d02026c6b3801501ce015423d855502923b449e88d6f0d7a1ac46c18d81243a0892107c4d501ce028404d8d6710422114107814888fb35d48a08d708887026c6b3801d00c6110a1acc3590c4d110e82080e31aea3efc1e08d6e86b303dc1d9809b1ace008405c829f05670ef46b740f781ee13e46bf809b1ace135410484ed1af60324073801509e635e40358f4d02d602b400c8f4714ad03de04d8d67002a0064031847b0c4e155434082b31af603dc69380cf113203746b5805f1e8e07ec150828d02d640946b740f781ee35cc23d853b0aaa189c04d8d6701ce0d642b88d7f0412053c76881750ab21a0404d8d67002a50cc6b781670d7a03f46c18d6909d234c21acc0f71ae61564313868108f614ec76a809b002a35f42c6915506b23b4441394331ade1ac46c08495286d03de1598d7b0c4e11ec00e806301ee038c5568fc72a790ace313868108f6026c6b380150192110c6bf85711afa129c693847d06b245542488d73109a3b441598f31104e35bc02780050505129e06780cd02e635aa23ec47b088635fc2b88d7d013600541ac884d1da245547988491104e0fe41e18d6e88870324313868108f614ec2aa809b1ace0054073820909b63dbc0338edb1ad235bc07e816687f31564a1b83f193fa3602159c02100c603dc19f8fbf12fe240c1598d7a87870ab4582800504f50d6604d8d6701ce15542b8915502950ade15a8fad1d9d03de04d8d6701ce03dc19f8341067a35bc6ba8d7108f6189c2aa868106ca094e42591f681ef026c6b3801501ce007403180bb12fe452405e80df1af6349c6b5816f03f6051c7a68ed100ce00044138d69009e03f407f84931d5a3602075c0690136359c00a80e70042018c10380eb1ae603dc6b7833f12fe35ec1298fbf2292037c6938d6b02de0abc7a689030567135c6c18d790d7a31cc15942af81360ada129c0eb1ae603dc6b7833f0136359c10380690076005401084d509f213cc27d80a5107a35fc6bc8d831166246437f920107661d14340829e81ef026c6b3820700d200ec00a83c104a6135427c84fb014a35fc6c188b3240103ae04d8d67040e00ec00a80e701d635bc1e080f709aa13e427d91771afe0d646c140eb81d635a407f80fd0136359c103803b0042059c15780b909aa13e427d829f22ee35fc6c183b306b322d490042af81d635a407e80ff02ce11f2129c09b1ace081c00a80e7078203de07b88b1085903de7a98f71029e40348fb40eb8136359c103842905be00ec07381a901ee06cc2df83c301d635bc12a83591af23b7c37b8f5f10fe0abc048825286b3039c04d8d67040e03dc0d9801500d216fc1e180eb1ade0f042ff8d7f04aa00ec1ac84810aaa3dbc8ff84a720c10d6634083591b063eac79143c389f213cc6bf85c51af103ae03480150136359c103803b05be06a41e180a51da245dc48c802101d6360c1f886810d6e1ac489f8d811af21dd437f873e87e3026c6b38207002a039c240855507723dba075c34d0d7a03aa1e1c09b00421354129914b0d7a0e6499c848084a713546c184e909c635fc6bc89e3227e1ef477040f78136359c10382df00d200ec00a885510ae3d4c05284d5019635bc07b8627069a03e626a953d08f503de26a809b1ace039c00e802100c602ec07586bd1b0613746bd9151113235ac23d925f1a4d03ae14f8481076615548ff40cb90b2221442a8f7104aa0f04171835704f5026e00a80e701ee03e407d8d6900ce026c07580cb1b060d0c1a78349069a) (ReplayFast.packedGroup 6 0x90627a948a809f03346bb848701ee35fc0658d6900c601ac0008d79009e13d42ea84b91056189426088ed0c5e143a114c03b1e9a20fc41c83b31196001c14f868112ed05c607b8d7f0292032c6b480cd1aee026c6b3801501ce007401080631af642342778d6b017607ec06e8d2702de05c42aa855b1afa190431285d51af201ac832883882e303dc6bf80cb1ad2026c6b3801501ce3d440358d790baa3a420a4c01d00c602f406480bb09de35ea07bc0cb1ad203fc07e80cd1aee026c6b380210ac205246b78229069603dc1d9829f052e02741508d8302e215646b982cd059635b46c08d27005605d48964171819635a411480f7076600840a48d6f06960a7c07f80fd013a44946b880691b061a0414b809b1ace08240668d770ac200ec00a80e7003a3d4441f89a3119635ec4c28d7902e23f5c6b540f7829235bc114834b0136359c10480cd1aee15840658d6901fe03f400a80e70042243442788cb01ee3dbc034806b001a35c46bc8477080e1a04971829f0e260f2c3e040f7819a35dc0108559079e03dc6b982411b0508a60a48d6f019a35dc00e802100c635d41578229017a03242ac8d7b1ae62ab419f8d8301ee090634386811b020b3414c42299aea03346bb80e70136359c157890d109e232c7a981491ade08242b080cb1ad203f401d801500423dbca21800d1ae211dc1a28681053e0f5487887d513c106be3408dcc829305240d78d73019a35dc1148d830d26090404d8d670412158400a80e701ee3b6c7b74241819a35dc04d8d6701ce0cf41a08d711aea0f04129890c845306bc6b9809b1ace08240668d770ac2032c6b4801501ce018c1a183cf03663d447b7822902d60ecc1e08d6b1aea037c21e81bb048106ce0658d69004201a40358d71036635e2114c1af1ae60d0c1e7809b1ace08240668d770ac2005407383d8835f026c6b38209019a35dc2b0801501ce15640d78d27019e35ac1df8d8304520f660b88f5084530084034806b1ae235e41148711287d0efe2ac809b1ace08240668d770ac200541acc6932a0203aa114c0cb1ad2101c93c41af8ab206ba0d9c4f70e220c0c0e384be835f026c6b3801501f3082446e40eba142501423b40cb819608a46c180eb1ade026c6b38201002a018c1a183cf01f2452446e8d2681f308a46c1809b1ace080403380cd1aee00ec00a84d509ee13f4278883f1af235fc6bd88cb08a6158442d846e8197026c6b380eb1ade0ef46b980cb01d635bc0668d770136359c00e806301f235d40d784d509b22aac05d91511a4e25e46b541af9ae603e46ba85590452360c04d8d670402019c0668d77002a039c0318f6f0aaa15842ad8d7f1afa13f440286430c5503e606585590452360c0758d6f0136359c1008067019a35dc01d80150042018c0d98837131203e40d7885311ae15542b0855b1ae20fb46bf8d7d077e0c0c37b87111af2114c25785bf0c4a191479141b3819a35dc04d8d67003a018c26a84d9017635ec06e91511a4e49446b540cb8ab208a46c180eb1ade026c0d4919f1ace08040668d77002a039c03180b9069e0d246ba8d7107820fdc06580f90366139426f84d90b7e35fc6bc8d7b097e1d743168f790a763dd2114c0eb1ade026c6b3820100ce03346bb84e706b208a46b9435987b202e40668d7701d635bc349809b1ace08040738063067a0d046b88d7504aa55041fb83c11ef615542ad898706b235fc6be88730192214c6bd926703650f660668d7701d635bc349809b1ace0f641de80f687b3026c6b380eb1ade0ef41acc0cd1aee139c04d8d6704020054033803b107a3cc40758d6f0d260a0ea83828281ef03346bb809b1ace039c00e8063017a032405d8d7b09de13ac6bf908b1af103ae0668d770136359c073801d0042018c07580f7017a03242ac8d7b1ae60cfc7df8aad1fb20a7c14c84eb1b0635fc1d982cd1af23604343908a81ef03dc04d8d6706b20d141a5833f1ae235d46b983b901f10d661ac8d8300ce026c6b38201002a00ec0d480eb01ee029476880cd1aee039c0108063053e0a641d9839913463dbc48681011af615542ad8d7f0a7a35f427786410c490d66033809b1ace080400a803b035203ac07b80a51da2467c0668d7701ce00841a6829f07660e644868d7f09fa3c8440283d481ef03346bb801d00c6139c27284d91b0635fc6bd834d279e3f6463340eb835203346bb809b003a008403180f706960d640758d73094e0a5c1d98399020214f429d83d909aa139c27280bb1b0635fc4028dea87b3026c6b3820100ce00540738f4d1eb605c41ec44a781d635cc0d480f706960d6404d8d670402019c0668d77007600542538d830c02139c69389271ada20840ba9424894f129c6bd81a901ee0d2c1ac809b1ace080403380cd1aee00ec00a80e7003a018c35584f1279e360405d8d6b0e7603744108d27108a249c0b784e51efa20146bf44a7851e06a407b834b06b21a0404d8d670402019c0668d770076005426c89a3107e360c46586ab1b02121477a8fdd1afd03ae0d480f706960d6404d8d670402019c0668d77002a00840758d7b094e3e144d182cb1ada360c0088d26894f019c04d8d67040200540d480f706960d6401d80cd1aee03ac6bd84d9014a3b440738063076654c45448f4d121a156c6b5816b1afe35f406f84138c8a0922075c1a901ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0c1a781731ade35cc6ba814d24a2349a00ac0cb1ad2026c6b3801501ce007403180f71afe012c04e805b1b0606cc27e80bb007635ec8a88fe901ba35ac6b98d2702de498a01dc09d01ee35fc02d8d8303660524025809b1ace0054073803b1ad607ec1ec403b8296027402d8d83036603dc6bf81490096013c6b780cd1aee026c6b3803b002a007406793c92a2a349c6b99015029e23244658f3110560f0c0a08054829f03346bb804f1ade545400e805b1b0603dc6bf93c91ae6052c0678d27132e1a0404d8d67002a00ec025809d029206cc80a806309fa02ec0658d69136a11bc6bc80130baa08f425c414b80b6360c0278d6f01ee35fc00e82a1029635ac06793c91a4e0ab46b9414b813a016c6c181b301ee35fc0a4804b019a35dc04d8d67002a039c00c81fb210e05c47a8405b81ee35fc04e81490096032c6b480cd1aee026c6b3801501ce006400e8063029635cc7f48d7b029e0a840bc8d6b03f6421c693914901b613d402d8d7902d601ac7a84179829e013c6b780cf0361053e04e80f71afe00740658d69029635cc7f48d7b019a35dc0278d6f0d260524025809b1ace005407581fb1ad6033c1e6414b819a35dc0278d6f0d2603dc6bf809d0292012c04d8d67002a0074a8080eb03f635ac067908d1a4e53d46bd409d8096013c6b780cd1aee026c6b38015013a053c0a58d830d26003c6ba8341068e35cc6b895010e1221c46bd887b119645cc7488d78829f02e4025804f1ade03dc6bf80cd1aee026c6b380e7012603242ac8d7b1ae6110c1a1833d029e360c6b8884d0d26086a0a5c04b009e35bc04d8d67002a039c1a783491aea35c410383c11fa50276025804f1ade03dc6bf80cb1ad2026c6b3801501ce17546bc806b013a052c6c1834f1aea081c7db414b813a032c6b480f71afe17546bc85bf0096013c6b780cd1aee026c6b380150d26003c7e48d750dfe0d1c6b8409d8172012c07b8d7f0136359c0738093019215646bd8d7308860d0c19e814f1b0635c442388d70295012e0278d6f01ee35fc0668d770136359c03185550ab635f402580c90ab205246bd8d73017219042218343067a18946c18d710d2647dc91a814a809703346bb809b1ace156c6be8555009e35bc07b8d7f019635a400a801d009607ec1038d6b1aea033c1298d271b0602748468d7b2a2a0ac4810409d8c8a02ac05c8eb7037a4aba025c09b1ace013c6b783bd009635d40668d770136359c2ad8d7d0aaa03dc6bf801501ce05e41148d830366094c1878f4c809703346bb809b1ace15540278d6f0076005407383c102f208a46c181b31ece20dc7a68f71050611b4564816b009e35bc04d8d670076039c00c82a104f22054025809c8507026c6b3801500763d9c7b8804f050635ba114c179009e35bc0668d770136359c01d80150d2608a47b38f71050508a60668d77009e35bc349873301ee35fc0658d69003a018c034806b13e235c46bc84f50baa12fc05d8deb0e262b520bcc04f1ade03dc6bf80cb1ad203346bb8063017205e4034806b1ae235e41a485d5097e360c31687130d262b544f8417982f235cc055804f1ade026c6b3803b002a039c00c8f671e9a3dc40b582291b060d246b88fcd05420ab402d8d26845303346bb80150d2654041404179809e35bc0668d770136359c01d801506860cf46c18d710d2601a479691f682e305ac04ec0611a4d013e027833f1ae60d2c6ba809d1e45052e0658d69019a35dc2df85d51cbe35e204ec04f068a35c40348015067e35cc2ac809b1ace00ec1a58d75040e20fc434834d1b0602e407b8d7f019635a40668d77013a15542ad8d7d0c8a090475b8d790b7e397a04ec0cf1a4e013c19f8d730ab2026c6b3834b1aea081c1a28d7100d202ac07b8d7f002a039c0318f5102d6104c8aa404f81ee35fc0658d6901fe03f404d8d67002a039c00e802100c60524027814b1b0602740d984fd053e02ec1d98f6f040e35d44028179079e37aa0a5c04f02e203dc6bf8149019a35dc04d8d6701ce00841148d27210e121c6b582af0d0211d446388cb1da220ac2538297076605d40a544a7819a35dc243809b1ace0a841dfc17500a90abe1148d27019a35dc00e802105320a84a7d82cd11024582027c17101ee35fc0a480cb1ad203346bb809b1ace005401085550ab635f40278143055e360c1148d2702de35ac32282411af201ac40d89a30d020a62157c09b1ace013c0a1814501ee35fc0a480cb1ad203fc07e80cd1aee00ec00a80e7004202740d984fd053e02947688f21100a1f541ea404f82e203dc6bf8149019635a407f80fd0136359c00a80e70042013c69380cf1ad607ec1148d83013a06cc14f83b31e9908a60658d6901fe03346bb8019003a008475a829705324cc43528d81099253f46b9404f819a35dc04d8d670ab635f42aa817101ee35fc0a480cb1ad20054073802100c6013c11481fb040e35ac6ba8645048235e412982af015a0efc31183cf838e10fa1dfcd8301ee35fc3228171019635a407f80fd019a35dc04d802100c6200c3e083bf053e0a64a7d8249059a1a121dfcd83019a35dc229817101ee35fc0a480210d021a946c0877929fa32046b942af8aaa03346bb809b1ace156c6be82531b06032c6b480ff01fa0074010916122ea35cca7d880329fa0a643e086a51b01094e27e880522e9) (q (ReplayFast.packedGroup 6 0x3cc413f83b31e66181201ec2c51b02018c74d8d73029a452426a82cb1ade0a840678d6b008200f46c1804b15e613f46bd8d771afe121434681ff280d00f61628d8100c63a6c6b9814d229213541658d6f007a35b415080cf1ad61a2490a8f71064e3d9c0ff8d7f09de545c27c8d7b122e35f2193cd811ade1a24399806b13e235e427986c4829b3a6c6b982cb1ade0a841628d81019e35ac193834306820cf46c18d751ae21a240fe924909ba13a490e8d7b029a35fa0c2c57902c505360a681851af90cce27b85ac861f07246b442a39aee35bc6b682a31b0653d450a42a386560d4c27b8d7909fa35fc42d806b0192135405c80630546349c0159243150a0b060ff8d6a849b0d4c6c184f71af213f46bf885b08a601ac126803f0192135400a806319b2336c13b825b1ada35c419483070582166c41e8f6719321dec4428f65226611bc23887011e66157c2ae85612136359c1f994d0858302e403182b51ff90aee6b9877b0ab213ec2798d831af20b0412d8d6d1ae20aec8a742c189e635e427c8d7f09f6360c2ac8015053e0a6415082b5142a0abe24982ae856b08241059538855f01ac19784d5150a00947654177846e35fc26d80c91ada00ac13c84fb1b0605dc6c0849305821dcc02888211056211447685130c6235f423f85550af215b42bb8d671e3e082414f83b32a6905de16688e702ed08de27c8279225235f424884f9008a00e40318d730902160c6b3915507f2209415780bb046e0fc2157c0c906960d141a68d751ae2360c103806917f909e60318fbf0023037c6b581811ada00ac06f8d6b01c635ec02480bd002a09e44e98e6705420b340088d71009a36046c18fbd1056124c7c18d6711da3984141d0771afd09e66b6802b01be35ac0718d7b007202f4055953b04f20af46c0804d059a209414c918d241235c4a218fbd2a7109e606f8d6b04f20fd46b34279817a038c6bd84931ada0b0402a8821108a037c6b583b31f7a3d246b88d69088e463412d8d7506e20e0a11ec24d1f0e35c211bcd730d9a01242ca80ab030e35142228d750792068c51a42299ada02b40558d7304521d9c95391f4845335cc6b680bd015a1dbc28985110c6213046bf84bb091e47d210dc02b017a26740288d6b0572037c6b941b3802a018c2aa855b1ace0f240b441b1855a0cac2ac801500c620947b88055078605ac8aa819f876605820bcc5592a32144c6c087772091053e6b3820711d1052e0a58d810a02053c0b9d15118cd053e6b984f100c605cc4d5814f017505ce3c484f10a4e35cc32694e882e33ca4693414b9b0213c407187890296192c293414b8296053e02080431a4e068c8aa89a08297018c0254097808603146b580490ab235cc0648d7b012e02f403180f7155a25fc7ec8d831aee35fc0a482c920ca44b20a4c01500c615542ab8163032235f2049c5591ae603246bd8063009203dc4bf8d77091a025c04a8d672822024c2b08d7f1fb201141648d6f0d1a0ef449f8280812750446b385591ae603246bd8063009203dc4bf8d77091a025c0498095029235fc7ec84ef008a35bc2e0868d2a4654842384149a822359c2ac8d73019235ec031804901ee25fc6bb848d012e052406e8ef5008a1a346b74149891a231c4658ed110564964001951081ef349c0628d6b0ab235cc0648d7b012e02f400a806301720d0c19f833d1b0635bc6b88689056a21c443d88cb01ee35dc246804f22e224fc229855502d635e40b184cd22aa193429040f79a4e15646b9833f1ade0ad41a18d830d120cf46b888711e8a208443d894310ee245445988a1068235d40628d6b01ee05040b581911afa0edc24a83eb0dc6014c1388d6c82830054031816302c215542c183b31afe48046a9887507da16fc02d40f79ace15646b9833f1ade0ad41a18d830d120d046ba80c91af6024c0ba82370aaa3a3a066c6cd019a0b6206ec063017a03246bd85591ae62ab46c1897f017635dc275804f08a635e2066c5591ae603246bd80bd0542018c022833f05963efc556897f1ada349c2758d831aee00ac0628d79091a35ac229804f119620ac02992a5030e359c45e8d7c813b00e47338d711ada01a4199802b1e49026e04e809b1ae10276428884509c61ccc25080cd1ae60b34a09918d07660f24844809d1ace02f474f40cd84b601ac1a98559013a399c1e48ea71ace249c1008d6901970c941c1409d86960114460806b00c61a0435886a50d5e35dc01f845308ee249c238855525ea359c4c281fb1afe35aca8a908d1af5026e43e86ff013644cc6b6409b89c61bfc46a8d7301361a043a2409b859a0d2c43e89d30c6e35b41e483051ace3ef41bc405b83a235a2027c48d2261012e0718aac8077349c04b80a10146012c031803b06863f62025c04514bd00ee6b58d7324f235ac693803b1ade1354031801d027e2014025862b2542013c9328d7909be35dc2b88d7d033e43fc0bf404f80c61354402862b0aaa05bc04b913d12f63b44413951a809735ac693816f027e13540318641076a42a46be819f205e1af435d86ab1aee50ac26f855b145e35e4a28858e8077025c05080a311b900761a6834f1ade49446ba401580c6007404d8d67019a35dc0658d6901fa03fc00a84d509ce139426f84d91b0635fc6bc8d7b0baa12fc25c870d0f821ffc74b92651ad619041da8d7d069a) (ReplayFast.packedGroup 6 0x14c0498d7b009e35bc19f86b102ed03161048d66809f00f469382b11ada024c6bd8d7300a6011c027803d1a4e018c06288211e8a502c90a8d711b0613ec7e340c5807a349c01580c9002a018c7528f9d092205ac0ba81411af9024e6b98053008e013c00f8d81007a349c031814b0f2a13b46c18fc70a4e35c419a8fbf1ade095404982a104fa35b47a2802b104249ec3288d6a8127018c00f8d8100a613b47df8d6f008e3f1c6b882550f2a052c6c1804f07020dec1a083051aea024c43988771e9e24542c082e31af235a476085551d86360c3519471227e40e42df8d531afd024e01e80dd1a4d014e00f8d8100a61e540498d6f059a503a049c01f1b02014c3ca8093018a35e4076c4cd0a4503166bb801f00a6052c6c184e71b021e54049804f007a349c22980ed018a35ac07b8471118603e47a782a107020dec19e83051ae209542c040f99e9635b207bc03d1a4e122c293864d1af903b6035801f00a6052c6c183391aee139c6c087950126013c01e8d27002a018ca7688130916149c6be84550c9a35fc6b581ff1d9e03ac1d98f3281bb0ac443840539aee35ec26c803d1a4e121c0648093009e018c7df8d6f01ba014c0768d7080a7013c01e8d2700c60cf47e3838100860a846b38d6d077a014a076c3310425037604980631f7e35bc6bd8d77003e360401e8d270f16360c19c82b1007a349c06494c8812735dc027801f012602e406e8d80812702e40598d81007a349c03182a1059a35b46b7802b0126360c90a887b1e8a232c410927b1ad6025c6bd8fd909d635fc6bc898522e605246b34097890e3a92049c03d1a4e00ac00a8063029613f46bd8d7f0192423c2438f330766014a027c01f1b0200f4693801500c6336466d804f1ade025c1508d6d005603dc6bb86930d2a1a446c1814b0f1641ec6bd83050192121c26c82e501263a946bf8821104623047a288bf10da4f4c1398d75074603e427b8d7900d6114c4da88110aba158479988410f660ecc4a580ed1f9a07da07cc6931b060d0c3fd916a81ef1a0407b803d1a4e007c6c080971ada00ac150804f1ade1a04064903309aa13e427984fb1afe35e46c1833908fe185411284911afa15e407c8d66844b01ac064803d1a4e00540318ea5150a20841048205041623046b38d691aea161c2bf8c1d0af20744202855320121f04260867d08c107de73c85c5095d06160b58141830a359a04bc04f1ade1a0400f8d811d66360c3498d77012e03de74e8d7a812f007c6c08097067a03763c98380819b124431890571d49025e064801f1b023acc6c1804f1ade1a4c6bb86811d8635e4271806b067200f46938d7104aa1bfc313847f23064dac6bf83050e32160444388851afa47f40fb4093854e093c0158ea504ea21bc414404f8d02007c6c082cd067e46340278d7b0f2a0c8c1be404f8d02007c6c082cd231a35c4031804f1b060cfc8f980931aee00f4693893b090e1d446bf84f50e3635e437f803d1a4e35b416682bd1579013e1669050803f00f46938063003e1a0415f804f1ade011413c8d6d012635dc3438d83009608c2049c33f007a349c0bb8224809f007c03186890d1a360c6bb83431a65007e00f803d1a4e011c6bb848d139e007c023804500861b344c9924f009d014ea44802b1e6d013e00f8047008a00f46938d77091a35bc02189c11acd007e01e8d2705920a946c186cd007a349c0318097003e35bc362833901ba3f1c05d8d7101ee0d0403488711aea21dc7b88f4511662454410804f00aa05ac0a08d6722aa081c1e0921d056d013e01e8d27092a35f4710921d22d235fa00fc097054a360c01e8d27002a018c7df84d5003e35dc24680cd1af613ac277868b1af235fc229804f119620ac13f8d6d00560c9c0298093060f05ac0b0427f807a349c229804f119620ac035848d067e018c14782b504fe206402980c502d61be2066c0c9064e35b200fc4d5067e0054031897f09f213cc23c8d7b1afe35e406680251d960a4c00f40cd80d600f4693833f00c625fc6bd84930ee6032401c8ea5105220ac412894111da1b8473085130a2219bc6b5862f0c6213042308d7d0a9a16ec0b381911ace08245428bfd066a35d46b883c5080610f204bc03d1a4e018c1838d6f04f20cfc6b68097064e35dc4bf81771af5025e01e8d27002a018c049809702d651e40b181870fb635f42b780cd06673c7c14c4327807a349c01590931af213ac118c2311af50c1e1528d83007a349c031833901ba02ec07b86271aee139c16240dd867200f469380630172135406e82c51aee25fc6bd87732a0e2122162c48d1025037601e8d27002a018c04980dd012e23240b58f3120560582152c03d1a4e018c02583431af602ec27b8d7909f635dc7d788cb1056124c06486e684ff00f48328d26829b3bf46b340cf860e0da201ec2a501b6531c0678d6b00c63a6c6b9803d019235ec0a6827f12fd053674d8d7300c6033c6b5814d229209fe1a085aa829b35dc1508e9b1ae635b41658d6f00c60b146c08041007a03246bd804b1b061a2490a887b1196005427584ef1af235fc8b989850aaa359c2448162807b3a6c6b98d6d059635bc12780db05420b146c080cf1ad6010400a8063029a452426a803d013e328419c83371af6360c6ba8af3066613f47ff8d771af235fc24284530c6a11c446388c9122a))) (q (ReplayFast.packedGroup 6 0x235c45b82e70e7e0fb43b78523098212b42df81ad00b5033e0078d7900d6026c6bb84ed003a011c00f804f1ade0cac01e8d27055a156403180cf2492001423e40cf813635dc064c6811d39001600e801f009e35bc195803d1a4e0ab42ac8039002a018c76b8ecf000a0ecc1e08f25060e359a029cd7509da018c103820b03fa359c6bf8d6b0b063ac43238ff4801f026c6bb8ec30d02013c031809b1aee011c7ab801f06a6360c02983511aea13b400e8d6f065600f469382ad0ab200547608ed50aaa003c6b3857f0af2160c8be8d7d1afe201c011820b004a03246c084951f7503260298d75013635dc760801d003e15640278d6f065615540078d670b0635fc10585791afa13b401e8d27055a00e40628f2527a226cc48a8fb2818b00f40c38d2680a7026c6bb84ed008e018c8a080531d85007604d8d77019200746c184e32a950076031809b1aee011c0648d8309c635e426a801f009e35bc1958559007a349c15680c5003a053c6ba91412a7a3b02064c0c91afe007c0278d6f0656156401e8d27055a031400e814f1aea026c6bb80471d79032600f804f1ade0cac2ac803d1a4e0ab4062801d029e35d404d8d77008e018c26d84e909c235ec6c18d79069e3d5a00ec0c51ace135404d8d77008e007c01e8d2700c648746c180c91afe136c2708d7b1af23d5c761801d0e9e3fac6b540c9813638846bb40c5813635dc023803d1a4e007c0278d6f055a005403180c502c2058c1d9857f0af2160c6be8d7f09b613a42708d7b1b0635e40a58f57092a0d246b88fcd1e8a2084582802525824bfc74e40c5813635dc023803d1a4e007c0278d6f055a156400a806302d63e4c0b485790b0635f46bf84db09d213846bd8d831af2052c7ab8495286e3fc41a488211aea41646b8409b802a018c04d80a10192033c2aa81631f2605a204dc04f1ade026c6bd80dd003e0cac01e8d27055a156400a80631026122c6be80f7018a0ecc0768d6702d205842ba8191058235fa076c0c5009e0aca062c0f7013635ec01e8d27003e15640278d6f06560ab406e82c50296360c140887b116e05140628f631af213aca1080ed0dee414a062c16b002a018c2aa8143018905160278d6f007a349c00f832b0ab205069238d6c81f306440b140f7809e35bc04d8d7b01ba007c195803d1a4e0ab42ac801500c60324067855502d2058c1d9816b2909037634980dc819f032402180f709be13946bc80cf1afd03de04d8d7b003e013c6b7832b007a349c156855901d60d6406ec68d0296360a067c09b1af613bc01e8d2700c63d5c0678455099a1482067c09b1af6007c0278d6f065600f469382ad0ab240846c1814b06921a346b8887110f63d14465882108e6001c58240c9803e013c6b7803d02e1026e234801f009e35bc195803d1a4e0ab42ac806329ea0a8c24384d91b06204c340868d1b02026c6b883490176010c6b380c9131600e44938f67150a40544108f71000a01540a2827a8193081c0678d748137013c6b7803d1a4e007c156832b09b2156424388130d1a360434094f51b0611a4151809b1aea0d3c06480cf20b6359a067c2091afe1e1c81740c9809e35bc12a806909b200f46938487003e0cac15685590072005403189271ece40544108f710aaa015413d816b028a031204dc04f1ade095403484d9007a349c243801f06560ab42ac8039002a018c04d89271ece40544108f710aaa015413d816b078203160b18d668137136401e8d27090e007c0278d6f06560ab42ac801500c6081c6b3809b04f621ec7a28821160a0154003816b02c61554834409b809e0edc6b7404f809e0d2c6ba8445003d014e07693892841013e022801f007a349c031804f1af63d5c6bc809b1aee0b0c029409b809e35ec02280631fb5014e0278d7b008a018c0298fd51afd014e0278d7b003e00f4693801500c6014c246848b029635f46c1809b056a07fc1048d6b1ace06440b0409b865e156401e8d270072427c41080631ada50940b58f6b26dd014e26f806b009e35ec022801f0ab200f469380531b02052c6c1832f01364194542409b807a349c00a8063056a082c1048d751ace026c0b0882102d60152029c01f0ab200f46938063017613c46c186870eea53e44a086e4809f011400f8353007a349c031804f1b020b1c24980bb00a60aec6bb94fd1b06093427e84f7053e35fc6bc83b3056a3fdc2b08739136a000c465882b012d014e01e8d271b02124c00f877b058e14042ac8353002a018c0298d770d7a13e427984791b061e646bf8d79157e0a3c1448169018a0aba029c68109aa00f46938493003e1dec2ac806329fa360c27e84f71afe35e47d78f65119623ac41595191cc250dc3178d6b02d60922027c01f007a349c0278d7700a61a043558d8301920b0c01e8d2720ca025a064c77709b200f469384870ab2208441588c111da0c22029c04f1aee007c1a9803d1a4e018c6b6802b0572025c414889724aa014c14c824d23e5014e0278d77003e0d4c6b6803d1a4e0ae401580971052225c92a8d830ab2063c3b7809300a635c2049c329019d014e022801f06a600f4693806313aa53c49218d6a809f007c2ac803d1a4e00e400a80630d6208dc6b68d7f00560ae426d8f911b06239c1978777053e03341d982b51afa3b0c6bc806b1eb60614792401f807a349c6b9801f1b02) (q (ReplayFast.packedGroup 6 0x360c6ba8ee908661f048e7857f1aed002e0098d6f001a3d1400783b300a60a847e68d71000a001c027801d0fb6025c06f8d6b017a00f4693803904f6002c4938d4903f22412029c0131ade00f469382b100a5025e00291ed000d014e007804f003a056c78687f6809f004c6b7800d1e8a003c1d98911000a001c06f8d6b01c635ec00e8555017a00f46938d6d248e4a3c8f6809f067235d46c192ed100a35fc31a86048027003c002800701be130a007c007003a001401e8d27001e35bc00887d70025003e031801502c2001400380df003a00f4007800d1182001400380df1ad6038c6bd801d0aaa02f401e8d27002a121c26c9171136a11d46c18d790d021a346c094471ae20cc446281ff0505004e031801502c200344608005000e038c6bd801d0aaa02ac01e8d2700221a046b6802b002648142bf8d7723da4532009c005007a349c00380110d02038c6bd80df003a1554150908f001f069c2bc8d76801b001400380df1ad6038c6bd801d017a00f4693801500c620840068d6f00221f5c0078d7d0af215bc6bb8f1f090e004c7c28fa705420152009c005000e037c6b5800d07ea35ba007c005007a349c003882101c635ec248821b1ad90036410803d1a4e0ac4002800701be35ac0718d7b003a02f401e8d27001a35f42bc8d77090e060402a400d8922060c02a4007803a001c6bb85791afa00f4693800f092200346bd400f803a001c6bb85831afe15e46be803d1a4e35cc0078d6f036223ac0068d7b09b618c40bc400d9ae6001407094e8800f35cc0078d6f065600f469382ad003a1554003882111823d14027800d01ba09f40098472801b00346be801d0aaa001c41088c1009e26d46bc8d73001e35bc195803d1a4e001405e82ad2042360c41588ed10fa35ec26c89970d0208a2006c04f000e20847a288c11ae6003c6b7832b007a349c156801d0aaa001400a80630aea35fc272800d08de037400980e504f606440cf404f800e20846b9800f1ade0cac00e8555007a349c243848b1af635f406e8575001a35fa003c03d1a4e35cc0078d6f055a001405e801500c6001c0b0816b00aa121c0b94007807a349c6b9800f1ade0ab400e8555000a02f41d980071afe15d46be848b018a0152003c32b007a349c156800509ca013c0ff8d6b22a2545404b83c3000e41a443d404f800a02f401e8d27007203ac06e8d7b090e40540008096801f35cc0078063002a3e540b0400f9ae6007400280bd0156029c01e8d27002a056c0278d770af215fc2c385831afa3c7c9028d7f053e452c15086b11b06008c6c084e9004a1dd4066800e809f05ac6b98005017a00f4693804f1042546a027c8c1003a056c0b58d730aaa00f4693804f1afe1394029832f0652360ca998d7080a700f46938d73058621f400280ab00c6014c6ba800d0d02399c14f823d1ad9003627288c1000a02f401e8d27007211d423b8487001a4544160892680a713944608005017a00f469380390416249c0d7809c809f00742aa8005015600f400a857d0b0a41dc78f91512a2a0a7c26c868108e9007600a806302d2013c6b9801d1f2a35ba00ec04f1ae600746bb801500c605a40b18f9302d60ecc00280bd015a00f4693803904ee0ab419580530d2603746c18d7b01ca121c11f80f9047201540d888211e8a095c13d862b001620143ea8f671aea3524101830e80a7013c6b9832b007a349c156801500c605a40b183b3000a0a047a288212a11013e00e8d77002a018c0b481631f2605ac1d98005017a00f469380e31af6121c00f8d75079235bc158805510423d1412b8999000a02b405586931b0620148b5401f9f1a001200ec005015a11ea007d151034d001601e8d27002a018c00f809b1aee003c6bd8005009e13e427d8d7f1b0607fc1048d6b1ace014c00e80f91afa124431886a6803b001404d8d77009e13e46bf8209003a359a029c005013635dc02784f91afe08246b3803d1a4e0054031816b030e058c2bc8d7c809f013c04d9526809f003c6bd809b1aee011c01e8d27003e013c6b782ad0ab2018c0298d75228235c4064868110e23d1441080cf0af235f40c39016819f013c6b7800f1af6018c04d8d77008e014c6ba91411ae203240028d67041235fc2bd857101762aa44b940c98136189c6bb401d801e35ec00e809b1aee013c6b7801f007a349c2bc85831afa35fc2488631036223ac0bc4053800a026c6bb820704160532002c0531ae2003c6bd809b1aee011c00f8063000a189c8a080bb08f635d41a49228800b003c6bd801d013635dc01e8d27003e013c6b782ad0ab213ec2798d831af21ddc03580c908fe1a040028fc51ae903262aa801f009e35bc1958559007a349c01c801d013635dc2798d7900d620fc45b891b055a003c6bd84fb1b061ddc449830509f235fc05c80531ae2459c3a08d7d0dee15b42bb945e80a7003c6bd801d013635dc00f804f1ade0cac01e8d27055a156401c924922ee1a0448c8ec3200e35e46c186ff2045003e00e809b1aee011c00f804f1ade0cac01e8d27055a156403184ed001e02ec1a48d7100a603249244053801e026c6bb804709da018c05d834f00a5003e04d8d770192003a02dc1fb1ad5003e0078d791b06026c6bb84ed00c6011c0678053228235c437f804f1ade095400e801f065600f469382ad002a21c4439887b1e9e) (ReplayFast.packedGroup 6 0x52e2f68505192216920a4c00f04be008a0a3c66f24962da20a2c66b0039050e885867482830bcc19140f98a121df207bc7211b5d03b60958f0c81d714cc88340e182ae0e5453f40dd8e9a40ea067cb231626142458040cd89ea457a065c2191a9503261ca939a818b1edc3df83d4814711ac34f40a18cce198c378409f8e4e1b3c32b877d238e19ca04ec5e70e46129485a91a68137038c75740999a7a34e204bc3890e421094136840105c2376c0ec83a8812720240da40918b6243a2035c4270e622f5a031c71f1c71016e39a86d50ef9013e1ca804e80ab1ccc4554053822a448a028c52d0be2150a027d0d107764df43fa404d843e18aa01ec2f30e3500ee011866b05f2007200fc1311e19007625a871a802b52842f985ef18a5004e500930d18a500463f087c516dd003e3de87b507a500361a1878f06fd002e60a9147183d002601a8022800f1d8c3b584f70e35001625990888007133c8c44001800e359c00192c3001a35bc00580071ace00f469380091ad605bc0008005017a02ac00a8d6d0056237c0268d711042096c422800f227a4152001c00d1ade001c6b3803d1a4e00246b5816f0002001405e8015002235cc072832f06520cb40018d831ae235d46bb814b04b61234a1b800f10423ec46b44011801a35bc00080071ace00140088d7111be35b2008c0111aea00346b7800b000e359c01e8d27001235ac0b78005017a005412d800f1d2635a2008c00501c635ec00580071ace00f469380091ad605bc00080a3013e02f419d90651b060134410901f22dd003e8b294e1070500360048001002a0cdc1988d751ae200346b481f522c900360038d67077a0014005803d1a4e00246b5816f017a3a4a005c03d24210026002803d1a4e037c6b984570002001406f8d73065a35d41948d71065e360c1958d6f0146027c0038d67007a349c0018d7700122084a9b8555036615846be82531afd00260029151007a349c06f8d73000635dc24380071ace02f41df400380020cb46ba83291ae20cbc6c1832b1ade028c04f80071ace001405e80ad007a349c35e848102ea1554a8d9537104100060038d67000a02f401e8d270002028400e8003001a4542001c001007a004400280e5001235e46b5800b1aee001c6b38d27001e35bc0018821108a3d147608ec30aaa1a04a8f897a8013001c6b3803d09c6138400440039ad6003c6b780071ace00f4693816f002200140728d730002002c6bb80bd009a000c74e8e8f0d021554a198ed112f5003e6b680071ace00f4693816f002235cc0078005017a02ac0319425104221f400f8d710892004c6ba401f9052225c41088d5002235cc0078001001635dc00280bd1cce39dc34086b11b0636043ba8369060a14a437b873c803b00446b9803d08ae349a008c0010142001c6b38005017a00f469380e31af600360068a5e801f00040058d770142001c6b38005017a02b4055803d1a4e0ecc0078d6f002213746c1801d01be35ac0b78f3b0b82024200ec0010766003c6b7801109b635fc280800b1aee02840038d67000a02f4053803d1a4e35cc07282ad2a563cec2b891548023001c6b38005007a349c6bd915101c635ac4bc8d72801f00140068a331af500360058d77007a349c26d84dd1afe360c35e82368017001c6b38005007a136427384e51af64544004cd83007635fa000c03d1a4e0fbc0038d67007a349c0ba80071ace002402d8009001e20a444b882110fa001c6b382091afe08046b4800b002235bc000800d1ae600148a88d6d003a35c412d80ca803b001405e913301261bdc3b78777226a360a009c2511f0d00260058001000a02f401e8d2700720aa2000c0071ace001405e80ab007a349c031806900ce026400080091ae235a402684071042211480781468023001c6b394ed1ada093c00888211e8a0ef413d40119ada00f4693802b29da001c6b38005017a05d4026400f800a001c6b381fb1ad645441048d7f017a00f469380552a2a1244a978d76801b001c6b3800501be35ac0fd80e31af602f4056803d1a4e00e44938f251042000c02a8f51090e40a2005c0071ace001405e803d1a4e35d40068d7301be35ac0b7800b1ade0f040a0400b800e359c01e8d27000a00346b980df1ad605bc0058d75017a35b4015800f1cea01340049142801f00f46938d6d005600140038d6701be35ac0b780e31af6081c05e803905423e14a09825d1ae2510c4128e94801b00f46938457007a349c83280071ace35d4103803d1a4e00e400280bd1eba35b46ba803d1a4e001c6b38175007a349c00480071ace081c00280bd0772004a005c0071ace35d41038005017a00f469383b3001635bc00780091ada00346bd915101c635ac6b9816f002500360358d79000a35b40338d69001200041d980071ace081c05e80ad007a349c28080111ae603940099155001a208442283650aaa11ec6bb890d1afe1914120400d807a349c15c8005017a02b402890670019004e0a38f39284900460038d67000a00f469380df002235ac147816f033a0af44c7400f800e359c103803d1a4e0ecc00f8f5b1ae500366bb849307e1002e003827707a1001e002803d1a4e001c06f8d6b0302025c0068f45000a001c0718d7b003a02f405680ab007a349c00783b30fb6004c6b7805305420dc47e6804f1ae20e540058339066e)))) (q (q (ReplayFast.packedGroup 6 0x1e12268c3c701211336250827482bf189c0af44c98cc61f02261c50b2569129e2538a78897f421418e44af8e3e2e4a256c15d020112ae8c1923889531d648444493a582124a253c10f17911256771813a89271f6c79794d4891f02fc8ce44898db22a8a084c48928f604240838b5e891328fc509810f1449121659983e7145911f689b8b7c88ef2f542f78a7888eb10aca0e44739b3e247c3e285050b46063c31f81db23b511c611593fa88df2f1c5cb446d94de0f9c5094457959e0f945c344558a72185c6e887d320fe1632229c2cd25c60c72224ccb504562a8a116ca09045a29ea20dc7b90b1d0a9e15391e687bf18fc15fcf0905050a9e2ba907f2229093e0d490de8397292c1f38b8682971ee43df829c819316c4760847b09f2431c3de93270192098438e839b17a21ee423f825d26520e5c1c8801b016e02b405c8e8f0b2a0e1423480470296072c4f482a7049e306c60082bf1741093e2d88ec11d1e4c9c23f847b015a13e4064839104c20e5c1cd87bd0f72097499490c700361c745e8814b0b2a072c1278464857f1f3c15f424f808e16c47608e8f264e11fc23d80b9015a02dc27c80c9072209841cb839b0f7a1ee412e9329218e006c38e8bd1029611a42ca81cb054e27a436684c1049e2c5c993847b09f20e1423483df057e1f3c20d841390122eda1efcc8b1012323a127c5e30a16125c46788d31256248c31c85f9049e321a153c9e90d9a1ef438e90c70b6a2f4c6518c9b16e6105c20992e51c51072e863845919ee1bac02f81cb17560f7c5b941cb8396306c6008c1f24a62fca0e5d3c517a2072c6138c45169a2f0428587c7082e06ca0e5c505054e17e457d81cb158d0a9e2828b751c06357470f82a715a5052e36685b10b6a324c6588c7b181e2df45d685310f8e1f3c0a58cab08b233dc3758c33196a2b3402f84a51cba072e70d8dfd054e35620a5c3850e42196479a40c98b623b0499387bd0e2a03242da85b1029611ec27c80b9264e0e1423480470396116422d935525824b5418189e9162e323c2ca841b057e32da20dc7cf17710afe29887e10bf2158c47e890912d2399437e87011c59072e2ca8cb7191e334c6238c210a0a05a62528afe8297032402385b108f60f1c76084f9218e11fc99385b50f7211a440488070836116c844845f006a052c6078c39196230cc6558cb525ca129432c8e5d0db205a20a5c595089230e43f081cb18fa2bec61387c30296141495a822103ea2a320e5c5e30bf20afc0e5850508a624846678cbd11a21b6424b42bf988a30ec28586d90c720afc24b44538bf2141404e44499836300460f8bf3088717e4284809c819316c423d8ec109f2431c99387b90192201c65440c9808e16c4760932708f602e405b84f9082616c4760847b09f2431c05b80ad0172011c20d845f0191106e05b80b926aa4b0421e43c7822e049c01140c98b6a15442328031006a106c06483c716d6091c0ce441b887a0e3c8d24413a18e1ee422d9355258232a421e8806880b054ca2944018e56256a0eec42503b907862f581e086271c94189435980420d621fcc7bb15c905b6337816c84fb038c13e43f581b64afa006c0e300190fce0c58d5487e3199ca2a43ef8b62513a10ac2151e4d035e06b84d087b31cbc5ed43cf8f8a2c421e6c7c523750f263e38a76878b1f8450543c387324c121e0c7211ea90efe2f7931a876f1cac5b843798842217a1b4c41f13e50d962f98a8a86b3006496d41e781e2079a1a8c7c722f10c5e3978316868b17ac5a943378e422842199c5e516710cae1cb92ba805336b46e280291c250ca67608e8f09a50c9e38a871b09f63892069c0d3212d0ac62998f031b1505d6069926c81971754065409582ea0ef41588f9b012a409a187c035099e1192184c5d51d7d0c1e3db92ac85cf1f8c52042e582520242171c617223e304c86342c78bda52ca162c65700a21b3c515926e858725c4452941c858310244e59354857f234c49140f98e5203e215dc29304c90ae63e290ce856f048c0d342b58b6a3c02159cdbb08190abe3ea9323072a10cc86e42ad842e0732154c42112d90a963e186d10cae1cb4762926e85471f6436342998452399c2054283821e152a0eec10f0be60772140c46108ce00d4269427f999a335439a8cd284fb13c455c427b896a1c6c38c87bb0ff2176213ccbef096e4cd213ac755211109ce3e187c517ed095e67b90bb0b8e406212ac71b0e2a0d243b5406980d23dda129c0372955093e6008c2708b24b3c63e424d8cc2279a120c0df049108f617c8264846f0e2420b83a884630f541eb834b066508a61a5829e844b195c937421b8c2e43b2109c61723d1081e3998777238a201a100c6170a7243620fec5eb0b46325a0fdc01d0f7643920fcc2e116f501462cb805083ef41b438d41cb8bda30420d9c5e30b3a17e47cb41b18fbe312a0d7c45d26f506b63559400833f1f2c47d89350f45063e3e28c64830f008451b8ddf08cd0616069808c83071f8c9ef4181866e0a9c83a417985c2018a0bbc0f5004505ce307865309da16420b8c41b21ae3c6a0b7c0f103950226019808882d3478493741638fae0a3c78e904502b64e543df87bd0b1a163c97684f9043e02ec998834102c3015c169414f8c762e642e441478e360c8c27b92068017002c9258147198105365d083dd1681) (q (ReplayFast.packedGroup 6 0x52425c8535044e43fc1f1822d0cc64d544c6880b0b7508b61f184b90a6a00ee00b846521ca071c01d414987c6052477f8b408293005c25c822d0a6a0f8c1ee8ba10aae1f541ca8a0f02921f02116c22d0d0a12e41f1801f08b600d40a08bf31682305457b826d19be01bc53e81bf1e09193634687c0845b005c1f184b90d0a14d422f866326aa1f043ea8eff0299089e40580170d161a1c25c853507c616ec01b9355044e06fc6e0864d10b9089e343868b0b76106c1228cf9044e08b2346c01720d91a2e34384b90a6a0f8c3e986171ba2431c0e2868b00661a34342814128de199c302c2f70c091a3630b87d323ce400c54b8809254e4c7a345c0171ba2071430b8cd10fa605ec29a8133071e3c2c8f38023200645f498f468985f24fd2343c685002e049c1f183c726aa0be42ab840a8d0b1f7c60d464d802e3a2c208880322f9191ea3f8bfa8b4b16c487f42278456089c518438d8eaa4fb2076c0ed071915c69e38f092235155e1f1843315c2148e7668b4089731f84603448d80f215ea20dc5570a450f8e3f18bbe877b0bbc0428017272e008c203939e871b005c73e90d105de17021bad2b303e9094e3f08e888493005c0428323221a0db41ba912303e62ddc28b90c3096613d425880e91b323c3403a40e980420bbc95940b381be0cf41c040b185262882057ca3507c62e82053c65b136d026629682b8812b1efc20d40478e4646a2022ca2b1335010e39a8400808316fc25c402991ea1c9c36780288057105423a40298cae465a00bc095008e00ac07480b3016202bc0538017138a27441f089af1d9a10f44e3842b0c9a0ef424684870ae200a423589df0b6216cc23389e50dde3a8491b8527048e3782014c045008601044f786ed0dd6094c0ce86470051025604a80e8805703a40158095871a1f547668a4e8057010c020804700560692023c9c507c62682015c09901d2010c02081a3047604a401591530c22280a015c02b075603a2015c0e9016202bc0238045008601041c79079087a27144e889df13ae271c2cc842b1baa37d42d28d511c2a371c0158094813303a4021804113b602bc05380430082092404c89a081d32d4450189bd10160f9c4d0804500860f44183804701d20fbc3fe8ef88c9b011c02280431c22370a1dec045008601046a383bd1a75191e05980a71fd515c602280430ae2385a322c71f0e6a1df2321c6670eaa2b52320c6570d9e19ca31bc2f9082118c601b8b208c5b0bcc870840f0f7a0e5410f8f99217918563e18da68c1f24a449988a51122227c04b46058f821024a1746038c364a2a24cc4990c0632e436e8c168c071b5c3698c1489332b0456786d115a10fd617d871684bf1c5438d8349285d083e1a3814a83db46346a441d98e5247020ebcc4310c1061e93e910f189d000600081d903ae3682000c00103aa36320b3c809170505965f386d9177d032665e870b199d0186448831280bf017c60f943915ad017e94c929b0db62b02024c1ed01860742017c031008200bc024805f051e0a4c03081530045017e6068031005e0124301805f02ca11ec0c58193016e508c2a9405f805e01240188c0d008211e42bc820f09323d1c0549002809300c423f86270b0e15fc05c80ad1e8e056c78f829e805f00c4606804100920fd4017805f08fe189c99d80b9053e097412f81870a6616c44c68091032a05cc407405f805e00c460680410c06083c056805f051239bc0b38e6f078e03242a9420f8c061afc23d85330b62126408b9274805f01241fa8031181a01040308fdf1e8e3fcc0568ed50c4e11ec35b8289005e1264710820e893343a4301420f8c4e11ec011853b0d6e1af476a820f09321c5c43083251d01083e10785da8c0748ec23344998c4e2d9c6df40498062180c7a380410062180c02f8287051e483c1cc847f29aa0b2c8038f730caa10a429d8c0d2676189c8c1846904ee012480090d30b2a06642d9846708c63c5408090bb06c206a4302860f0c2a126446788f118c649ac64f44998932142c657461598c232745c5926b199623bc54b88a527c62f82307c60f172e31b4653926b11de33544528a9727c62f9a307c6d50026126c46788cd11e224d434d869d0e6a1e942a18c688c0b2d0460f8c1b17f6301c38f841d1e21180e0188041015a189c23d82930d6e3dca300d315168117fe71b844f1bd10d8e2e893f086af48e47b9434d86ae0d8c5914297869a0a5a2e4c1cd020116b62d686248b8f1f042e0c53d004516b6405862c8b572b5c1af8aae8b4b11ac2cc8e3e8b3f198c254c4a904a9166e01e84f72179163e02c823f01c9160e52983e7172d16063f18bea8afb19ac17887168af70bcc19040c78a7a040201cc0c700720cbc2738f248aef19ac1e3457580ea431a255c4ab1d7115c61de8dc8805f010401794648adf14e42c6456d98421664647455f896e157630585dc8ab3038c2934557981e167c51a455585e622aa2a5d0b90bde435a291ca43180216a463d45218f721ef4361451da4e6134a289c51318761cc458c45138e5e1cb45804511944e2c643928cbc8a1f166477293f3092d067e0cf891d0c710896368822489f70bc433593b289db167429885f91f6913ae14382d889c70e647f044e185e2137e335826489bb1bcc85d42518cae0f32034c25100d113663e18e2889af142c5a044d58a12) (ReplayFast.packedGroup 6 0x75a268c01709a10f1e00b83c68927005c2494405802e1012193c017064d09e600b82788583005c16046e3802e31521d6c0170759033600b80cc82ef005c0bb46e1802e4a1236bc0171e15058e00b81628da7005c9fe46c7802e4caa0d7c017035d037600b80dc8d7f005c7ab4009802e0022025c01700951af600b94d48d77005ca4f46b9802e4cc235bc01729391ad600b90ca8d5f005c4dc46ad802e2182355c01726c11aa600b93968d4f005c5ff4119802e0462352c01723e11a8e00b885c8d43005c96a43b5802e0ed234fc01725811a6e00b93548d2b005c7454691802e30fa345c0171bbd1a2600b92868d0b005c8f24647802e3f1a302c01722c1159600b91408aaf005c8b14523802e3f0a290c017213913a600b90c488d3005c846432d802e3fa2139c0171fb102ee00b80ba83ef005c7374051901201445fd41dda6da0f52028cc1508d2202c19681f700a209cc60f8c0f03ba05fc76684e883bb007c53e84210e4e25f443282a911e608ac7668b410c8e07748d181a91ba2301a228c7330eee201c214845088d307dc028817b101611a42f285eb180511a660a880b00a207dc60f846902fe3c3c274c56b07ba2e84273c3950866438a216c26d07ba10b44aa446980a205ec603852f0e4e11a2272c68d217912e67868b4083ef30044058c1509ca07dc25c44e58bd6303a25cc52d1016014496984698a46007c20e918e885b4c845d043e38e5a1c9c5f8438b8e5e1c9c57a433b883a2d02028c80900a10a9e3e982a708a90cb62f985eb14f5082e32b87cb1709042e83985dc80a32efc0858273182a014460f872717f6007c20a880b181e17ac4b688f30416185c969833a84171c9c5fd8c0f0bd608b4105832c867748ac600432d97f617ac1168ba10faa105400f8971128a22944b688f3065a300429c82011ba2176460d81a9094219643818733100e10a41fe87b10a850cb600f8bfb0bd625b4479922a845b105400f8971114a0e2c23a8e6903520b7c6e885db03f6300429589c3183501460288bfa844f451410dc44f2211014660a880b183e2efc20a8991021609cc00f872712da23cc5f98c0f23aa014425092b91801082e2ca92d302fe086c2b9410b9012042a0c0c66714a904fe030923c82172fec6038bbf03021184139801f0a5e179460a82270d9a032402f800b0cb21c8420a896f12fa1fc4446894b11ee22bc60f820b17420a3c0858af706be0b84189870504da1ccc2a48b410a422d82085c28f0bca105400f897d120223dc3e886cd0a5e417459d810b0a421b144058469181e0f9c51a8a6907ae3004969813f0bf21592085c0170ebe1d842a481030216191c8918bff1469082e20a820a844f09cc0c08bbf182a179420a8e291835082e1c5842b1cd211d48c082df03562bdc9758a7c8407207c39393d90efd06066038c15030207de3938c1e830317941398bbf003e0604366805f0016516c1f8866704ea1d5489f828f05be10543f888af1cd22e820c0c5e50a5e09cc60a8bbf003e06043ea84150fe222bc1018c170cce09d43aa871709420b7c12985f7100e10a40fb83fa8407007c2f28bbf082a46620fbc38920ba2d020c0c5e5003e060420a87f1115e2e8473482df28de305a0c0c5e50a5e007c32b8ba107161f3420a8e8482930a3c1f8406180c224ca086c4150c2900ee22d803a817f005c87281c721b212d420381f70e323af428d807780ee134a05ec2f3021a00f2006c017279e003467a40a58f7e0eea033d37101aa0dfa01fc03f080e4392032c4fd1f1d00fe25a801d0e32199c8174025a1b2515c3dd8024803f007c6104025896a0074a1685dc803f1f7c60d80250b2a0524331801f09720f8c40592d30a721f4c30b911f0d163b0c7f694a9007a1812012c8090292198c25c83e3004a1f443aa90db11561a2c30b85d11d821f041ca94a6804b00943fc8017044e0f8c25c8149004a1ff46878617224e344c01f861d0c36202c33187e321b622ac6908d3f0baa19fc17c82f70676139c28f8cf10de602ec68c806704060a8405e8bfd014a53fc4598d03085a0ecc14f4025844e052433184b907c6009429c911f131a3b0c2f084091fd9009611385571a1e34740a48663097201946908d3f09d20092032c017097205241f182270aae343c68e866322ba344c27287f3004a436400e845d0f7e0be42e34025897205241f18cd1044e3474105880b0cc6007c28f8a371a32008c0128035006219fc67e8ceb19ae1bcc03280bf05422a140c0832d1a060b34685422790160524331801f09720f8c2db8539131a0e541c7814c8293007c40584b90292185c96986908293202c00f84b90292165496985390fa6447c3448ec30bb105263458809029208b4405801f044e1a1409285bc845b202c00f84b9045a16540bf92d30a721f4c30b8dd10436447c2ec84f30c4e1d54a379125100d08b625c822d0c2e1a46404801f101616dc25c86850cce1d5469f8460845b08b440482279016007c25c82270d171f44344c7550aae201a113c00b0de21a1469185b70b7a1f4c10091e723d2147c0c88d1b19f618d44ab414987c612e4668880b003e052411385b70d0a51bc343c2f900451a1600586f11a3d089e66885390d1a008c1cd898c8293334434686890047005c011401f844e0f8c00f81490521089e1138684845b3c341f14227802e))) (q (q (ReplayFast.packedGroup 6 0x30d2426c1c721ed212e8c4837490930a2490d412b87560ec409586a0908f107420f8ada8233046433f87bd16d9193e0dd86a903e610440f7810100f2193c9068684902b0dcc1928809102921160aa84aa90830dcc9f090188e8717dc3a1483f87620eac08ec391023905460e081508f4b17cc3d246258dc21b0a10ec21d0c4920f601681f4897f12fc16e483986e2016416e48378876542a09ac0f3026920ae35381f4904b14cc41248298c2e479a413c53b10092096195877a90471b3485d482183ee206240dc0f502711dee330845f0ef520661e393cc902f198c8ac481581ae205217ec2fd067a265240ad09701aa4dfa409c15708620f42408c115259520163ed9184900708ac5da48018342068c02c92ae8feb2d0c03a47cd8f7a1f323e7c45f0d691f363da83d707aa20cc9a747b38cca0f1a28bc51b0a2e02ea3d8c7e3231d1e96212810f05711e562fc87948d071a0c40b47a38f1614723cac42127f51b5e3f186d684c7098c38c478f83ee1f023c5c0a917d91e2601a81f48f0714d43e0477b83ee1ae23bcc19107ad1dde0ab83d08eeb0bbc18f4131885e10c405d411d826204723b4c7690ee7116c0fb476d8cd21db2315c62b0432177a3b6c7bb0ed30f1c2a947678e9e11920eec39503ba10323b0c6a7023e06723a8d44d08c91d3e01b85528da71b4c02b82d888e3108423847438942431a3a0cf8905a90ade11d82b6839f03c40e7411d823a008a39fc6e127451cee1cc93c08e7310cc90b40c7837a031a386c7610ebe02ea381c72921491bfe37085c68df30f8c75446d78fbe2f62304c15300450f0e1e193568ba71a7c3e0456f8842367a23ac6090add114604281f087df504c9ba40cb819602141ba438b847607bc10a81a0845b1d5c3ac80ba82e30144610414d8eae482c279908880c345f418040519012307c11680510bde202c6074051982a01840b88051029a269c00f8b4107ca2b04a318615182d08b60308a7c82e305c41c5805082e3114402840af8a661b5a028c06114ea08b4028801f182a1f0c0578bbf183e29f4393880b181e08ac2f7897d12e2243c4528475029a2d042e98c07035605c49f293e30206300421483ef289600bc82245d3977e007c29a90ff022e049c08680230656305a23ac12921fe301c0d584751e2a2e82116cc150f8608b42ca806100a2007c53e842108a216c42da8eff029a307c3ea84330e4e35246078c01168208ac85283e517e62b04858828b0bde007c4be8925237a44042fb8c07152e42fc86344519d9a0a42116c051015e16c4405806114ea165400f8c150f8629f45df8c1f181e3004393822b0bde42949fd92b5129e2fcc2fb85f91172301c29a822d21b2431c5d08c1b09421f5422889be815f0a4482e80ae854f185c15344b986d60dc405d442d88f6516a1f1c0ab1d550ef63e88755100d0ebe30f80ba86eb43fc2a98537030f0dd40f940cba1fe154c29b846507c600d41ba4061983e061c578806100a2032c40583af018603ac091801f182a1f0c6078af7180e107c2f187f1112210b425c43af983e061c57880510196202c0918f03003e0ef42ca8f0121fe1efc23283af006a27a456e81f504422fcc6078c01180e4b943c144438bf23c1a1dec18715e2014403080cb10163c0c091801f182a1f0c1de8add17e6303c60090a5237e08842fc89a9180d0ef603080cb07173bfc0284187983e014403080cb1016048c781818721f63054786838b0b2a3c0422d83bd25d50e2e8918221003e303c6038c011682178c2fc841d2459061e02880610196202c781813f08ca00d40a08bf3181e301c6008443183504fe0df8dc1194a180c31684ba81d712d465240cb80c20144727829080c3202c028801f030e17dc3818a5113d204fc60a8291183e46d4393806117e617b428491bf1e0e16541108f010ba646dc23240619016061c381813f177e3054028805f00160a4436680610f7603ac0a64061983e0144781812300161b347808e210196516c37c8af701920d7c0309156827f1c0c4f48a51030e17dc4058051003e30543868123027e14ac29a85370716303c60385e304a625b4250892d246638a460b827518350f8e318846487170e2c39d83e2827f3c0c0918a510bee007c7808595177e307c6078727237e2fcc06586f915ee3b1c33d835f0bc624cc495813f180e22444ae8c1b063239b425a806d2385032e89180851d622dac06590c28437116c0114187901601443818a5113d21ce43ea8291182a307c0c386cd00be002c8da86ff051e0fc4064821b17e6116c202869f07ad086e00f91d5094212948638c06830f1c0c60a8c1f0e4e014414881230e721f544f48a511016007c0c385350a6e1cfc6078c070e76178c37c8ec8830f0a447808595003e086c22d869f0f821954339892f12de307c60785e3180e431c45d90d909421b8460d81870e6a305a10dc01f183e2fcc60785ed0a12086c852473f80a214dc0918465006a444239ece831e56201a39dc08522211ce6381814c8df31be45a0471d86fe0d041a188068e1b1c0c148470b85b240f416a4709863e0c8c06a83808e0742bc0284701a6d2503237fc7bb01d51bf616a914905b11bee3dd8aa08df309b457b46e7842e34aa046c0d50119005e00b8e2686af005c1ab45c7802e171a2e0c0170b811b9600b8f728aef005c2bb41d7802e) (ReplayFast.packedGroup 6 0x98405c89f507b615fc37d4a8ba5c619fc4199363001d258e0cc896295130b740188462950b056c0d180d10062483a53fc7cd0cfd29ee16781a290ef21dc49f4a1f8fb6287c8784a778bda4422327c69b0d4607dc01185510c9d29d617c86a494db117c3514a65a66e008a531c4292039042e25a8d3f007a095427e80b70215220e1798146906312d469f801d05e2008c2e085df21b203f4441448f9062123a52bc53b14ad297ea4b80350281295e3e98b4f1319295610c80ba94a7531c06c81a094a312d469f82550ed613c428e4a3d894228f2527d0db220a0c9251ec73321b504f683f8a3d027929167f781f49477055c86645ab85e2051a1a6c34d0b55171e35a85c68e7b28ec3e045ad85fe1cf405a85ac948317cc2a14a3b84ca07da51ac0a9268528ce76190070e3128c63339490945f12d44df4a2b8bf20042513c0b322452886a37942907791d763ae875b01751b6e56186db1889009e6b280271b2d285676c925a9427504ca384a1189423fb2506ca0d1522179c5404a0d8bea17a461545a1896a43942ee87bb0ff234fa14dc29b0b4220ca3cac22b0f29282e3988b010e522c8a504c6d911cd281e54f85ef196126b64d683f092c31cac4b048d98a162362501c3b509a5280629c898c93d727ac3908c4893fb31a42f98a9e93e729742f78b1293e34e3461048378faa20da4f7d2cd1612239c58c49e7953217bc65549e5a5e215224f1d19512d9278662d8c9503e12256283889493bf0d7c73f49dba51212ec5a180b7027a176a4ebcc4d18c611ac5fd49d5988e30841528ccc93a71f0c7dc43c5894a0f124bcc979197927466418c630b2e32ba4e7c6d1195d272e33c91570cae331a4e3c2f112a527162158aee93871f8c3ef8be493832c7c26c8b18937f1ed43f98714937b2bbc52e81ab161d1cc6398872b188926e61eb818b05b10ab615683d0936f316c9d285da936b4e9487848058faa10e47c040f581ea20124d9cea905a526be27e8254935b3a04a3749ab85be07ea4d3c509256920a63e9882883031f443aa90891d8206024d1c7e1195126863e19198933b3b0c8c190c69333284c2f78a48932f1b8c3cc4995837a1a324c9ca6324dd258620f8960932317c4821498f8cd221624c5c5f500de36a24c4c40b297e11024c3cc270be231324c2cec3200e1c5249dc93b16461c9c58c497f8aa643a43db919292f7145c28e4911922219ea4bccbdd05c22c623d1d3790f4504ae65485e518e10496095812492ef17ac65b46758cae1a5c88c867484071b3c1014973882a2f9a437c86f0e5a33024b4c96f231e24bc8f1476b815602b43b54963805a066c0fa434386860dfa11fc059047e06924adc72719a91cb6393872d1889254ea4a831e9203240462885e9150d24468ab80c8907f1c6c4888714824b20fc09283b0922f397448b486f8e521c9c61d483f907e21ba385c6f10e1525463e18a0c8e8f1bb49c48667288a1d1c9c24943816a02a41bf49418fc21f8c5e9414f8a62053a49fd34d0bb524ee395872f198124d665b8ca90bf2323a2accb190db22c8a1bec37d0ab1248e4918592924f397462285051969248e0c6858886fb02e4056837c884f109c03793248ce319c4011491d9d86401c86d491b8cce52da48cc2ff04c9245e60f8bf30a12303a1f7c747288a0fbc9c449159d82457486d45a1a82606b4455441b8b42106a003c0070e2d24461a482fa826b00dc09a490d806e119a475c65b0e6a42622d6c0b90b5916a628588ea89f313e423d45a18b4216a42ce8a428b4329242d08c7a920b116428f49039586129456549018be6179454848ed8a0a3112475cb7f0f0923a66148ee490df21bc1d848e78f8a25bc49786730f5a463a46fc50711b1236e283850e91b311ac28744758fb616cc0ad84748abb1ad434f91ee877706fc1dd855d0b8213a48db48c18246230246bc6e10d71233688692eb067a0a72465cdd1037a008a464c7e322111a869108672824b049435043ad88ba0eb2420c23929c10e4e4458b0710810e461d583930722231e22e8022902b2c1c3778814918b3ea48318324849f4f1c12790b8918714c4439416f82460f1c1cd82ef082252fc0b7477586e61dd2460c23b03ea01fc8918464917f14d45a2928a917b1984a5b40b3a21a02cc97548b78a0a2d2a45ac9ad064522ce75f80749163472418f48a18a16191244cd11f1d864ae244bc4a1257122562858c2e875f18841d748418dde2102438cb0b10e1224e0fb82ef2435211e4238a5a82a30e740a848878cc212aa442c7c720dd0ade2da82b69037153c40d40b18cd202c2320c7270c8122061a08ea890ff1f7c5c9420f8806083a43ec7df2191051e0a3871683671f840d9487b8bde3bea0a1c72f0285053e2f1814e80d717d403542c9859236da43cc71f18f109e629c827881ef1f7c07b405b8e3e016a43bd3a129bd21d62fa94b090e71f1c88143bf8e620efa1b4c5ef06d1029e3e580a690e3281c532486f806e40fa436c07d28d921ae192832306d60c0a365cbcb0d9521a61b582d490c31f042a78a8290bf10dc21a80ba90bb107455348478186211a42cc28910b1216e28090c28d431a841d5485985de0992424c1f705de212242bc2171f31215603f92f890a7071442985dd0f7e4df2429c1c50bbd070600c86ab0d2a0bac0e080ba90a30494786484f838e)) (q (ReplayFast.packedGroup 6 0x19ac5f646138c2620243378c290de22ffa614c66f00592aae3e181e523322e323d7c9c30f5d184e5928123024a1f0c309859521fe2aac55a92e5134630a2555c12321fe049455a92e513464bdc0f2895d172e2df45558b4c8c2704943098c2f25ca268c0f28b9a985f049455a8f030f8614d40278581183230a68cc81e511022e32309cf03024a184c55a893525ca268c97b891f03ca2e5c5be8e0f1699184e78187c30a6a013c55a85810c2607945cb835f122e4422309cc1d12ba184c5be85ed1699307660e8cb5122e39aa60ec5ed17e64d2c6224c19996e17b46234c118f863da2606c28f249d1ebe0f28b928e831f0c3d741e58e5e0792309c92b246108fe3ed82131ba20a3ca31873b087607220b9c15b0b662f7c11f823b101a202c0b986f121e6184c05d828b208a4e543a04c0b872e2c2a334c29314d1019e06a806720d6003a032c06502d90f6e3b4828700ba0e2e37882d505b2021c02c855320d638c2043c2d505b20fcc02c906b07a101762da8769050e0e5c01087d917a21db45e5924f1542055c1da832b050e0e5c92787d90036099421f82ff28c60f6c835808705a6017460c42b78fb20a3c37691070e7619a410d4003824616d411d82b5056e4e3c3b487bb00b20e2c0fa800302da0be438d4c0995f6203a602c7d9051e116c39d80230dc21a7c15d8f7f07ae055c21f816d05fd10fe15d834715722bec21f4c038dda4f9a41ec23b024620f415b488182461bb414782d912c625fa016c28f005a0b4c60184650f12064444083d09807048c78081a7110238c2016c123005a015c4b181f51e02017473d4bff82462fdc5fec05708c92fde16c82dd05160dfc7549476895b14ec25646098fb21a7c1e983d5052618222c7c7d90b1d2fd6249815e94a723dc0f041a394a6068a2c7c76d26520a4c3b442db85160dac16d45198a3201f41b8858e97e32fc400c8b61256637c25f8cf0308cd21a6145886882bf10fc9d280b702bd172601181f70b912fbe1cb84fa97db1ddc011828b0e752f865b8869f100a20dc05d45c98732054c08b88370b912f7e3ed85b302b639ec2c6861102c52f6e4078ad3851e056c8228e7b087610e44368ad308f202ea4dac15d136a330a5ecca4517b24eec40749e1816a204c0ab89e107a12f6640480850de2518c57d886b0036119a522c08502462f641248a4497b3048c8918233010a07cc42087d510121bc41478bd928c64e8446648b5851e2f6c42087d917b2518c232801b00fe22d25edc12302ae1b9c1e84841824621025ecc22d14611d6651887590eae0ed405d84b900fa163a290c52106491dce2da828f0fb21db45e88aa117b20e5408687730f812f6621f8c9502ae2f5a550c0b9069e2a825ebc28f249e069402b869e97a30a3c7bf8e31072e20625e5c5350656086a229c287059e14d42298023078e01f40a984e3255e06723bbc1f700460e640a981172762138a21dc43b0eed2e66a4d80ba932b10cc6a4490d8f6a099419bc2df066d12660108397050e4d5a1f7c3ef0931097e03284b50a6a34bc12f8995127d0206233890d01012da6042912316d207c25c5c2f125d52e160dd8410895312d414041bd896a182c30684d300f602ec25487bb0d1a06f48724b7f8d1a2d9c8088b20935f26bc38a45a1810a02cc975910d224607c417682f101e247ec1c0427b88b6203c2d0827b037a0bc40114b7796ea01920ccc1990336448a032d0e70f760192075c53501d612d422d90e521b206f43468d3f0ffe097a5bac1bf0b411ebe4b687af12a12dc629a8b6f8c364f2a5b6c11526cd2da6078813896cf1a1c38b4b61823e0202032c4b51a7e515c0df885300c92d4e3f18417129d2d46a2c941f00112c8659086a8969f1d74a464b4b8f861cbc1368e7e968b14d401d4b3b85e60504041807d0d361aaca5f885f0eba12cc38c48858cae2212160c2f327ae42dc207878d05812ce632b8872966b0bcc4c44b2185f21aaa58fc0dd0e312c5e0418324817b12d401e80bd0f760092588c2f327da1d644c4423d873608f2585c28714d12c16226863e81eb056c53490e3160a0d2c14380f5274a32542c881a500ae483a582c15b14d2438c0d0834b19292bee3ea8755051e28c257ac6670d712bce1ca878287df199c1f74af184da4c4a572c733146108f6335823c821b19a408642bb8cd20aea42cc729237d21163e18f3488e717c4239454b8842152a3e6c6610f9904fe87d813e84171f0c10544ed8fc213b2086c39b10b102fe3308844807f1f8c0864025817e00fc012459f8172167a12bc6ef04ad013e39c804e95bb08349454adb85e642f4a5f822d000d29ae6f5929c8df714d435c43db815a29ac37d40db99ee1bac1ed828f265a0b6406d834295a72b4c87a4ad5a63e0bbc3274ad3875e2b2621c828b20890d6622f869f06b21ad43c14101872a06ec08a81531ce604023c4c11f0f1107660ec8bf50e664faa159c7d5072a10cc1ea82b3072a283c3e78782957f10cc35d82ae8f671f043d9855283bb1f5421981dc957b205c2ae4ab9850e08f20f6c7d5086607b498f4aad8a5a2212555c35f09a92aa60ad85b303452a9e1f189b295232034379455d88be157243bc53510ed29fe3798a7e951f0064096818693eb03cc09d457f834e532c0ce43db8dd650ea15dc39705750bfe3ec8f2b0a520c0417f8e8300c2) (ReplayFast.packedGroup 6 0x2a92065c9352272188c0928a5b1ba6099416f80cb0e5e26f2065c9a3024a1f0c59281991cfe1b344fb40b582a60ab42714061810e203c0168097230e032c093869f0432018408b8127230e008c143813d0f6a154443b80b5123104f61e9813d1e264a2a10cc5350aee0592065c535101e021c0168097230e049452d87c30cde43fc22d859501961ed40b280610a222cfc10c819912de25f415b892f10ca24944e58b9b04da0e9c1278a5c843327cc4ee8a0708ee09b410c915680c30494507857500461e2c143881300c24de4184851c8433183c5524165a1b234fc00e90e50f16086400b40cb88b61a7c87f80cb050e0a2c0118a0f0eed032e1eb819305b21e4c16940c993e2333204bc0cb101e1bb41374087805a086c0928a5b0cde144c98180510192025c0e48809051e518c981812514b6059436680868393302c1e34165824a2bec26c866f0f5e270204bc66f0a26049404b8a5b260619bc02880c9901203220a4cc2708d630f2064c66f0a3e002c3788199124e346a04bc80928c60a3c3ea873b0876072416d89410cde01449818513024a296c3e1896f12da25c4446889b114a0c5436685590db205940a48aa3172e025c0644315824a296ca31828f0faa1cec21d81c905b625043e193030cde144c4be8925062a2ff455381a6862b4c0c52d84d90b2a153418a87af0c86388451042db8b4a22fc301847b0c85086e407866f0a2600b40928a5b04360b6a1eccc0b0a6616c44138a84862b29745898b0110062bda16dd3030f86472c16d896f033224bc66686d10cae2d0465d8af685b72a945cd8b2515e2311a137c7d9051e1cec16c80570dc2441a10dc7d9051e1cec37682d905aa015c3c6862483331f0c55591991635032e2d8816280c314d449f402d805a0184337813f10121f547818123010a07cc0d4912304662104092910d25d6116c1a986470d3e2dc456a80e927260854065886b274230342ca8b4f23ae002c32a850103321c9c65a8c8b26b6329a0ccc673125224ac77b88a512ba1a243c28972827f048c8918233010a3c0c522880f06e621548e892d10d4a1a8c0cc82db10560c0c28b91d6822710e4145826f05b501860168f030cde01843ea880900a2147c03286f102260e54219847f07aa119402b878903220962089c66f005a018440480650de221a40898123283e061c03f846482272104091813f235a516405d861b218e12dc5a8886a80cb3c0c45a4061805a19bc407885508c900b6337802d00c2202449d4061805a01263978b24805b012401680610cde044c404800a80c319bc03281250d9a2ad478187c30cde01443688061018e0ada030c123051e01844bf40c7993e30f4641850503650186147880900c10196366812321fe2024005828f00c30b5416c806100b241aa016c02d0092049455a8f0308b62c9434f80650c4624d44d180c702260adc10d87bb03ee1504421421b9e0611fc780859504350ade4e78c0e84371f0c2f1896f1f2e24bc5cd826d0cf237e432b938282273c0c60240c79e06301c36c86d1194e0adc64f40658246116c34f866f0a6a019406388d70226002a016c02d1649022e3688c20805b0124016808b0f7e1eec29586cd02463c0c09287c3156a4b9449a89a30436030c55c81f700ae0b745fb83530f1a1c5438b84a105be094c5a58b728437022c366884303ee015c16c828f0d9a015c16e866f00160ddc091854d1095022e0918f03024a3c0455a92e5126a268c0458c33181e46d4152821a8117165436687c3237a08844b181f50f12022c06a82dc84372204657402d9e0614d40278581024a19bc5cd8c1907b2195c66688810059018613782d8809304943e1866f0c2601840288ab500922c4c10d83eb161d086e7818b0d0b3a1f842f185310bf206cc4b6850b11fe2c8c78b82b716350126030861308b601240b684331641012633783eb1282116c34f8837024a2ad43ea8f03009214ac3dd81f7050e486c71885ad087e0c543bc8bd516fa31ec10d8cae8ef304942f18aaa862b25045e98b7318ea327c10dc38904da1f2c60840498246116c34f8f03024a3c043e086550ce624a44998ef7114a2244344821b0d1a0a1c9ee877903260124169806d06a60c5418c826d25cd1a260a98f1907aa06a4214868907fa3e2c5b293e3179d0ff65ea83fd16f91a265e98b7307fb0e241fe43eb8246116c34f8805106e1f5429a8b7101d61e0c0638689017619b402c828705a60b641bb86f080c32c94309806107d525263df87bb0f6e0a3c73d8f7f15424eb2451c84303ed0fae78183eb056e268c0928ab525922aaa421c287243638c451d83068e972ffc3e043eb9e06049460283ea8a832ae40b643eb8c4619bc49a86f11c16097e1368b9a80c3184c337806500c2044e091845b0d3e031c01182871e060adc29a90ff02261ed412f83eb1e2609941e893731291031e0a980c687d7048c22d869f0a6a43fc45d90c72666008c25882870dc609941698f2b04df064c1e8425f9a7e439486c874b0e9a06e43c580ba8227048c22d853521fe3c0c12f87c10cda0a1c1e983d7136e064c98740618c260194091845b0a6a3c0c0e9854102d60a8433783b3180a1bc403087b518521d8c13f8e0d1b7a09b4137811307d6228c4214c29a1b212d44d7406182461a7c09287c117fe01843b1827f1c5e38349e18dbc97ff))))) (q (q (q (ReplayFast.packedGroup 6 0x31b42d185b719160abe235847f1c910ab62d185eb043248cc131c7a914a624c210dccb5183e000c63685a30bd604945cb808b0cde085c10c893b13d62f6c57d8cd484331f0c0c783a712d1085e3f18cd528c62f9a0e7c41d08962df426a8b4c838310745c64195883a2d7a0b0c41d172d04f63f187df19aa2f9c0ab8cce816b18a405340978fde142c87e85a3123e2c12045c66f00061182043cb7d256e2d7a02ec7c312de25b449788f3010e190402e4087972e325c636405d98c6325c5c640598faa2652016c76b0685000e016880d005a000c02c880b08b616d434f876909f6302c143866f118204943b9876304fe002c378847f1c9a396416c80cb279a073c1f9890d1b96156c6434059805a202c016800300b21cb4092866f11821d4400586f116ba0174a2c83c680bb16d409287c30cde473450689a308fe119404b91991b66015c6dc8d370916305a02cc66f051e01640b0846480b319bc2da876d17be016409381c112921d9a02cc37106d60d4c092866f11822d742da876d051e2f7c39693cd239a25fc3df8e31129228344d186cd20c62b6c21484d9034e2e4c11083c8800700b402c866f000601742da8769050e04941c5405d8b6a1da4605805c80b300b4405802d00b2000c0928ab50cde24ec2da800b139a2834030c9a30331016633785b517be0a3c0308127022e1b8400186fb010e049402c819507e62f5a043ca6b20d638c43b34061901616d48d88003024a19bc1ed91cd1346000c0928ab50cde24ec5068219279a1eec3db85b523620a3c5e884651542015c4d981a68007000c41e4059851e0b4a016c2171012016410b808700c2022c8c38117024e00b405a8935167e1f0c6698721043502d61b9869f016a14d40928023050e04f416987b507e609941e882e9136d085e0438061005a19bc40787d50de2073e0938125078e1a7c14382d907e60f5a0e4c917196a23b460f4193a2fa254a045c127078e1a7c27d4061810e016414781c900c2022c1b986ed274e163a045c02d010e01840928b5d039219bc04589eb0326203a030c087024e045c37081c900c21bb48834061805a4c0c02c8087024e045c37081c1024a2d743e1872d011601820e0c7d9072a263c3c7408b83923022043c08b1012021a045c02d024a021c5ae80590cde022c048845b022627ac0c9800b0de22afc4e1826308b620e45f0419388b61a7c3ea81250f860a3ca318f7f0e76270c214802317961b8415d913926520b7c4b886cd114a13645c9901d17c9044e22d81570faa1a7c27d80230b9207dc0a990d90ffa0f52045c087005a04945ae866f00a21f0c28f93030e5a022c08983d900161bc426c8c4119622a7c6438ccf0a0a167468d84c28227022c043872d005a4c0c0928b5d0f86518c030c9c312de207c030408b810e1cb433780590116002c378811302af0e5421990b68227021c02c808b005a049433781131282098a089d41f0a6a43fca51811308ca12dc02b88390176055c30e8add0339022e57d8755211216949f890d2810f021c02c880f294a0f640e7847f005a04945ae83730cde116c34f808b016a008429b8a0f1dda1da43119139126a1f042ca80750326085c59f87c312fa249465b863b04420b541e58dd683271e443c384d309fe01f409881c0816b1dd4011408b901e021c0e78059294a0f64016812516ba02d489c8ccd19a6022c26c40b580b20dcc01690ff016a064a10bc72119a5064e1b992d110d20c0c18f40b588b6114c29a82d303260f444db8f13068e431c267831c810f073c02c880f294a0f641b9802d0cde116c34f8217010e188c49a84fb004607dc5f684e3016a07341e5820d1bad085e16082f321c215ec10b807d061e2c7a131cb5d0f8644e44be88652332025c54e8caf17c652e464f40878a6a021c0b2421b996e2a946478c210b3a11c20e7c059101e19bca0f9459004600d497c40cb850e224c42140978f863b1c8cc83a71719021e3da874a80c300b4981812516ba0a3c3378bfd0e5a0b6416986cd06a613646208cb109aa333a02cc061101219bc0308087005a049452d893b00b2025c89c80cb0016073c99f8198839f045c09387d50aee008c1cb854f0f81032e093854f0d3e032a04bc117024e2dc434f8bcb106e201437886fd050e0f1a02cc0610cde24ec043802d024a296c02c9139012e4cfc0e78219801606620e7c02d010e018404b87d5051e518c17f873b039e1a7c370873c839f116c04340978cde0164157809115f619bc0058059227224ec0928a5b1282066202cc7d50a6a116c34f8be1100a1e0c02c809701961bc4275866c8197101460640978a6a436425a8b450ff2098a030c087005a049452d866f012e461c40780610c46268c89c82190206032c28881cf00ea0f1c143812503321b341ca821b0f6a26e210dc395024a06641e386cd050e099416c881305ea01644bd41cfa272268c52d87c30cde14444b6889b14c22e6c11b8bea819708642bb80cb078e0e5455c40cb84320184016812514c2045c09380230d3e15dc04b8287039e461c0654219805a0184092821914b61f0c89c89a30cde14444b7892f19a629848ab4219810e086c1ca845b04321eec55c81f6843300b404b918700c2086210dc061010e00b422d88a3012e461c10cc5530b2a049449a91391346012452d87c312fa066449282b72622) (q (ReplayFast.packedGroup 6 0x31c4337800b12761f9c0ca85f3188e04ac552823b02da2d840df81010abe2dfa0c6c027101a01741ca818d131e42c421787d9051e1cec070802717be000c09287c30cde31c40c882170a321d644f58b3f055a25b447981bd16823b945b241bd8cde27ac3e18b3f12da23cc16081bd021e15244f2852b17310b0633789eb167e077a10bc1251736009c396866f00060e543ec828f0e7642c42178c710322263c3e182c10d9a085c4b7896d125e23cc17a8911074e0b644f280570dfd0bd6333803d1d824e8a160c1df0f4e1ea400f8c8f188e264c1d388e88323263c2f98191154a0ab611d8b610045064661b90ef037e0eec87093f71d821b2a0c6c027101a009c5ef80030cde24ec638818d0092064210bc01f0db2085a024c7c30ada0124592418d8006009c3ec828f00ba42c4638925d085e03840c641bd891229f20c6c219076a06340954191824a2e6a0c6c2190be606340c885f31549064611d816d16c206f46ee418d832206344d48aa4843317c4623420b84da082a0f0cb970d9e2e320cac5f103310176013880d00b905ce2cc81e080bb0174405802681eb19bc230405d984201740b980270b0219bc0058003024a06542d98475025608644f580970f7e03d210cc7c32332077c5c641958b02323c296929f0b320654772804511de2e5c5f388851991065664787eb0b0214b494f8b9b17d60e244228657199905ce0018c7080bb009c4068027101632cc61081251736000c013805d18e216045ef866f02e627ac0ef8c8f0be217cc2cc852d19aa2a946238cd30476448c9678103032a24c20b9c00300ba31c42c0817312b6077e3e18ec712da0e9c49688f30d4105ce147802717be1f6400185f302e6261c5468759010a27820b9c5f10be61fac0138bdf0fb20a3c5188733000614b42cc817312ba1fac66a812b154a311c3be84b510b505ce49588f10cf60e9c2a3405d804e203402e40738a5a1664979405d804e202c0928b9b004e1604337893b00060494039800b18e2335402e819902c711d40b9890080bb01746474073804e1f645ef828f19aa01cc6008bcf161a1b641af826d1c0e3a345728c8680e7000c0138bdf19aa31c402ec52d0b0219bc610856d164a2fac36c8045132209b470393170256311c6698501095101163938a08804f04940138045013e000c5ae8ab500ba0adc9dd81c1083a15ac5a08b4d089a08948898bb480bb04940018045004e2ad41b987ed0cde058c17f88f5038224bc32b86790ce60e94930404984da01ca022c0271012308465b802705ea000c022804900ba077c09285a3055a1f941b982b7024a27545cd93bb154a08ac141810f11f2219c63781e283bf009c02282b7199901260138045056e0bd44bb81250582195c3e18049003e2d0457b872f03bd012609282c1196e1b4432b812500920862160c7c3195e305c58d91f90b461cbc03942b7851e1bb4369408b8426004a02ecf6127760052022c02710123084001802701160b0433792d306e60bfc666805d024a323c36886570a5a4a7c91588f511ee01145cd405d8cde3d8400a85eb17b20adc02e42ff8dda52b402b846684c702145ec83291c91022e001802705ea202404542198bd6066413186728117049417f830f196e4b4c09285eb01160c4c00f8af70e5e0862189c12500920ab636882ad1735022e58d872f01150c3e3ec828f18050bfe969866f0a222cfc4bb821984322e6a17ac003004e0b064048c70855f10745cd42a384da254210dc0b511410596629816517f5079629687a51549078629687cb079901164978044832b23dc2a3409782b612ac80080d11d8626ba013c003024a009c0b08195012e027a0b1c1950fde1074043922b16c9027e20e8b7c812f049420e80971681022e3e191f913a201ce4b487a70f5246e433c404f8cae1f0c339919912621ea46ec40458f8619cc33b87e50746259a013c08b00060494337821b004e1bc4005804f008a32bc02e8073007e2f542738cb680e7004c1098cb680bb32bc60785b725a60abc63d40458e4e17ac022805d0c2a2e3a027c72716be314c5fd8c630a16190404f9317125224ac6388735161222944ae8c690f0a055c2228bc927c600fc80e81a91356004a013c21b0e4e022c00181250cde0a3c02781e116fa46d4013939517aa1f8c03988e703ca16544f78ad302c501ce147815b27ba4e548228c0b024a2df40098bdb17aa2c4c773826d003a381c6584027804e13646588afb196d009e9698c7b0b6e303c0928b7d0fb20a3c39d8681098205ac150866f0be600540398b13010a2f64013832900ae1cfa039c7271e22324c296826d06be48c498b9297126224cc281850d11ee22442a3831912aa040c088806d00e60cd487c882d17aa2354189874483c31c9c00181250f8619bc2f5804512de25b449788f303c2463c64b87ad16821b644cd41e18b2a4b4c2d1805102c501163d387a9003e078436c8044809f1c9c0928b5f18a62fec28586d9262e2c245ed804e82cb130c543404f97f6314c3e1866f189a06cc628804f09b231a433380bd15f625240b2404fa5a616dc1478015010a2f6472983f90652285c02786c51ff60a8a10dc08b000604943378b97196a31b460f85eb0b46086c378800b09b2333c1608cd509ce08045f38bf1194e2a8c16dd26b0356043c47c886721710b066648cb5183e) (ReplayFast.packedGroup 6 0xb020efc5f528d500e602f82ac800700e400182c082970b843f18e7f088a4602001c0030cde202402f405d86a60b9a01cc00302ce00e2024c3e5155d00e6140800304d200e45cb8ab303be01745af804916f901760a58b7d172e3c0c09184d716ca01742f685e3169a43ec5b9405d972e1c9c5be800311121e144b2892512ba0174226863f0c7a16542fc90ff16e501765cb87270f86253c02e880e8297000c4448b9716fa1c9c3e18b330fc610540f68b5f0bd644242848b4d0546443497585a1010e0cf40a592e314d107b620a87e311122e5c5be87270f86048c26b91090bda289c5a641df807209a40ef8b3316ba27740018889172e2df43e1880f02ae2f0c0d88b4083bf00e45be8b5d13ba000c4448b970e4e1f0c3f18286809315ac024403984d20a040fe8039083a0f940ef8003178e1c9c8538ac505821ce499184e7159606a4515930883bf000c8538123108210740ef85ed0bc63a8c87d92d883bf000c40781ed02ae1ce402c931f17860a5416f8c2d07021acc135910d120500e600190a700720c4c5e383e50e4e2aec3f181de8073000c853826903fa0a0409180390bda289c751403980061074853880f178e1c9c01c83e515761f8c76340399e064c240918bc70e4e05ac3e1866f04d609c44d88abb0fc62d4c467895d03de2b2c87f80510b2a142c24b849f190a1df48848223007107be4be890f0bf23e2c0d481ef044202cc78385091d45077e5628abb082e077a0fec26900061f0c8538bc716ba1c9c53385ef049e07f45c1815726462f0c0d487df185a0e9c2a541fd80062f1c39383150006429c53385ef16ba1f0c187896f12da09ac49788f303f9093e00190a714ce17bc5e38b5d04d2093c407815709b22f0a127c00314ce2d7412783158fc60b261f28aba849f0a041f287270f8617bc3f88867129e247c0018abb05922b2c12783a71d8d093e29a85ef049e165487f874f022e00fc46b8ad0859317bc3e187270fe2219ca5c83a71d910b060018b8283fb2b140fe8ac084d3000c33782c1172e2acc574835b04d20b22160c66f000637fc16043138bd63622187c0150e8236241f2810f14b10bfe56685eb15890bd669a876485930dec15642c186f60d34156c6f51be501260248b4085472d7c39388e6850f135c884428180061fda0b6c26b185901760ab887e809343f428588cf0592127a013c53306561342001c125004e000c40482ae8007009c0928049024a000c0138b5d156a10542428217032201740928003082a12142c181c102da1cd47048337263d085e1ca90b702ae4384217821715b60dc4246421783761a3403f8140840b06ac9f141bd913a456a0cac97718e104c665885ed188104061cb828722fa137a07accaf0bda30f202dccb50bda3112022c44f1909009e013880b0329009e0928003004e081c02d8045037a040407a820502620642102c1250006058c10386571012160c0b686150fc21ea482f8739040204244c994dc837b000c0ee819482630a4436884d8808b0654092800300b62024022405b837a016a034cb6507ce290a02dc1250006009c098805b00d20812103c217149908163ed8125000605b42c1872708fa1f0c33782910de2142c7048433040a160c23e82910a161f843ef8d1b20be0644100851e840b253c8cd9109123e113c103406988fa17bc2f1846d20be1ce4407405b82620494001802702da160c23e82810522142c39387c3090a1f8c4b68971129e466c88485b9125a22944ae832f06be0d9c2278445144a267c5268f0727c6407402d8737223a081403442818a660494001847d0cde17b42f194dd20be116c40788990c2e20a42bc8cc324ee1c2a10bc3e7171905b62c181e10d9e0f9c5264131824a000c2c18727004e11f43e1866f0522106c378800b0b76142c68f8e530a3e38243ea84990262130c236413188b61a8a013c1bd000604940b6802700060494022c58302020a440bf848502621f8c0228b5e804f009c0dec8090329009e013805da8c6203a013c1250006009c148858308fa01743938003024a1f0c2858195037a12143f185b8837b142c36c87270f8628b451287e31bda25c4884892f114a111480e82df28de47ac0c84195800603d60928e0880bb14cc0018125101e0cac02e8b7d13ba17b42f194dd16e6116c465405d80ba0f9c52489990bc6232c523405d87ce29242f6845b1471009e001812502da03d4013830f1386049400181910e420a44404805c832332245c9405d82021f0c4b6892d11e62e6c1f38a4903fa28fa013c00301ea16ec37687d909320a3c4bf802700ba008a0c6ca1b07ce2ba207ac125000603d40b6d4631c11058e5ad8a3e81eb049400182910b061b6420d872701ea040424281310fc6239c5af413187ce121451f87e30089040608083e702572df42f58b5e820329242f58a3e81eb049400185bb0fb21264147802703ee154c02e86a3026501761cc80ef1819009e00c874f0f7e4d5a001c02700060494024c80b055d000e013880b004e2034013818d0cde002c02e804900060494638810101ea146409582c1173504ae1ca82f3216e52fc2178131076a12cc140410198e204ac2f985f1154a311c11d8085270d0126013880d0091018639782a28093063402e802700060494337893b0016012423a816300c10126337893b18e204040248b9a8203))) (q (ReplayFast.packedGroup 6 0x2b640078ab51c12015402185950b46167402481b500b24b4c0ad888727310166377883308be008c0fb83c702a62004271404998da322c06d91868087268c3e3880f036a1bbc4198b2519522a941159381188e117422c869f004631c40a9852f0f4a30343928ccd19a6205c48e89350c4616dc4f88e46807311c4540400f801e0a848538043001e0a842f58d89001e1b7c28580430bda000c01c83e508b22d3201cc2a10ede1bd458c826706b638141be80388087003c15090a70086003c15080b1009203d42858b790dbe0a843b7837b069a2ad46c480592212168c28f87df1a162f0c10085b681eb0a845c140b18a16010c5bc800f0dbe0a8405880498e560122058c76f069a2ad488487e12721010e0078043014f0a848534043801e1b7c150876f0006142c021837b069a2ad4024872b120a01666848b1c80930124574404385421dbc37a89e9170e24ec58c826706b6108c67f9108801f003c02190a6804f009c8c3404380b2003c3b78003195611f402180db230e022c407404396260d7c0018cab0ede31ec06d8caf196e1b5423580b10b6e4b4c00a8f6100261ce40338cb1014e18a402140678cc6245400e84b5050238cc740827d00ce134a058c7d50fd611640e492e5183a09c44af85952715016600790a7001e000c6558b7d08fa016406d8caf016232dc3f184e717a902c65898b7d08461cac3e3894f12ba11f402c8c0b000632ac36a804312c232dc658873309ce2b2433183f480b32c4c0018cab00b216dc9698c5301b631ec2968caf08d602c43ef8d13122a32c2058c72b0846463a02cccb70faa000c65580590fc21f8c3ef8c9317aa32c429a8395099101663e3800319561dbc02c8caf265a116439981c9076d016639584230f8e1dbc1af86d5221211640e4400f8006003c02c85ed159e0bfc22c8ac280b3003c42e876f06f61fdc285800315662abc1a68acf0f8e1cac02c815b055a139c55d87e3076e442439986cd0daa2b4433088250162260c8ac8c311b1211e40178023052a168c3b084c314b1016655987c70a161dbc563859d03664b6402c8ea30a3e342471b82370b6d0166563859d08b236242db852d1a16463a007c00f0bda17ac2f7800300b203d408081b1055a2c1c30b800301ea1f6c10991e702c605742ae41019ec24c0c78194dc81eb2e1c54c8c5d07ce3c0c52540598bda17ac2f78059031a026c2f785eb0bda01640c6810103d6116407a8131033e309a0f5cc4d18d2318c0cfc6d5043504062f785eb0bda01640c681010daa03d422c8c62820317bc2f585ed00b2063433187d5033e3d8497285350f06117c08083990045067e2f185eb0a16067c736895f11a211649698c4d1cb6318a0d8c4590025067e4f98b0f01d62c220c6c00321562e1c54c8c5d18760f9c1f58a4a80b3016402a409b8dd62c0a02cc19508b2306202ac0031989003e28582ad001e036c285800f0ede01543958a0b2632063458d82a30daa016458688171816231a02cc46b00b21ccc0cf85f70bf22c3c25a90c70a1e2c2202cc66321b634fc2508aff161d0156285800f156a01549ac8b8d15d239b44ae895f128e24dc04d80e3129e1e6c3ce8b79036201642738a7104ee198c34c8735032106c65bc8ae9166605e455e8b9281c71f843f1887f16e62ccc33183951401026e02a8ae90a164d647368965124a257c49b88ff11a22e3404d8b650f361e743cf859d08d63c5c31f849d0d3a1a5c2b485fd045e0ce446e40558a16003c55a87c700aa1b3436a82071636038c41184e702b6331c5f18389230210a49dc40e38f8e142c64181b3193e038c39c8a9d06ca0acc63140e38a161f1c0d98c9f0b3a2c6c5f187e307120edc6428f970e66111c2fb91810582331a02ac7c70a16003c3ea8ab500aa081c58d835f221206c43f087e3198e327c5f186630e720e542738a9d0f06320c1b28c6280ab1f1c285800f156a026c02a8395086601642738277051e1ccc39a8a970322198c50f40558f8e2ad42858055138644248cd8735268101563e38ab50a160154071919b0fc62504109848481c71ccc07186170581038e3e3894103d5015655a818d15de302c56487e305f601548cd409b956a026c98e850b05ce270c39a93412211026e285800f0faa2ad433189150136038c1ca843300b20f543e08277051e1ccc54b90db0ba20872147d19b0efa1e9c3d087dc843b2a5c86d84f50439038e28582e70e66038c2ce835f11922f3a071c0e3051e17dc16042e78a16466c3be87a70fc61e844af8bcf126e2602160c6630faa22ac69f880728523b9c29a8a36851f0d7c2d440e39282011204dcab50a162c342ce81b308d62c3c02287e31a262bbc57985b6808b142c0229108801f1f5455a876f000627a45c3893b16320d7c04d9463051e2f743f183890fe20edc88488af0e661b3436183f1001e25e4a30409b8ede002c37891091a363434071809b0e390ab63b7880e8547116496642878c723e5c49087a911fe333478b8c8e846f3e5c3a191d4820b0e243e5852d06220d541ae844506160fec454889b11fe241c11b922f0cba197c08281110bfa17ec79f42818cc634fa138c5350e9e1a7c3d9426b89e60c9a134c01902ba14ec5fa86bc849f198c3c1822388be1a7a0fec45d0d3d07be22f854d0ba5053e2fc814e8007417400141ed811e069a001c0031016) (q (ReplayFast.packedGroup 6 0x2c65c846b1c86502489390c71cae17e464d406980d2041600180e080d3000c6608003001e01540348c15195631f4285859d17b204142db826f000631f46558c150b3a002c131846b197104160018cab001e0214091813f08b6448c0f9869f035220149ad86a716e2326a034c00313d230546558c7d0b3a330428580690b6e041409b8108820b1674378800b020a394c235943d1c9101a60018cab182a31f42ce89e90a1633140348137a8c62bec36b8113953227ac95a4069800633140078055022601a2082c10518ad04266568a9b18fe2e2462f850b06c9041654a8365170101a66558c7d182a32e40cf8cbc80ab493402a8105160e072428f85bb08360a44034858308fa081c0cf846b032224547204105801e01540828085221a203c3ea81dd093221ac33190bb059a07f41e14105820a015458382450a3e16eca6e841b08da0a442c18b5d040e072439486d51a2e37a468c844f03bd041602a85bb0836116404dc137048a11f4084809b10e2368a02ac0030395003e007880b00aa2e0a07ac15b247611740fe8a6905261ac41ab40db82b629fa058c3990959015607a80db001e202c02a406b904e01aa02ac00f00aa38242d98827016101ae268813b00d62aa2058cc0b09a216cc035944b27fe08ec09d406b80ae008a02ac10501ea036c007880b17360154405800e80ab052c02a800f01ea33546668c8f00d63084058821918e102d661080b188d61b5463888db188d01ae6108b25156a2de4058847f06be11ac6388599016a057c3b1827f00d638d490b81bf1dd641aa05acc710e563c4465440b198421cac36a816301622cfc13f8961080202d44fe4163929a268c5528c710b321e920afc663096a007461489af0b3e3e9442182fa829749340074055801e20340078bc501ea036c007880b001e2ad407a8e090b6a116441e805514161f1c66a8aa5199a308459280c9188e1b541af850700de077c674943d19c90416406800e81eb000c00780e190163312058c66314a1022e40e808d05b901ae13f8b790b0233546108b9b191e33346388beb19a6032494f86d50a5a0e2432d909880b71f842fc885880b31f843ca4055903a06140f6403995d21cac5cb400f8072003c3004039801e303c01c800f1012308201cc00f1682003c02a80390f8e2bdc60f872b0846036c60b806b0522302c2738bbf06be016460d87350cb60b8443e91870115016660f8af70e56007c4118817118e072453b8bf280ab003c5a0805500d6003c02d805901b6305a02dc5eb0bda016a02ccc1f15ee0d7c211872b003e30043e3805925a62fec04c80b1074e2efc9908e7e80b3007c60f8af70f8e1f540708bbf072a10cc1ea931d08b201640e4821d0e660eda070caf708461f1c00f8c1f0e5625bc4a5897118021f2c1af838902f2306c22c80590392301c88483b70a621a0a058c52d0b2e17ac21187b080d7003c610406799a64b7c0218ccc80b72fcc22c8bfa80ab003c01cc0031829001e3318006801f003c01c8cb5101200e465b40438cb621f201cc00f008618cc0078039008620241508bc6808703d401cc0550006003c01c85eb1012010a02ac0390006003c2f5804300aa06d498184590029010e660805b08b231b201cc00f0092010c00780390296202400780031982019c2c180db0425019e00787c71646108c0358c6d0b46322c29680672632333c3ef80b101322f9c39c92ee80cf322c2db8c6d0b462c8c4ff89fb000633043ea866315f6332448a846b01c21ce45f380670392147c7204067922a168c2358d130a5a108c3e38067020a463a070d2ef13ea36c2035c00f00d6185c869858280d7003c0018cc10faa116464581c91416167402c8ccf0fbe45141ac844880b31f54127403995b2010c02a803900d601640da809b056e4efc0da86ef10661f6c0af8395272a0384871828b02c630d40e385c700ae2a2424a8377048e15fa0b1c3610a2e388c4cb415f84d205740af409b82fe16f404d415f8a72118c0ad86ef00ae0dbc0af93b882bb1bbc345406b80aa003c66a86ef160601540078cd5036a2c9496982f50f8e01ac9df8b3f02ba4cbc4be816310ca31345468c27045621d20b1c1e518e105761ca86ef10661174427802280d71bbc23f8833277e0c0464785b725a64b7c6128ccc8073010c02a853500722af402c86ef08be20cc34f8023137626740ae8493109e26d202cc00f19a900e6021853500aa003c01c85950b3a106c7808059191500e6021805508b21f1c0078cd50dde06d422f883305ea008c7048a0f007217dc86384a10b022c94552806b188d00e6377883308be008c50785810a6a1a7c4dd81b5277e4cbc01c8505050d010e007804300932fa45cb40438092010c007814b90122b5a058c38908461f1c39282b9074e052a024c0431012012204dc163048a11b409b92e08093003c02487c71646329c21187e10b06026c2d1859d18da322c22c8f0321a607245058449290d026e3f08b2308461f1c0588c6d0a5e026c0c68a0b231d06366058b23031a4c640d8c817118d06362118f108137322c04d81318bf21f2c2358ef0820331b42248aa325de468c47c88f110ce247ca5c910117ce139c64540b1964602c47818c8b0bf214c40808f170137026c66441018fc223f44a784590e6102c63f08b2308924e0422c8c448093000c4048cc08087) (ReplayFast.packedGroup 6 0x31b42d182bf1005025e5a68bf318462a042d1822b07bd01a60e4851f0cc63d840348cb516fa303c6298a9318662f54032856f1bda257447181d880d301a460f813d188a2a8c2398c6c80d3072428f8f6116f2056c032919b00ae1ccc2ca934721b60d8c06840658fc6038c2538cec80af2de41134045981606c4022808500ae21aa022cc0b03622c1c8c38b7916ba00540228cb5195e303c65887350daa1f7c38f865b129e21f44ae82df1161015e273880e808b2d7460581b1160e461c5bc81fd08ba008c4138595101e139c11f8837138607340588103008a015c38f8b970202329a02bcc6917262a7c65182db17c9011600a818f02ca31b2017c013004e00bc583851f0b0611f4148820729ba072436a85ed0e52015c5bc817f0b7a380468c8a831b6a0e9c512804520962d1c0e740578b062af40c8865b0e6a21e425084a520be4ae4407402f801e004c0138b0710da11640bf85bd0136209c88692eb16d21a2c1b582cd1a0e1a147f183d0804f004c01780030396009c23040559816056c9ff81a100ae0b441678177063e29a48228097041d014e1068240805f004c0078003039600bc40784e715a6084c5f8402f8006004c0e58c0b09a231745c389e919822a640878cab153208ac2f58c1517f2142c9bb8379123e06a44788545234614ac3d48c9b21ca044a009c013101a014c009800f273219941b98325006a008c9df86ef05aa40649718835276e101c219843105ba00bc02a81b5102901569cc87bb160e116496985b7127e363a029c003061a004e009805310163352029c01300ca2c1c03480530146202c647880b199a1f2c3f38b7918e209fc3b18c2117360324669852d0daa196c23f80552131028e00980cb002601a405a801300a6028c38f85ae8147004c0348053101631c459f82af165501561d18dfa80a701a402a8013001e01945838bef0146202c02990ef04761e2423140538cc61174011805302162402029c23b00a5028e0098069016a028c065c80b191d02d640593bc8147003c02a8013018e01940348b07014602d46668c3d18c6055c394852d0f622f8a05ac80b0169028e06390bb0d9a198c5f78b0702d60a841d9845d01f6008c073880b199a1f2c6388c21173628140648beb01961604915918f1de2143c47a88ef09b61dc428688d31272229447d849b014615a43648209203a0cc47a640fb817a220a065c52b18522532063cb5d042e007a034c055001e004c0328b0708b201a49e2845f10421a7c9da82ef05be007c40580cb056a4f344ed8a0d199a2e6c669827f0f8e010a034cbef08be208200fc415083a2cca009c0131916004c06385b725a62de4007806500aa31346008b6518f6142c2f5801f0a3e309c7008d190e520e9c1d2818e803f313463d85eb160e320c36a8c8f083a007c64387df0e3e011200fc7d517de198c85d845d03fa20c43e080231d7603ec53d83068027031c2db92d300ca2c1c009851f0392007c6648c1f08d611fc720401f8b6e0724969851f1a323d845838069278a007c63181c1165501a62db81c925a6147c68c8f6116f22c1c33189152176390436689d7245623d447b88e3103e01a40a4872903b101a65f9833b2321004e00980c70b6e4b4c0078065160e31b45cb8cb51992307c09e8cd50bd601a4667865b08d611fc0b983a31bed01a65838cc9183e31b42f5866308ba20c40988ca68027031c007806500aa01a43f787eb032a005400987d5010a1ce488692eb10da0d4c16f80e1119a4b8c545843b1c621b345b184291ac612c40d490c30a021e144ae88a707fa0ffc2f58bc881c3198c22e883080d3031c969800f00ca2c1c02a8137003e331c63181c10fbe01a200fc5b725a611fc00f86d508d603846898c531962027c034c52d00d1007e5fd8c1b0a5a1c7c00f833b231d038623580e103d504de2db8b0717de198c85d845d0d9a008c0a981370faa03cc53d873a826f31c46108cb701920386285850e818f003c0328b0700aa11640e480e1018e309c6458c8f18022d9464187290daa1f1c20e813702c6321a09bc7d517de055c09b845f14da093c2e440c7801e015403280e108b2072428f8b07018e2e5c65a813d1992058460f8cd50f8e11ac2ce87d502be4f140d992b5194e0d64551415f960e245409b8e4081c311649818c1925ca048c3ea90ff026e0d62063c00f00ca015422c8b0701c2305c6668caf171a070461e859d0faa1f1c39480c704e204dc663818d0fbe1b340224137829642ea070c055001e019422c81c901c24f1409b818d0d9a057c5be8cb1013e1f1c0b1c7df02c506363ea8459106619fc1e387bb0f7a117c41b86b502a61cec27193b708664d8c0c6886b063e0b2c0f3418d9072091ca4784be82bf003c032845901c24f140e486cd02be167400f8b410676306c3e381638e6a466a0afc00f00ca116407081370faa072428f8b070cfa117c23f814b0d3e3804720886108d636d41d38b4082971f5433e81ee826f308465b819f19a503865f786632176117c36681f700461a7ca4c87c10faa308465b8b9b188e2fac731872911a637b2034c71f231d019600180e100ca01a423041098bf24892032c003198201a40078055026e147c0018c15195622540848065198904fe3f08442826f000c03489e90a3e30546608c7d195622542ce8cc5026e042663e8c150de2)))) (q (q (ReplayFast.packedGroup 6 0x4840a9845d01b602140f984d325d644341248647016612c4074886b0376008a06dc093029606240cb8239010a04840a984d3022a4bac22e802305d20334119910d0c8e13cc2c884b10942116411d93470006476406d8957234a039c2858afe824304841d641538006052c11d8501047208cc11092eb221a116419e82730d7e036c4ab8b571bde17ac9bb891f11e23b9493580e7210246920a5c1250191052629390c2807b145401e41478e52269a09ec62d1cf904de03c948129c104c60018125244d04be17583208227071c011410b8a620d42083c5f90bc625f48de890f04423a1a082c2df1422173a080c7c716a503ee0018b5681eb29cc0878ba681cf000c62c8b6481c707845c340e1824a036e5a0800315c100f6331845d017a0bcc85e803d0d561a6c4ba90e1297e2c447388af4803b198c28a82f31106007452f40a382ae028a06cc00310122b7a06bc003111503463238322819704bc09180c980062be2062c72713c501965d385eb1759013e04b80c517721dbc032804f14e62ddc5cf87e3175a2ebc39387c3096a049413a8b271762105c36791990bd62e9c13d80ea80cb2ee43b7806514e6202c5d68b75173e1f8c0928b270f8e12d413a8bb105021ccc22c8ba7174203842f586d512c22bb2032c201175212d413a8bb1024a2c9c140875b03a6031403285350a7a12045d3813b174215cc2db89d8809f2edc25a80c9175e1c9c5dc812504ea01945938bb10a6a10943678ba7021e013a032d0d90ff204945938425096a09d45d880c9176e43940d482810e322ebc16f87270c82185471589330f562e7c44f82f315da026c03283a8819317bc5d680c590162ee205accf3030a3382058d1ab1cd9029e39a8202814702f4331855505e61174355869b069e4384a5f8b351ce208d204dc26d00d70494593406988462d2a032c1071452040c0878ba700d210940358065012f2edc4048bb880d709b422c8bae80d317bc2f48bad239a2eaa032c72b174201945d6880b239a11644d19091175d019622c8baf0a161b6498b405780ca015c5494065824a2df42998f01226d015e299874f00ca008c02b812521d2074c0998069175a1a7c5854069824a0ecc4ab4065824a2df48748117226d015e566805707d2292202bc2e5014d0156176832280a71d54518402f83ea014c0f94015946a3aba000cd290002121c6c2401389fa20ea007c22b26ed000e82e8003101602c2001c003001e004c02a809702b61f3433f400f800600bc3748055002a025c781800f0026429c6c4860108de168c02b8ea30e52203c273801f1e220f3c44b939080af198404280f508ba02cc9758b6b03ea18240d7840716d9015600180552476004c00180550dd202d404b800f002a015c032806902462a0a032c06b101d015e46286e90cc2021422c845d221a02cc97585b70d7207c419e88110a7e175c6d54055812e000c00a8013005e20cc02a9351261611fc300846b0126429c3008ea30a0a11bc28f86d51c850156049809b00a900be00180150026024c3794015802a20240584015805e0e5c0018833002600543fb86690de500560078003005e20cc36683970042004c03287d905260aec27083d305de4594853860108de02d45e189c90a161f7c38f80a3002a015a051c9c9016a180485388330d9a116428f9303014501ae0a585b680cb00bc001883300261bca017c003005e025c009806b02b6019407a84d1092a068a032c06b000600bc3308097002616c4853860108de142c0628ea30a3e1ca405884e722b2272409d8d89206e019423940c78bee2162062c06b000600bc330845d03fa19c2058c013170501ae001802f0cc21f6404b80130162031405a806b0fb2198422e802302a603cc0d140c5816216da05ac601214e167498540b180061dec01740a3a616028c2fb85f925164e42051c46f0a1616a405187e31a020aac55d40a38a1616a47cb87c7111100be04b80030026036c0098003012e00bc85386010de64b4c2db847f014611bc285880f0faa02c46af94c71d3203642ff40b184b2015428f40a3815602e429394c704b100060008dcf0002361c6ce405583fa117402a402f805e117c011869f02a608c404dc7d5101d025e00987f680d3147c91d88c500d101ae4fa851f0026118c0188069839236d47008d5b074e0af455940558046054c39d934f07a901163e38b9a805f117c0fb40038026000c22b40278e3e1e92009c0270026024c0174013801e009c1b98013005e2c1c9cc86ef064a19944048cbf0106035c99d80230f32330c27e8256805f000c1868027801e009c0348013005e01144058b070b66056c11d888700aa19fa034c013004e00bc58380450b66302c0354045a49a009a017c105004f003c0098027160e00bc6059187008a01a404b880f09ce21ac03f8462812f302c40784e7159221ac181803512a501a60098027001e2c1c0179187008a3d845bc815b1046198c0638985039201a428a880f0426051c4a082df012e026c3948cb5172e2f9c60f8c6d194e168c1a2926b0bee23bc77c88a514c6031204dcf6118662d345f98c23178230ac2d1926b11de23c4452891f203a111c31f4097812e307c6368ca71e22168c65a4097a33644243998353149d01a60e48663130a461c7b0849514be203c0348097196a1ca46194097812e1ca45cb8c1f1546) (q (ReplayFast.packedGroup 6 0x154042831b02be51bc41482428067034c01a8f0300120494096811b00664a3401140d3806a002400186311ba2034c08d8023171606b2069cf0310161f4c08940d1806a3c0c405800900061f4c06880d30c6237440d680230236044e3809349172a1b9c1de8113100d034e01a8f03024a034c019832481a7034401a8009000602bc092805502be4d4c07e839f05e20c7a068d10d006b052c29987d3001202bc06882a702de00d400185b10122065c069416f8cd616aa069c125073e06bc0bf898c81a300243aa857d09a2052a01ac035029502be0048b3b00ae02ba05fc5b1029502be52f80098012015e781814a801304940a58057001202fc057837101ad02be05785b10a6603443a781ae81a316c43e985330b1a188430f80d0817f002419240358b6214cc3a74009829616c402b80af006a1f4c0698009017e1ab2004c0af0011034e0a585b100ae02bc3b48a15024a2d74171933f10164c0c036812513d2202c40481c923b600ea057c5b10a66006c010839b0aa605bc057889880af052c2d8880b0fa6049429989c31392115489c81b101a6006c0108f1f03260c7c22c880900ae0d4c02889e913d603b44a7850b12ba44243c086cd00161ccc31240d383620c8c2d88769031200d406983c714c906c63e9853322fa13420d7c155004506b633582f104850696011869b28b904de30281f080ab01fc547813700aa09e20d1c4af01e106864f593c501264c620ccc7e11185065e07784ab01e506360c6941e832b390472a86931c39064642f840a814b06fc052418d80421da47f341898ed24212051c1bb0d1a1aac42b871680c3195c030403d814600f20c3c005085906160018a72804b0f94012400180021fd206dc1ad01b505fe33384aa82af179c0ab4153883e054a0bec6d5114105de0018ade82e7000c86a417180064ba20b5c5e527510596001817c800b1d5c0024163800646920afc66308c905760018dee82b71ca426a41578e4632320a9c72b218104ee394813a828b0fbc02f413b8a1229da023c65b008d01ce36c80728147024c0514135814e25ba097c00312ad044e3e9947281db049407840dd8006049459683dd173902ce4e28aec8137141c11291df0995020e3ae84e480eb026c5764001800222ca035c0f5164d01361ee8003176500ee0018b58804b0f8403540019d9a000200cc2e5029500060b38019101a2024000853508b200ec097845b0d3602cc0928575009a4df401280af0f4500964068809000214d422c803b024a116c026801901661a6c01286cd0f22134c28e806d0156000c52d898902a60b7c4ee89f3062e279a012c0010a6a116401d845b024a013434d857526fa00640978023026a1e5c28b828505a9000600080dd05f2051401a85c1004a1ada000c113024a2de400c880d0166296c404812f02ba000442980750276006c01a84d3273a14043c8851714324c1c14682990a221efc04185f701d9054e59f85110332331209dc113003204bc0ae846680eb00040898019025e05742338529003600c401a917b09a61e4416b40018226049400c880d016604bc09d880902ba2de452d806509625084267804d00ea006c0188309186a0e5459f851102a63bbc20783e3267a0bf4313813102e21b348cc80011531054e10f84410dc64cf41a582d702621b348cc8cc4828b12d406e885309a60bdc28b41358032203405988090a3a4b1409a412f80422132026c80d1012006403a84b509620c24097804c826b146c89084d2825f14e430c84b506121a6c72887db15cd0136026869482273b340b340eda1b251f206ec4b503f6051438c8113038a1d3406e851700ed026e04d8bae81072cfc0328cb71bc63e5a00cc01910a603b40418523063d020e00c80b9101204bc04188530006110435d40ed803204bc04180ed038e04d2076c5df0f7e51742e04019896203b400c83730a46087ca6080d6803300640a4c325063e020c09ac2ef0045006607684b10baa008400c839d0d6e4df420885650a4601f419240ed817a052403a80ed026905267d285dd0bb21efc404812f01061aeca16814906da000c4c441498bba04bc0418148825f214c269939d025e145a09ac4b1026a07142918b1702931aec203831e826b02f403a838f19a210442ed928b05de1edc3dd802310a204d41d840a5814a1042035c00300d504f60b5814a809f013c5d540f180064762019c03301e207a4099412b90160192090c003174a0f740928b5481ff18ac31140e9934a194a06dc833052d03360668469218503260df82f302790196001806507ba049409540b396ee030a054d2ef172d024e97580930166448c22880f101b6443422c868b01921174831802305de02a2064d10d067a02cc228912301e21a2c22c80c901b602140df81b9053a14e42eb9063140604945b485b700062eea064c0930166448c22880f10f6e1ed422e92eb221a1a2c19e80c9037203a425884b90de61ae41c8888a81d3430c19685d88193024c97580b308a2448c078845d00460bbc886868b20c6116406d80a983a2085405480b718d60494861814916d2192c0d240b38166032406d81150295036e22e8b8b0045032604281f3041a0eb405980db0126198c22e8515101e20c40c3913b01fe1f043f989bf23ba12cc35380c881b702cc042880b0ca2169c8eb82ed09d102ce0a582330472) (ReplayFast.packedGroup 6 0x18e03181130261018e5a68b9b101203c400e887f009a00e40368b5f178a2df41068163017a474c03184a105be029407cca6f16ba07b205ec01d009a2e6c40480f1178a2df44a3895d02fa0382036cb9b101203c400e804d0012202c5b28b7d033e038200ec06d003a27a2036cb9b03de2d3413480bd0e662024078806d02c61f841c681c10072253c4ae801d01c72d3440480f101c603e40d841ef96762e6a05ecb9b101203c4036838d026207042aa80331676058c3f08b4d04d207ba036c0bd00d904b628580e080732e6c5f480f10e4e00cc3948b4d08b204b45f480f10e522d3401c87270066198c22e883102c62d7c405826f16fa08ac5f480f10e4e00cc3948b4d0fd603840d1850b0469068e22c856a825b013409681a284df29bc5f481cd81e200e43948727169a024c019412d8e4a1c8457481cd0065035606a830516fa03ac137812c81d7072c03285e301d6058a096c12d060a00e40788b3308321f8c5be894f12ba03849ac934a84df035418289ad0d9a00e40788b3308321f8c5be80e10a160d7c884812d93d211645bc40d5860a4d7c01c8b3308321f8c06a812d16f225c4452826e825b03c4182935f166610643f1812d04df39a40af412d915e04b413740d581e20c149af8b3316fa019406a80e100064d2c4ae92bd164d09be22c803284d317b40d841c196ba020c5cd415f80062c9a0a0c5e70789035607084590db200ca046c809128604945378171045602340af85251b190326375819681371f1c0b88ce681130dac0cb406d82820324842893d01aa0224179806d0b364dc405d81c5165e0704207406d8432072c036876f003a21bc01986670262026c0704267821e098e1d080fa84b306a42a54219843204945a64219874200ea0e5c1250432072a0c2c3dd0309072e0928258832314d45b781cb00420e6c17786af0321072e22d81cb0ffa1ada12cc9dd00060f7409785ef14e5095e1158a5c84a30874574424f87120e1c5cf424b8c2e058a0ced077033909265a6826d1601091e1ce8b848383416c0ce40d9824a036208cc1c102320732122c3dd173d090e0df88be848312e40a4423f9b82058a11dc6d101c108de26180e0809b04940268b92846b49a493542339176058a118c53502c5080697582ef040108be08f8022827306ec09c4227894208962ec8162843f4a2c0b142118422155c290421d800627b210dc3a10433202c0bb4217874205da10ac59901c1084e2ca880301c1083e3f085311b361f2c779420d86660382104c7c7083a25c2103cdd102c5080e28280e080670494019420188b6193a0fecb15108e253a0a2c6cd0289036e06d8a1283d70e3c0f541fb8db203820fbc50701c1058e092816283df0a9407041ed88e603820f5d1170295079e24580e083cb124407041df92c203c20d9c3b90acd057e06f8246824306cc5be4113824a042658380d681a70e6c31b40d18d4e052a051c1bb0d0e028a041c2f3064601e403f8113037606dc041402981e62cf200ac80b0029009e09280d2802b034400a8109145e16fc01481df00ca04945bc87d5174e013c20987d10262196c3ef87d30faa2ea429687c90e3e009c8568fe5173d04263e8813100ca1f543e987b501a22e9c5d68ba9174604245d78809176e19fc36688df174104263e987d517521f4409882c5082503461ee802880a3043c8594015802a03843e980290fa204c40ef812516f21f543e480d110120142068d33f129a019436a80d118f62eb4658846b070e23aa068d33f129a04245d48c87070e0342084c50b033e31a40848ca280a3333c65a8bb71916329c32d838709d900563e8813103be1f4c00a80510b6e24544048c8b194e307c65a846b0f6a17e40af84a1035a391a028c0150fa600a43e88131024a2de43ea8051196a2edc6458cc1194e0e1c32b84ed183d014609087d3129a00a43e8813103be01943ea87c90f6a1d249fa85b700a21c5473384a1281207ac23581e71a26386472581e5175907ae5d48c7518fa0e1c3f0825083cf11ac0af896b1a2638645d581e58d1e0e1c1e6412180521f44098812516f21f543e98121189a2e9c6288c5d070e195c2768050802b1f4c01487d10262077c0928b790faa07940908c4d174e31441c3801518ba195c2768bfa802b04846268c510bf21dbc2db8bfb13ae24542858e47002a39020f2c7d3024a039c092812f00ca1f4409880e10daa2362014c1df00ca04945af880901e207943e881310fa604945b28b87005248aa0f2c125101203c45af87d316ca2df43e8813100ca1ed433f86cd11b22d02027c04f1765009e5d48bb314e614b401341e1824a04ba0efc7d325a50776394824a83b313c47b640538fa2014a0e8c80b025d073e3e58aac839b000c1c941cb99a2008a0e0c6ef032d06e609280fa833b06740a541058bd2229477b81ab020a2dea0dac5ed083e05fa0d9c0e1166e22da0d8c80b16f906be1c38e3a835b1ffc38a4197824a035a0c4c4ef14a905fe284872921761b348ea8a3d233505c65a68a6f00de2ba20b7c71f15c5057e2fc8e650a621f2c235859d121504b63e18da482371b540704113a1c20bcc1ce840f086e020a069c80901e1034632d903502f902be4e38022806b00bc01a814b00ab04a40bb40358122052a019c171170d00be001880b001202bc01a8f0301a2034c9b48033005e))) (q (q (ReplayFast.packedGroup 6 0x243dc87d3081a027c07c404b80260b7c17582ef01120c6c06681090096201a066c1091012202c1a980470066020c32c8721024a080400a8065019a201c399870501ee251c0b0895d03f61dfa066c0cd08a207d40dd822f0271033606f80cc8113443400982eb05be020c08481250012011c019804b0112027c07c840d0f7e058c09f817b00f302ec03c80d103e1027e01982df043601fe980841d0cb21c843ef87c312da1acc252807e8113015c40590a300ca092c20e83dd0d6612945d1407f9746042c613404b808e00cc04187210cb2004c16f87330e0a25143ef8109024a002440587f900fe10343df804b02c501fe084880b008e00cc04187210cb21c144a287df024a002407c804ba6020822009c31f08161ee420781b7143a091c08480131f0a0cfc16584b9053e4bac191875f00fe05d40f4819d100d004e084880910160d4c20587bd0f720e1420780f9036e011c01980830cb21c843ef812500121f0c044817d09720dc400988070e1a13dc025813121864c0404f8c45083a04d2009c1a9101204942fb818909ea004c1d790c302624c0404f820f184d05f6404870881070424041804c821304240be838f02c905f608483ab02cb086c0044119881e4aac16f8b290011042606c880e808f3b34084817d02ca046476680090a2a013404981a1026209fc62387df008e179c101417d82ca046407c81d9101e05f40c88649236e07c403c80bb05d6091c208839b0045059628a81a11d9a04640268009101608ec04993010fbe0594078803b160e1294098820323a509260f78f108477145404980f903b21ff420687bf1686071a0ecc0f90466076204fc7c70fbe4c0411d80471296251c4b7895d02c22bf404f423b8e6a03c2101c9450411076631881a48343068408c8ab0816f02dc056826a8143028438b4099842a02620d3c12502ed068e576806f174502a607881f71699022e0df84d8806f1b1ca184031815203640d1808b0036116c0188037289a3a3c0a586cd103216d43b687b7034e0764360408b8346080c045814a840700cc0fd80d901d9078e5e68cb4837f07ec07841a381b2241401981fb01d9060e262824881530364054890500ed056e1b980ec82a708c42a940a980ee052c22f808b8d9a20cc4104077826208ec0194021838220fc0e382250042506a024c231044900365e2804916fa29bc054815f0456060c599808b001a054c574400d95d21f843ef8b9b172620240d181c101e2041c0df822506be1eec38d871506920be43ae800d00ee008a045ca6f16fa057c5748a5b039600e45a6817106d2218c433881f0fe200945cd8ab3101203c41af850902b60234366808b19c502a65be815f15d206a405487e10fbe2e6c5c9880901e20d7c0d18b4d02e214240eec08d1a124aa467141a383820772054c0a902be2ba45378be901e2054e01c8b7d292625740968e6d256a07ec0d180328153057c5748a6f16fa08ac01c81cb14b61fc4433896f11c622340d4818316662d340b881e3015209a416f8153009102a65be81cb0072087c05480c5038a128410140a996fa057c52d80870e0602a2134cb7d02be296c0e5803902e22d344b788e304d102a65cd8809015109a60d481cb0072080c25084a5172652d438d42038406131a0c1ca6f02be2ba452d81cb00721f8c0c187f11172219c5cd87e307da2df41158039101203540788b4d0ea60d7c4c583f706d1090e4058b7d101203c42fb824b010e383a0afc00916661f8c0e589c900722e6c5e287f1115e29bc0c1891f16fa090c0af820716ca09a42fb820d278d09a65cd8243178a002459987e30396272401c88090fe222bc0788a6f03062df4115815f040e247c0b18231010e04b431f415f80122ccc53781ab02bd090e0048b330fc6072c4e480390fe222bc0d4815f8056057a070c48301c1090636e80e0846b11ac070420d8b3a03820f7c5a301c107b62df84bc82c7176c0b141dd8bba058a0e3c5df02c507162f08162838712c40b141c1896a058a0dfc1c502c5067e0e181628323182c0b1417d8c1a058a0bdc61d02c504fe30d8162820f071c0b140f9837e058a06dc53d02c5031629c816280c717bc03140bd81b60a6a052c7e1020d02762f1813e81031f0c062407381021182031c4211bcd00763f182c280132e6c0318009003a185c1b08dd119a207141208196803b2e6c031880b0012064401c880901e2007443f8b7900e629bc5be8087046d01ce5cd8063101600240c8806516be2024078801d009a024c0bd803316ca01cc07040099736202c0b180090ad6058c5cd880b16fa2024078809d025a29bc5cd800916f2202c5be801d10fe00e495a409d82c600245af852f1736018c4058b7d0bc62024078801d009a024c01983c101c10026031845917362024078880b16fa0384285801d00122d942ce85e30bf218e448f892b009a4b3c0194063803a01345cd880901e22d345e28b7d0a12018c0b180a500122d942fc809c814b2d340268163041a2d7a031cb9b178a2df45a6801d10fe00e4031802f02f603e45af406380c602f40528460817b2d945e28b7d169a2e6c40480f1017a2bac5af40bd973620245e28b7d00c627a45a680f1003a21fc1218b5d23a902965a6801d009a12940b184a1178a2df403189e9173609a440480f110fe32948638a6f0bee2d74036c22b03b9) (ReplayFast.packedGroup 6 0x2ec13f8763173621843e385850b0e087c0f684ff0a0200c48cd809e809703bc02b8132806f03bc22f86b5273200b41d58166805b03bc22f86b5005a4e640cb402d8a66116422f800301de008c3dc86b5006e400c7818193023a27240e5818b04ba0984505808f1016009433f804b15220b4c01688ab008b011413f8066811f000c08e845f01de1ad401b90030316008c12e808f017202b406b837f05a5023e22c89050aa2000c22f80ef0d6a00dc8018f03011e07240c5802304ba1ee479e853301360394050837b05b21bac0988627101e16243fc80a30329028605580030879026e001845f01de1ad401b90030316008c12e82610176028404d834105a6065a050d0bb014208b49b882d309b9026e22c89050006047422f80ef0d6a00dc8018f03011e072404d8a0b1392072c0c587b91e7a270c05b85f7205a04bc0518f96816f14cc49181130c4d00de3dc853302b2015c01b40a98c2a03c2051c0a9016e079405140b79bca111c71e40a981c2079c6a184471a9d028e6a684471a81010e09880430099027e1d080f081072ba440580d481032d7c2f880390ad6463a03dc01f00222ad203ccb5d14de00342fb806c80eb472c3e3800301e204bc0c283dd043a08ac04f81a306be337437c8ce280e703c4394803a80d31f542e9404384fe010a025cb0715b1011e2998766805300140018bb907ba07ac5cd4013962604b459140058022202c061800501f2034c3188068800b004440580c31012001449d8a0b00261fec3fe88ab21b60be41c180288027202c061804708160be400940478736004e22e86a8800b0044009880b002a030c03a84a1000a1efc3de839b0e3652ec2048046800b004440580c3010201d42508013000a0194025840d0ff61f840988809024a436c01980790111012e3f08081024a004c5bc880b00ca20244be890f0022030c05482f9144601d425080b7002a000c0d483830b9617dc403875b0eba012c03d80a309a611748bf807280970044001812500262de44058065000a02dc04080a905be005406182f907061f844be890f0352172c2fb88070e66012c38780111012202c092801316f2019433f86cd03be020a04fcaed176e027c5d640a980ea1284008880b01861c643fd840a810300440928ab480eb00440928ab500ea004400980b70fc2202c032812516f2030c4be890f0b9e06a420784110f7a1fec38b40758022049455a812500262de400880b71016019412985f70fc225f448785cf035200a480980c300ea1ef434d87150eb603448db4075824a004c5bc8011016e202c03282530bee1f844be890f0b9e06a4014894f117225bc40f8971000a04c400180c31012288c20684291f32436c38a80330caa0224019813123b20204054807510e62ba2054d1470ea618d47364089996a2c4c5be826d0101020e59180cf2335012e3f0896f103e25c40988809024a00cc0718b3915da01d44ef8bb68053004c00a80050022202c06182f92026202409292a70e26201c21b84030f82012c02086310051012e25980bb00f607c40f986a7103500a60148eca800b00440098083016e049440580c3156a2024025893b16f201943f0896f125e25f447282750942005404480050fc225f448785cf03521d5433380a90d362d9c5908a230f82217c0799349047239ca05bc52f037102a63f0897d121e173c0d48630811324ec01984a100ca01040a686cd0392060c33d40838022202c061804b04ea004c0e0846080d32c8401187fd0465012e008880b0186032485d40138006004440580c310120494025801328de1f4433382750eaa01a4a5380b714ea116c02040698022030c02587e1156a00cc0348ae901e22df42f192f712ba07ec03fc12d1cd901a6008803305be030c025807f02e61f842f1806906be468203fc0110439004e0088013043a004c3e3880b0022030c02587e1024a2ad4001880900fe00cc041845901122edc04fc1b5174502261ee801281071f1c09887e1196a1cac1af811b08b20724980910880ff04c400880c30096049455a88090e5e09b402b807f0bc605ca03fc6570f8e1f840408971176e0664645404b81f2034c31886a48027015c092800310162df440481cd002204c455a80c316ca004c069804b086e1ff47cc8229047e178c29885f900f2436c250940904a6345469286931a0901e62f187e10262202409280f10c2a00ca025c0111016030c0928809156a2df45b2801301a6011e31886a8802707340d480f90fc2178c7c585f9121e24244be891f13d21164054820d0c71004600180110026011c20392ea808f011c00984510212004421a8210808f004c228808503e604244058d07022a047c0d240138212004403f804b086e10d40238083024a0024404801301f204fc03c407f824a0592025c1250012086c0848083024a0024404804703b2004e019803b02e61294078841d0fbe1f0c8ea4011808e00cc041872102120494004801305be0bac17780890636202c066809f009617dc07b807f035203e420e80110282308a03fc1090026022440582df05d60c6c17780cd013e012c07b80651012011c01980830cb21c8409280090f86037c03f861f0c42107408c84b9094a1b6c0b68ac281ef020c08481250012011c019805700fe03e406fc13f026d027e00982df05d60bbc044831b019a04240238083024a)) (q (ReplayFast.packedGroup 6 0x150c1158a8680af04b401d404b9792129c8d1404180821cac10e403b8076010609280388077015c10b40218cc60bc40104037838e036c0114031824a0572015c1a9040d001601b80270432142401d80010c5e049400283ed003e1f8c404851f00622d941068041046200ac2508ec10096247c1638e0f045617dc537821f04664754688856113d233bc22f912b0f9e01a2025c8e112b100ae01d8037024a00141f6801f004e0864000803116ca0104118820d0fc608940e385f70352383c42c891f12421e6c3cf89e9114e23fc0158563164e08d41118131235e1dea020c20d0a12016c0b485f90a622bfc3cd804d1c1e1284490827511fe04c411a8562806300dc01382190a1217b401d8001024a00141f6801f0fc601143e3810112ba010409d87810d9a046c0fd8733026200cc3e886610d823b0486d804d00620004760823109f20892020c125000a0fb400f80370fc608643e3803b0002009c073820d089e1c0a01dc125000a0fb400f80450fc600dc3178b7900ca25f4492802700762d345af8081049214ac121822723a900ee002812516f201141f6801f006e18bc032802710120724020804d007603ec3f18971114a25b4479896f11c609240f7870310b2063c14191d5099648ac8c781ff018217dc08884a10946181c2958913038a20bc0d481f900e10106092803b024a2de401b862f00ca009c00283ed003e1f8c0bf846080630fb400f87e312de238c0fb815680131f8c1c4820a800b0494405812f004e002402a8045024a00140148a5b039601044b7888d12fa21940258219043a06140378030808301540148005024a1f1c0208a6e8097202409280f100f22d32020c62f03a6202409287c715d203c40b8812106be08ac04680b4806f04940e8403186be1c1c0314009824a012c4058029000a2024092800915d203c40b88b7d02420d7c0ee4009901604940978029030a001410e802704320024019826d00de1f7c02687a70fd20d7c2138143111e451c47284cd077d00263ef804d101600a40028809024a01d2002c045024a00140048bc116660b24092801f16661f1c404804d0fbe202c06e85ed12de207c5f38509006204c408d86448063049400f8809101603745f3804d160e00cc2f6801183f61362004c04d006200dc0018001024a009c07381250012004420e87c7008a072c3ef8b9112fa243c1ee8ba3008212947328057901605ca020c125101604bc2a5806d035217dc10f403780620134081800100220494004841d03961f1c3ef8045101225f448789250432202c020803701cd01060008aa3196a084c0a984a503c500de00881250012107402281cb0fbe1f1c4be82191016243c4048037008212942988e65236607545494041839625f447281030462054c2ca81c923b613140ed84a11526031c112403780220494004841d008a072c3ef87c712fa249410c880b020604bc28482c7013a0102018c00300220494004841d0f8e01140e5804d0fbe015c405897d11ee0054404821903c200dc6098031177a446c5c883dd176e2ea40a380c5049627e2018c011024a00c400440378fbe004440581e1024a002420e87c7039625f447b8865006e099c0c24037802204940048bbd22360f745398ba921720314125803680af202c02281e1024a002420e824901f5001602a800514bd0156092804b9666011e0018244808b2024092807280870c940a4807d020e036c05d81c3038d010611892fc806f06a40e240359d9a05da018c3dd00d500be0928b5e8033041c0e34007824a00045af8a6f00722de400685f7173618441258b7d0fc207bc2384001817e0004019800703f6000c04b8019006a00040038077006607ec3668533005e013448d874f0d3626b43a38cd4805f00bc01a812507ba2ba2017c125000200cc00381fb01e2202402b81cb000200cc32c87210fbe00d40928ab504be274a00cc007000600040a2804d0066090455b8035155e43a408181af00322aca010c323099e1c6a003c0070032052c0bb80910b6200040c685330e9e3c0c0e58033101200bc3e9893b156a136402684d10aee19348be839b28de008409887e1134100b6404826d01a9001e05f8047000302fc8748001000e052c2d88129110e4e6406b40078002001c0a585b102524fa404a80d7160e460a003c14b000e202c02a40078002052c2d8888726a6203a000c02d005200b407780030a6600c409380010cc6008c34d823d05f24d4c12680bd050a4e640034001800600b4018812701de1ad4001802d00620564093818b025216c422c80ef0a6600dc34d81d726a609342c285870562000425d942109ee09fc07481c91c8a35840f38e54806f0134001802d0062049c0c585b108b203bc29984d10736310c0d293530b0a161c8e5821f03da2c946238aa5094a01bc6ca8d2d03ce3642018c0ef26d24014955845f026500b6077845f004600b401b8031106622f43794031805a116422f83ab00963c0c4e481cb006e03bc35a93530062254c5cd80af160e0b7c3e393c5008500c6016845908be0eac0258f03139241fc0e5803701de1ad49a98533141600c40568861049a16143b5821f0082436c0224031806e117c01683ab0096062c07786b5004600c413282d3067a0dfa018c4591416117c0258f03139241fc0e5815901de1ad49a985810046096c1448285000e) (ReplayFast.packedGroup 6 0x24a000400281768003001c22c81a70066202400680030de2002c004800f000e0014000847f026204944048025027a052c07680e7046a00440e5803e80230c1426080850246364c0fa8375091e066c6ab400f801a0152004c00d001e011c404812501e200340078003026200cc0928809002e24ec005801f04a20e243f187cb000e001411a826d0012052c0de86750a56040c39a93cd009a05cc0758060800700643e88007000a202400080030022004c026818700a61bd4166910c8027202c092800d003e001c01987c30dee1c84009812f041a032c0524013800a001c006823111990046092800d000e202401980010302003c0268011037e09440928005101200b491e892b12ba03b403f81728023003410d800e80070034003800100060604026803303960494006801f1012022a001c005101200cc40580030e4e27ac65a844904ea0834250814f0381000e0198125001a202c3e1815f000605cc1ee820d173e1f8c009400f800a20240928082801b052c092800500522d740e58007101200cc3e1800d002a003c02689eb0fbe1fc400887d10032116c26c869b03f6017c8da88491546056c086820d0d2221ec1e3805902a20bac0214019824a005e003800101cd004e4048bb7046e29ca008c12516ba00cc3e181cb0fbe25bc4048131014e03c2007c00516760036092800500522d740e58007101200cc3e180011276003c3e487d10262004c40580110b2a00343f080e712e2022411a853111f643aa006c7b5038206b40064011800a001c3da87d102621edc092802916ba072c40485530e9e045c5b380a90ffe1f84006400f800e00442a68007002208c43f085370f76202449d8125000a00a45ae81cb00661f0c000801310161da400d82f912e22d9ca37871b1dee1ccc00584a103c625840074013901204940148b5d0396005c0194011901204940148b5d0396001c01980110aa61d3c08b8013002f022c02640138d361932008c809024a00140148b5d0396001c019801108b61a6c3e0864d0cce04c405487e103820062008c0070b6a165440481250052072c01987c3009a1f7c0fe891f12ba04bc078812d0c7e07ec7368256801f004c8cd400d83820122003c0d901da001c10b800d0022001c3e380170dee072c007800500060f740c280f5009e1f8415488f302d500361318007805e0044003812514dd001e092801100462e6c0038b650a5a007400688f1178a021c520400d80221f140af800716ca14b4574800d0bee22e447e87530006008403540238f8a004400685f7000e2d945e28b7d010e15c200bc0110396003c02687df024a2d7400b8b5f000e2d9404c81a7009a0044092801714de2d745af8b7902be001c5b2852d15d200342fb81cb02de23f445c800300d600743a98021842a06ca00ec125045606c200bc12501f6069c008812516f201343ef800f003a14b4297880b002e0614073817304b2081a00bc011002d00760088017034e0494007804d0fbe00440e58b5d0572202c0184011800600a400880d90042086c4074011804203648d08021074203ec0118011004204ac00787c7074201ec3f1897d11ee49ac405815c80230084002801107ba013a008c80b001e008c3f18021074201ec3e3812b129e2574002801d0262004401980930cc20f745d68aed025a02c2008c02102560e8403d8010803b0e8403d87c70fc625c44a2896f000a05e432d81cf003a024c0538032803b2bb40598b0d00560072011c245004300840148125166500860928021178a0192010cb27085601ec5bc87e3001e25c400e88a5035239a416f80211736001422891d104420172010cae90042202c0d3402187da03640bb80d50009005e0878184801f069c0078026802b202c01a400f807618bc00792d30e4e00cc38f804d00820114010845d004614ec0078595006e00543b7872700661c7c0268041008a0e4401c814b02aa16342fb803d0cc645641278a57012600ec3178021002e1fac3f681ef123a2a1c5e4827528de06ac25082df0b16173201bc03b001e18bc6f140178cc611740e0803721b61c6c01180db01fa067c11287c1002e00543c587d70ed50116007803b0e5207bc611400f8e52003c0228c46801f010401d862f0e4e00cc38f804d0cc61dbc22e8021001e070486d80370046036c07e82250f8213f43fc80ff0fae0952007c76f0e4e00cc38f804d00820e4401c8093007a00ec02b8051179229e402588f1123e003a028c05700761fac02888a9115a249431f822b11e61c9c0198041012649ac54340518076015c02d8aff0e4e00cc38f804d008200841c880390126198c22e802300a22a1c626820522b210ac5d340518e4e00cc38f804d0082117401d802100c6008c02b805b15fe0e4401c80930fd614bc59885f700ce0b7c034810500a101a65468aa50a7600540a5946f02aa24742c9406787121fb41fd8b7b085206ac5468aa50a7600540a583bd214605543888a330b25018e01d805700b62bfc39380330e3e0134020839100720084049866308ba1c6c16f8b7b03562a343728e6914e5016e02b872700661c7c0268041072200e4049803b0cc61fac250871b05be016c4568b7b035617145a48a8680b71c9c01980570082024c01d87eb11ee249431c863f0b86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok46588 : (runProg 6 (evenMask 217) (s46588,get4 s46588 0) p46588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h60 h63 h64 h69 h82 h94 h96 h97 h98 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s46588 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3255,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z716 7),(R Z4726 u63 63),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1472,(R (R (R Z5678 u60 60) u100 100) u124 124),Z1472,Z1472⟩,⟨Z2423,(R Z7557 u82 82),Z2423,Z2423⟩⟩,⟨⟨Z291,Z3521,Z291,Z291⟩,⟨Z942,(R (R Z5010 u60 60) u124 124),Z942,Z942⟩,⟨(R Z1817 u97 97),Z5808,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2613⟩,⟨⟨Z436,Z3722,Z436,Z436⟩,⟨(R Z1074 u69 69),(R (R Z5266 u60 60) u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2030,Z6431,Z2030,Z2030⟩,Z2738⟩,⟨⟨(R u28 Z563 28),Z3876,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1233 u96 96),Z5403,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2232,Z6899,Z2232,Z2232⟩,(R Z2902 u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z758,Z4792,Z758,Z758⟩,⟨(R u62 (R u32 Z1516 32) 62),(R (R (R (R Z5707 u60 60) u63 63) u100 100) u124 124),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2446,Z7668,Z2446,Z2446⟩⟩,⟨⟨(R u7 Z315 7),Z3585,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z970,(R Z5053 u63 63),Z970,Z970⟩,⟨Z1871,(R Z5831 u63 63),Z1871,Z1871⟩,Z2640⟩,⟨⟨Z478,Z3760,Z478,Z478⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5309 u63 63),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2078 u100 100),Z6699,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u62 Z2777 62)⟩,⟨⟨(R Z595 u92 92),(R (R Z4042 u60 60) u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1288,(R (R (R Z5452 u60 60) u100 100) u124 124),Z1288,Z1288⟩,⟨Z2251,Z7077,Z2251,Z2251⟩,(R u57 Z2938 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3410,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z805 u96 96),Z4869,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R Z1604 u96 96),(R (R Z5748 u60 60) u124 124),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2485,Z7823,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z336 7),Z3642,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z986,(R (R (R Z5136 u60 60) u100 100) u124 124),Z986,Z986⟩,⟨Z1924,(R (R Z5860 u60 60) u124 124),Z1924,Z1924⟩,Z2660⟩,⟨⟨Z499,Z3799,Z499,Z499⟩,⟨(R u71 Z1163 71),(R (R (R Z5361 u60 60) u100 100) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,Z6786,Z2136,Z2136⟩,(R Z2849 u63 63)⟩,⟨⟨Z637,(R Z4322 u100 100),Z637,Z637⟩,⟨Z1358,(R (R Z5540 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2304,Z7233,Z2304,Z2304⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3454,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u65 Z854 65),(R Z4940 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u100 100),Z5780,(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R u98 (R Z1759 u97 97) 98) u100 100)⟩,(R u121 Z2535 121)⟩,⟨⟨(R u71 Z369 71),Z3672,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1032,Z5200,Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z6057,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2689⟩,⟨⟨Z540,Z3829,Z540,Z540⟩,⟨Z1198,(R Z5381 u63 63),Z1198,Z1198⟩,⟨Z2207,Z6877,Z2207,Z2207⟩,Z2869⟩,⟨⟨Z677,(R Z4619 u63 63),Z677,Z677⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5578,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R Z2347 u125 125),Z7456,(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 (R u126 Z3292 126) 128),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z723 7),(R Z4739 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1490,(R (R Z5686 u63 63) u100 100),Z1490,Z1490⟩,⟨Z2428,(R Z7563 u82 82),Z2428,Z2428⟩⟩,⟨⟨(R Z295 u69 69),Z3527,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z947,Z5022,Z947,Z947⟩,⟨Z1826,(R Z5813 u63 63),Z1826,Z1826⟩,Z2620⟩,⟨⟨Z453,Z3735,Z453,Z453⟩,⟨Z1078,(R (R Z5275 u60 60) u124 124),Z1078,Z1078⟩,⟨Z2044,Z6515,Z2044,Z2044⟩,Z2744⟩,⟨⟨Z573,Z3881,Z573,Z573⟩,⟨(R u57 Z1242 57),(R Z5407 u63 63),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2236,Z6928,Z2236,Z2236⟩,Z2910⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3357,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z773,(R (R Z4811 u60 60) u124 124),Z773,Z773⟩,⟨Z1553,Z5725,Z1553,Z1553⟩,⟨Z2451,Z7680,Z2451,Z2451⟩⟩,⟨⟨(R u71 Z320 71),Z3593,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z974,(R Z5061 u100 100),Z974,Z974⟩,⟨Z1893,(R (R (R Z5837 u60 60) u63 63) u124 124),Z1893,Z1893⟩,Z2645⟩,⟨⟨Z482,Z3775,Z482,Z482⟩,⟨(R u7 Z1132 7),(R Z5328 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2082 u100 100),Z6715,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u62 Z2786 62)⟩,⟨⟨Z599,Z4082,Z599,Z599⟩,⟨Z1313,(R (R Z5479 u60 60) u124 124),Z1313,Z1313⟩,⟨Z2260,Z7113,Z2260,Z2260⟩,(R u57 Z2943 57)⟩⟩,⟨⟨⟨Z141,Z3425,Z141,Z141⟩,⟨(R Z809 u96 96),(R (R Z4887 u60 60) u124 124),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u32 Z1614 32),Z5755,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u128 Z2490 128),Z7828,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u7 Z341 7),Z3649,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z990 28),(R Z5164 u63 63),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1949 u34 34),(R (R Z5866 u60 60) u124 124),(R Z1949 u34 34),(R Z1949 u34 34)⟩,Z2664⟩,⟨⟨Z515,Z3805,Z515,Z515⟩,⟨(R u71 Z1171 71),Z5369,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2161 u34 34),Z6824,(R Z2161 u34 34),(R Z2161 u34 34)⟩,Z2853⟩,⟨⟨(R Z646 u69 69),(R Z4474 u100 100),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1384,(R (R Z5549 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2316,Z7263,Z2316,Z2316⟩,Z3018⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3469,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z877,Z4947,Z877,Z877⟩,⟨Z1765,(R (R Z5784 u60 60) u124 124),Z1765,Z1765⟩,(R u121 Z2548 121)⟩,⟨⟨(R u1 Z389 1),Z3690,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1050,(R (R Z5206 u60 60) u124 124),Z1050,Z1050⟩,⟨(R u7 Z1997 7),Z6083,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2693⟩,⟨⟨Z545,Z3835,Z545,Z545⟩,⟨Z1205,Z5390,Z1205,Z1205⟩,⟨Z2213,Z6885,Z2213,Z2213⟩,Z2875⟩,⟨⟨Z683,Z4678,Z683,Z683⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5585 u63 63),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u62 Z2358 62),Z7479,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3317,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z739 71),Z4748,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5694 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2433,Z7598,Z2433,Z2433⟩⟩,⟨⟨(R u7 Z302 7),Z3534,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z954,(R (R Z5034 u60 60) u124 124),Z954,Z954⟩,⟨Z1836,Z5819,Z1836,Z1836⟩,Z2629⟩,⟨⟨Z460,Z3750,Z460,Z460⟩,⟨Z1089,Z5294,Z1089,Z1089⟩,⟨Z2053,Z6633,Z2053,Z2053⟩,Z2761⟩,⟨⟨Z579,Z3986,Z579,Z579⟩,⟨(R u121 Z1270 121),Z5412,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2240,Z7016,Z2240,Z2240⟩,(R u128 Z2921 128)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3375,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z780,(R Z4842 u100 100),Z780,Z780⟩,⟨Z1591,Z5734,Z1591,Z1591⟩,⟨Z2459,Z7702,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z328 71),Z3609,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z978 28),(R Z5076 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1899,(R (R Z5848 u60 60) u124 124),Z1899,Z1899⟩,Z2649⟩,⟨⟨Z486,Z3782,Z486,Z486⟩,⟨(R u7 Z1141 7),Z5336,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z6732,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 Z2792 62)⟩,⟨⟨Z621,(R (R Z4183 u60 60) u124 124),Z621,Z621⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R Z5501 u60 60) u124 124),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2272,Z7154,Z2272,Z2272⟩,(R u57 Z2947 57)⟩⟩,⟨⟨⟨Z164,Z3441,Z164,Z164⟩,⟨(R u1 Z817 1),(R Z4900 u63 63),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5766 u60 60) u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u128 Z2500 128),Z7843,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u71 Z361 71),Z3654,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1015,(R (R Z5185 u60 60) u124 124),Z1015,Z1015⟩,⟨(R u98 Z1963 98),(R Z5870 u63 63),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z2669⟩,⟨⟨Z520,Z3821,Z520,Z520⟩,⟨Z1177,Z5373,Z1177,Z1177⟩,⟨(R u98 Z2177 98),Z6852,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z2859⟩,⟨⟨(R Z651 u69 69),(R (R (R Z4506 u60 60) u100 100) u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1388 u92 92),Z5562,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2332,Z7303,Z2332,Z2332⟩,(R u121 Z3055 121)⟩⟩,⟨⟨⟨Z268,Z3498,Z268,Z268⟩,⟨Z884,(R Z4951 u63 63),Z884,Z884⟩,⟨Z1788,(R (R (R Z5788 u60 60) u63 63) u124 124),Z1788,Z1788⟩,Z2573⟩,⟨⟨(R u65 Z418 65),Z3708,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1056,(R Z5252 u100 100),Z1056,Z1056⟩,⟨(R u71 Z2013 71),Z6279,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z2713 u100 100) u124 124)⟩,⟨⟨(R u28 Z552 28),Z3841,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1220,Z5394,Z1220,Z1220⟩,⟨Z2220,Z6889,Z2220,Z2220⟩,Z2881⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4703 u60 60) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1455,(R Z5660 u100 100),Z1455,Z1455⟩,⟨(R u62 Z2365 62),(R Z7518 u82 82),(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R (R u62 Z3194 62) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z746 71),(R (R Z4766 u60 60) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u62 Z1509 62),(R Z5702 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2440,Z7614,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z308 7),Z3551,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z966,(R (R Z5045 u60 60) u124 124),Z966,Z966⟩,⟨(R Z1840 u34 34),Z5825,(R Z1840 u34 34),(R Z1840 u34 34)⟩,Z2635⟩,⟨⟨Z472,Z3756,Z472,Z472⟩,⟨Z1102,(R (R Z5301 u60 60) u124 124),Z1102,Z1102⟩,⟨Z2071,Z6675,Z2071,Z2071⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z587,Z4026,Z587,Z587⟩,⟨(R u121 Z1277 121),(R Z5416 u63 63),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2244,Z7038,Z2244,Z2244⟩,(R Z2927 u118 118)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3385,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z795,(R (R Z4857 u60 60) u124 124),Z795,Z795⟩,⟨Z1597,Z5740,Z1597,Z1597⟩,⟨(R Z2475 u64 64),Z7726,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z3615,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z982,Z5108,Z982,Z982⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z5855 u60 60) u124 124),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2656⟩,⟨⟨Z490,Z3789,Z490,Z490⟩,⟨(R u7 Z1148 7),(R Z5353 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2121 121),Z6749,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2838⟩,⟨⟨Z629,Z4274,Z629,Z629⟩,⟨(R u28 Z1347 28),(R (R (R Z5508 u60 60) u63 63) u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2291 u124 124),Z7168,(R Z2291 u124 124),(R Z2291 u124 124)⟩,(R u121 Z2957 121)⟩⟩,⟨⟨⟨Z184,Z3447,Z184,Z184⟩,⟨(R u1 Z827 1),(R (R Z4919 u60 60) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u98 Z1755 98),Z5775,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u57 Z2512 57),Z7851,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z365 71),Z3665,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R (R Z5192 u60 60) u63 63) u124 124),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u7 Z1984 7),Z6029,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2678⟩,⟨⟨Z526,Z3825,Z526,Z526⟩,⟨Z1194,Z5377,Z1194,Z1194⟩,⟨Z2196,Z6869,Z2196,Z2196⟩,Z2864⟩,⟨⟨Z657,(R Z4586 u63 63),Z657,Z657⟩,⟨(R Z1392 u92 92),Z5573,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7419,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨Z287,Z3505,Z287,Z287⟩,⟨Z921,(R (R Z4977 u60 60) u124 124),Z921,Z921⟩,⟨Z1808,Z5798,Z1808,Z1808⟩,(R Z2585 u34 34)⟩,⟨⟨(R u65 Z427 65),Z3715,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1067,Z5261,Z1067,Z1067⟩,⟨(R u71 Z2021 71),Z6335,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2722⟩,⟨⟨(R u28 Z556 28),Z3868,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1229 u96 96),Z5399,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2224,Z6895,Z2224,Z2224⟩,Z2890⟩,⟨⟨(R u7 Z707 7),(R Z4718 u63 63),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1464,(R Z5668 u100 100),Z1464,Z1464⟩,⟨Z2402,(R Z7549 u82 82),Z2402,Z2402⟩,(R u128 Z3245 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3256,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z719 7),(R (R (R Z4730 u60 60) u63 63) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1484,(R Z5680 u100 100),Z1484,Z1484⟩,⟨(R Z2425 u63 63),(R Z7558 u82 82),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z292,Z3522,Z292,Z292⟩,⟨Z943,Z5015,Z943,Z943⟩,⟨Z1823,(R (R Z5809 u60 60) u124 124),Z1823,Z1823⟩,Z2614⟩,⟨⟨Z440,Z3729,Z440,Z440⟩,⟨(R Z1075 u69 69),(R Z5267 u63 63),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2036,Z6435,Z2036,Z2036⟩,Z2740⟩,⟨⟨Z564,Z3877,Z564,Z564⟩,⟨(R Z1234 u96 96),Z5404,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2233,Z6900,Z2233,Z2233⟩,(R Z2903 u64 64)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3352,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u32 Z768 32),Z4793,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u62 Z1518 62),(R (R Z5715 u60 60) u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2448,Z7669,Z2448,Z2448⟩⟩,⟨⟨(R u7 Z316 7),Z3586,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z971,(R (R Z5054 u60 60) u124 124),Z971,Z971⟩,⟨Z1874,(R (R Z5833 u60 60) u124 124),Z1874,Z1874⟩,Z2642⟩,⟨⟨Z479,Z3761,Z479,Z479⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R Z5310 u60 60) u124 124),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R Z2079 u100 100),Z6703,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u62 Z2780 62)⟩,⟨⟨(R Z596 u92 92),(R Z4046 u63 63),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1290 28),(R (R Z5462 u60 60) u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2253,Z7078,Z2253,Z2253⟩,(R u57 Z2939 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3418,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z806,(R (R Z4874 u60 60) u124 124),Z806,Z806⟩,⟨Z1605,(R Z5749 u63 63),Z1605,Z1605⟩,⟨(R u128 Z2486 128),Z7825,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u7 Z338 7),Z3644,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z987 28),(R (R Z5146 u60 60) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1927,(R Z5861 u63 63),Z1927,Z1927⟩,Z2661⟩,⟨⟨Z500,Z3800,Z500,Z500⟩,⟨(R u71 Z1165 71),Z5363,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2157 u34 34),Z6788,(R Z2157 u34 34),(R Z2157 u34 34)⟩,(R Z2850 u63 63)⟩,⟨⟨Z638,Z4330,Z638,Z638⟩,⟨Z1359,Z5544,Z1359,Z1359⟩,⟨Z2306,Z7258,Z2306,Z2306⟩,(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3455,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u65 Z856 65),Z4942,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u100 100),(R (R Z5781 u60 60) u124 124),(R (R u98 (R Z1760 u97 97) 98) u100 100),(R (R u98 (R Z1760 u97 97) 98) u100 100)⟩,(R u121 Z2538 121)⟩,⟨⟨(R u71 Z370 71),Z3675,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1044,Z5201,Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z6059,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2690 u60 60)⟩,⟨⟨Z541,Z3830,Z541,Z541⟩,⟨(R u32 Z1200 32),Z5387,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2210,Z6878,Z2210,Z2210⟩,Z2872⟩,⟨⟨Z678,(R (R Z4642 u60 60) u124 124),Z678,Z678⟩,⟨(R u32 (R u28 Z1400 28) 32),(R (R Z5579 u60 60) u124 124),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u62 Z2351 62),Z7458,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u128 (R u126 Z3293 126) 128),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z725 7),Z4745,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5689 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2429,(R Z7564 u82 82),Z2429,Z2429⟩⟩,⟨⟨(R Z296 u69 69),Z3530,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z948,Z5025,Z948,Z948⟩,⟨Z1827,(R (R Z5814 u60 60) u124 124),Z1827,Z1827⟩,Z2621⟩,⟨⟨Z456,Z3737,Z456,Z456⟩,⟨Z1080,(R Z5276 u63 63),Z1080,Z1080⟩,⟨Z2047,Z6519,Z2047,Z2047⟩,Z2745⟩,⟨⟨Z574,(R Z3927 u100 100),Z574,Z574⟩,⟨(R u57 Z1248 57),Z5409,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2237,Z6939,Z2237,Z2237⟩,Z2911⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3359,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z774 32),Z4819,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 Z1554 32),(R (R Z5730 u60 60) u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2452,Z7681,Z2452,Z2452⟩⟩,⟨⟨(R u71 Z321 71),Z3594,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z975 28),Z5064,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1894,(R (R Z5841 u60 60) u124 124),Z1894,Z1894⟩,Z2646⟩,⟨⟨Z483,Z3776,Z483,Z483⟩,⟨(R u7 Z1135 7),Z5330,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z6716,Z2083,Z2083⟩,(R u62 Z2787 62)⟩,⟨⟨Z609,(R (R Z4114 u60 60) u124 124),Z609,Z609⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R Z5486 u60 60) u124 124),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2264,Z7124,Z2264,Z2264⟩,(R u57 Z2944 57)⟩⟩,⟨⟨⟨Z155,Z3427,Z155,Z155⟩,⟨(R Z810 u96 96),(R (R Z4892 u60 60) u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5757,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R u128 Z2497 128),Z7829,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u7 Z342 7),Z3651,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1002,(R (R Z5170 u60 60) u124 124),Z1002,Z1002⟩,⟨(R Z1950 u34 34),(R Z5867 u63 63),(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z2665⟩,⟨⟨Z517,Z3806,Z517,Z517⟩,⟨(R u71 Z1172 71),Z5370,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2162 u34 34),Z6835,(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z2854⟩,⟨⟨(R Z647 u69 69),(R Z4478 u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1385,(R Z5550 u63 63),Z1385,Z1385⟩,⟨Z2318,Z7292,Z2318,Z2318⟩,(R u57 Z3032 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3472,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z879,Z4948,Z879,Z879⟩,⟨Z1773,(R Z5785 u63 63),Z1773,Z1773⟩,(R u121 Z2551 121)⟩,⟨⟨(R u1 Z398 1),Z3691,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1051,(R Z5207 u63 63),Z1051,Z1051⟩,⟨(R u71 Z2007 71),Z6087,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2696⟩,⟨⟨Z546,Z3837,Z546,Z546⟩,⟨Z1209,Z5391,Z1209,Z1209⟩,⟨Z2216,Z6886,Z2216,Z2216⟩,Z2876⟩,⟨⟨Z689,Z4682,Z689,Z689⟩,⟨(R (R u28 Z1418 28) u60 60),(R (R (R Z5586 u60 60) u63 63) u124 124),(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨(R u62 Z2360 62),Z7484,(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3318,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z740 71),(R (R Z4749 u60 60) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1499 u125 125),(R Z5695 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2434,Z7600,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z304 7),Z3545,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z958,(R (R Z5040 u60 60) u124 124),Z958,Z958⟩,⟨Z1837,(R (R Z5821 u60 60) u124 124),Z1837,Z1837⟩,Z2632⟩,⟨⟨Z466,Z3752,Z466,Z466⟩,⟨Z1098,(R (R Z5296 u60 60) u124 124),Z1098,Z1098⟩,⟨Z2055,Z6639,Z2055,Z2055⟩,Z2764⟩,⟨⟨Z581,(R Z4002 u100 100),Z581,Z581⟩,⟨(R u121 Z1271 121),(R (R Z5413 u60 60) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,Z7020,Z2241,Z2241⟩,(R u128 Z2922 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3378,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z785,(R Z4846 u100 100),Z785,Z785⟩,⟨Z1592,(R (R Z5736 u60 60) u124 124),Z1592,Z1592⟩,⟨Z2461,Z7714,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z329 71),Z3610,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z979 28),(R (R Z5086 u60 60) u124 124),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1900,(R Z5849 u63 63),Z1900,Z1900⟩,Z2651⟩,⟨⟨Z487,Z3783,Z487,Z487⟩,⟨(R u7 Z1143 7),(R (R Z5338 u60 60) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),Z6733,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2825⟩,⟨⟨Z625,(R Z4187 u63 63),Z625,Z625⟩,⟨Z1341,(R (R Z5504 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2275,Z7156,Z2275,Z2275⟩,(R u57 Z2948 57)⟩⟩,⟨⟨⟨Z165,Z3443,Z165,Z165⟩,⟨(R u1 Z819 1),(R (R Z4901 u60 60) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1672 1),(R (R Z5772 u60 60) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2502 u110 110),Z7844,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u71 Z362 71),Z3656,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1017 u82 82) u92 92),(R (R Z5188 u60 60) u124 124),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R (R Z5871 u60 60) u63 63) u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2670⟩,⟨⟨Z522,Z3822,Z522,Z522⟩,⟨Z1182,Z5374,Z1182,Z1182⟩,⟨(R (R Z2185 u110 110) u122 122),Z6864,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z2860⟩,⟨⟨Z652,(R (R Z4510 u63 63) u100 100),Z652,Z652⟩,⟨(R Z1389 u92 92),(R (R Z5564 u60 60) u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2334,(R Z7317 u82 82),Z2334,Z2334⟩,(R u121 Z3056 121)⟩⟩,⟨⟨⟨Z269,Z3500,Z269,Z269⟩,⟨Z885,(R (R Z4964 u60 60) u124 124),Z885,Z885⟩,⟨Z1789,Z5792,Z1789,Z1789⟩,(R Z2581 u34 34)⟩,⟨⟨(R u65 Z421 65),Z3710,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1058,(R Z5253 u100 100),Z1058,Z1058⟩,⟨(R u71 Z2016 71),Z6305,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z2717 u100 100) u124 124)⟩,⟨⟨Z553,Z3854,Z553,Z553⟩,⟨Z1221,(R (R Z5395 u60 60) u124 124),Z1221,Z1221⟩,⟨Z2221,Z6890,Z2221,Z2221⟩,Z2884⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4706 u63 63),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1458,(R (R (R Z5661 u60 60) u100 100) u124 124),Z1458,Z1458⟩,⟨(R u62 Z2367 62),(R Z7520 u82 82),(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3326,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z748 71),(R (R Z4782 u60 60) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u62 Z1510 62),(R (R (R Z5703 u60 60) u100 100) u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2441,Z7618,Z2441,Z2441⟩⟩,⟨⟨(R u7 Z309 7),Z3566,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z967,(R Z5046 u63 63),Z967,Z967⟩,⟨(R Z1842 u34 34),(R (R Z5826 u60 60) u124 124),(R Z1842 u34 34),(R Z1842 u34 34)⟩,Z2636⟩,⟨⟨Z473,Z3757,Z473,Z473⟩,⟨Z1105,(R (R Z5305 u60 60) u124 124),Z1105,Z1105⟩,⟨Z2072,Z6683,Z2072,Z2072⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z590,Z4030,Z590,Z590⟩,⟨(R u121 Z1279 121),(R (R (R Z5417 u60 60) u63 63) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2246,Z7061,Z2246,Z2246⟩,(R u57 Z2933 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3386,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z797,Z4862,Z797,Z797⟩,⟨Z1598,(R (R Z5741 u60 60) u124 124),Z1598,Z1598⟩,⟨(R Z2477 u64 64),Z7727,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3616,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z983,(R (R Z5113 u60 60) u124 124),Z983,Z983⟩,⟨(R (R Z1920 u69 69) u97 97),Z5857,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2657⟩,⟨⟨Z491,Z3793,Z491,Z491⟩,⟨(R u7 Z1149 7),(R Z5355 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),Z6755,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z2846 u63 63)⟩,⟨⟨Z631,Z4282,Z631,Z631⟩,⟨(R u28 Z1348 28),(R Z5522 u100 100),(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7171,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,(R u121 Z2961 121)⟩⟩,⟨⟨⟨Z188,Z3449,Z188,Z188⟩,⟨(R u65 Z849 65),Z4921,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1756 98),Z5776,(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R u57 Z2518 57)⟩,⟨⟨(R u71 Z366 71),Z3666,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1021 u92 92),Z5194,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1986 7),Z6031,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2679⟩,⟨⟨Z529,Z3826,Z529,Z529⟩,⟨Z1195,Z5378,Z1195,Z1195⟩,⟨Z2198,Z6874,Z2198,Z2198⟩,Z2865⟩,⟨⟨Z663,Z4594,Z663,Z663⟩,⟨Z1393,Z5574,Z1393,Z1393⟩,⟨(R (R Z2344 u110 110) u125 125),Z7429,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R u121 Z3060 121)⟩⟩,⟨⟨⟨Z288,Z3506,Z288,Z288⟩,⟨Z938,(R Z4995 u100 100),Z938,Z938⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z5800 u60 60) u124 124),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R Z2586 u34 34)⟩,⟨⟨(R u65 Z428 65),Z3716,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1070 u69 69),Z5262,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2022 71),Z6343,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2729⟩,⟨⟨(R u28 Z558 28),Z3873,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1230 u96 96),Z5400,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2226,Z6896,Z2226,Z2226⟩,Z2897⟩,⟨⟨(R u7 Z710 7),(R (R Z4721 u60 60) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1469,(R (R (R Z5670 u60 60) u100 100) u124 124),Z1469,Z1469⟩,⟨Z2406,(R Z7551 u82 82),Z2406,Z2406⟩,(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3257,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z720 7),(R (R (R Z4731 u60 60) u63 63) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1485,(R Z5682 u100 100),Z1485,Z1485⟩,⟨(R Z2426 u63 63),(R Z7559 u82 82),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z293,Z3524,Z293,Z293⟩,⟨Z944,Z5017,Z944,Z944⟩,⟨Z1824,(R Z5810 u63 63),Z1824,Z1824⟩,Z2616⟩,⟨⟨Z450,Z3732,Z450,Z450⟩,⟨Z1076,Z5273,Z1076,Z1076⟩,⟨Z2041,Z6437,Z2041,Z2041⟩,Z2741⟩,⟨⟨(R u28 Z565 28),Z3878,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1235,Z5405,Z1235,Z1235⟩,⟨Z2234,Z6925,Z2234,Z2234⟩,(R Z2904 u64 64)⟩⟩,⟨⟨⟨Z35,Z3353,Z35,Z35⟩,⟨Z769,(R (R Z4797 u60 60) u124 124),Z769,Z769⟩,⟨(R u62 Z1519 62),(R Z5716 u63 63),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2449,Z7678,Z2449,Z2449⟩⟩,⟨⟨(R u7 Z317 7),Z3589,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z972 28),(R (R (R Z5056 u60 60) u63 63) u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1879,(R Z5834 u63 63),Z1879,Z1879⟩,Z2643⟩,⟨⟨Z480,Z3762,Z480,Z480⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z5312 u60 60) u63 63) u124 124),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨Z2080,Z6705,Z2080,Z2080⟩,(R u62 Z2781 62)⟩,⟨⟨(R Z597 u92 92),Z4058,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1299 28),Z5466,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2255,Z7079,Z2255,Z2255⟩,(R u57 Z2940 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3422,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z807 u96 96),Z4878,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R (R Z5750 u60 60) u124 124),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2487,Z7826,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z339 7),Z3645,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z988 28),(R (R Z5155 u60 60) u124 124),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z1945 u34 34),(R (R (R Z5862 u60 60) u63 63) u124 124),(R Z1945 u34 34),(R Z1945 u34 34)⟩,Z2662⟩,⟨⟨Z503,Z3801,Z503,Z503⟩,⟨(R u71 Z1167 71),Z5365,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2159,Z6789,Z2159,Z2159⟩,(R Z2851 u63 63)⟩,⟨⟨Z641,(R (R Z4362 u60 60) u124 124),Z641,Z641⟩,⟨Z1378,Z5546,Z1378,Z1378⟩,⟨Z2310,Z7260,Z2310,Z2310⟩,(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3456,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z859 u82 82),Z4945,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u100 100),(R Z5782 u63 63),(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R u98 (R Z1761 u97 97) 98) u100 100)⟩,(R u121 Z2542 121)⟩,⟨⟨Z386,Z3677,Z386,Z386⟩,⟨Z1046,Z5204,Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z6075,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2691 u60 60)⟩,⟨⟨Z543,Z3831,Z543,Z543⟩,⟨Z1201,(R (R Z5388 u60 60) u124 124),Z1201,Z1201⟩,⟨Z2211,Z6879,Z2211,Z2211⟩,Z2873⟩,⟨⟨Z679,(R (R Z4666 u60 60) u124 124),Z679,Z679⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5582 u60 60) u124 124),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u62 Z2354 62),Z7469,(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u62 Z3181 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u128 (R u126 Z3304 126) 128),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z733 71),Z4746,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5690 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2431,(R Z7566 u82 82),Z2431,Z2431⟩⟩,⟨⟨(R Z297 u69 69),Z3531,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z950,(R (R Z5027 u60 60) u124 124),Z950,Z950⟩,⟨Z1828,(R Z5815 u63 63),Z1828,Z1828⟩,Z2623⟩,⟨⟨Z457,Z3738,Z457,Z457⟩,⟨Z1082,(R (R Z5283 u60 60) u124 124),Z1082,Z1082⟩,⟨Z2049,Z6527,Z2049,Z2049⟩,Z2757⟩,⟨⟨Z576,Z3974,Z576,Z576⟩,⟨(R u121 Z1265 121),(R (R Z5410 u60 60) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2238,Z6941,Z2238,Z2238⟩,(R u128 Z2913 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3372,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z777 32),(R (R Z4824 u60 60) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1579 u63 63),(R Z5731 u63 63),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2453,Z7686,Z2453,Z2453⟩⟩,⟨⟨(R u71 Z322 71),Z3595,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z976,Z5066,Z976,Z976⟩,⟨Z1895,(R Z5842 u63 63),Z1895,Z1895⟩,Z2647⟩,⟨⟨Z484,Z3778,Z484,Z484⟩,⟨(R u7 Z1137 7),Z5333,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),Z6725,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 Z2789 62)⟩,⟨⟨Z615,Z4150,Z615,Z615⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5492 u60 60) u124 124),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R Z2267 u60 60),Z7140,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u57 Z2945 57)⟩⟩,⟨⟨⟨Z162,Z3428,Z162,Z162⟩,⟨Z811,(R (R Z4896 u60 60) u124 124),Z811,Z811⟩,⟨(R u32 (R u28 Z1618 28) 32),(R (R Z5759 u60 60) u124 124),(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2498,Z7832,Z2498,Z2498⟩⟩,⟨⟨(R u7 Z343 7),Z3652,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1003,(R (R Z5176 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u98 Z1951 98),(R (R (R Z5868 u60 60) u63 63) u124 124),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2666⟩,⟨⟨Z518,Z3808,Z518,Z518⟩,⟨(R u71 Z1174 71),(R (R Z5371 u60 60) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u98 Z2164 98),Z6849,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z2855⟩,⟨⟨(R Z649 u69 69),(R Z4486 u100 100),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1386,Z5554,Z1386,Z1386⟩,⟨Z2319,Z7300,Z2319,Z2319⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨Z247,Z3489,Z247,Z247⟩,⟨Z882,Z4949,Z882,Z882⟩,⟨Z1779,(R (R Z5786 u60 60) u124 124),Z1779,Z1779⟩,(R Z2556 u97 97)⟩,⟨⟨Z410,Z3696,Z410,Z410⟩,⟨Z1053,(R (R Z5220 u60 60) u124 124),Z1053,Z1053⟩,⟨(R u71 Z2010 71),Z6151,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2699⟩,⟨⟨(R u28 Z549 28),Z3839,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1212,Z5392,Z1212,Z1212⟩,⟨Z2217,(R Z6887 u82 82),Z2217,Z2217⟩,Z2877⟩,⟨⟨(R Z699 u94 94),(R (R Z4686 u60 60) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1447,(R Z5653 u100 100),Z1447,Z1447⟩,⟨(R u62 Z2362 62),(R Z7507 u82 82),(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3319,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z742 71),Z4754,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R (R (R Z5696 u60 60) u100 100) u124 124),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2438,Z7601,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z305 7),Z3546,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z961,Z5042,Z961,Z961⟩,⟨Z1838,(R Z5822 u63 63),Z1838,Z1838⟩,Z2633⟩,⟨⟨Z467,Z3754,Z467,Z467⟩,⟨Z1100,Z5299,Z1100,Z1100⟩,⟨Z2058,Z6641,Z2058,Z2058⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z583,Z4010,Z583,Z583⟩,⟨(R u121 Z1274 121),(R Z5414 u63 63),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,Z7023,Z2242,Z2242⟩,Z2923⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3382,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z788,(R (R (R Z4847 u60 60) u100 100) u124 124),Z788,Z788⟩,⟨Z1594,(R Z5737 u63 63),Z1594,Z1594⟩,⟨Z2463,Z7717,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z330 71),Z3611,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z980,(R Z5087 u63 63),Z980,Z980⟩,⟨Z1905,(R (R Z5850 u60 60) u124 124),Z1905,Z1905⟩,Z2652⟩,⟨⟨Z488,Z3784,Z488,Z488⟩,⟨(R u7 Z1145 7),(R Z5339 u63 63),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z6744,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2826⟩,⟨⟨Z626,(R (R Z4246 u60 60) u124 124),Z626,Z626⟩,⟨(R u28 Z1342 28),(R Z5505 u63 63),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2281,Z7163,Z2281,Z2281⟩,(R u121 Z2955 121)⟩⟩,⟨⟨⟨Z166,Z3445,Z166,Z166⟩,⟨(R u1 Z823 1),(R (R (R Z4903 u60 60) u63 63) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1674 1),(R Z5773 u63 63),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,Z7845,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z363 71),Z3661,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1018 u82 82) u92 92),(R Z5189 u63 63),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨Z1977,(R (R (R Z5872 u60 60) u63 63) u124 124),Z1977,Z1977⟩,Z2672⟩,⟨⟨Z523,Z3823,Z523,Z523⟩,⟨(R u32 Z1184 32),Z5375,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2189,Z6865,Z2189,Z2189⟩,Z2862⟩,⟨⟨Z653,(R (R Z4546 u60 60) u124 124),Z653,Z653⟩,⟨(R Z1390 u92 92),(R (R Z5570 u60 60) u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2336,Z7366,Z2336,Z2336⟩,(R u121 Z3057 121)⟩⟩,⟨⟨⟨Z270,Z3501,Z270,Z270⟩,⟨Z887,(R Z4967 u100 100),Z887,Z887⟩,⟨Z1790,(R (R Z5794 u60 60) u124 124),Z1790,Z1790⟩,Z2582⟩,⟨⟨(R u65 Z422 65),Z3712,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1060,(R Z5255 u100 100),Z1060,Z1060⟩,⟨(R u71 Z2018 71),Z6307,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z2718 u100 100) u124 124)⟩,⟨⟨(R u28 Z554 28),Z3861,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1224,(R Z5396 u63 63),Z1224,Z1224⟩,⟨Z2222,Z6892,Z2222,Z2222⟩,Z2885⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4710,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1459,(R Z5665 u100 100),Z1459,Z1459⟩,⟨(R u62 Z2368 62),(R Z7535 u82 82),(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z749 71),(R Z4787 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u62 (R u32 Z1513 32) 62),(R (R Z5704 u63 63) u100 100),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨Z2443,Z7623,Z2443,Z2443⟩⟩,⟨⟨(R u7 Z312 7),Z3568,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z968,(R (R Z5049 u60 60) u124 124),Z968,Z968⟩,⟨Z1843,Z5829,Z1843,Z1843⟩,Z2637⟩,⟨⟨Z476,Z3758,Z476,Z476⟩,⟨(R (R Z1123 u82 82) u94 94),Z5307,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2076,Z6691,Z2076,Z2076⟩,(R Z2771 u125 125)⟩,⟨⟨(R Z593 u92 92),Z4038,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u121 Z1280 121),Z5424,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2247,Z7063,Z2247,Z2247⟩,(R u57 Z2935 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3388,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z799,Z4864,Z799,Z799⟩,⟨(R Z1600 u96 96),(R (R Z5745 u60 60) u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2478 u64 64),Z7777,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨Z334,Z3619,Z334,Z334⟩,⟨(R u28 Z984 28),(R Z5134 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z5858 u60 60) u124 124),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2658⟩,⟨⟨Z492,Z3794,Z492,Z492⟩,⟨(R u71 Z1158 71),(R Z5357 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z6760,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z2847 u63 63)⟩,⟨⟨Z632,(R (R Z4306 u60 60) u124 124),Z632,Z632⟩,⟨(R u28 Z1349 28),(R Z5528 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7172,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,(R u121 Z2962 121)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3451,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u65 Z851 65),(R (R Z4935 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1757 98),(R (R Z5777 u60 60) u124 124),(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R u57 Z2521 57)⟩,⟨⟨(R u71 Z367 71),Z3670,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1022 u82 82) u92 92),(R Z5196 u100 100),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R u7 Z1987 7),Z6043,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2682⟩,⟨⟨Z535,Z3827,Z535,Z535⟩,⟨(R u32 Z1196 32),Z5379,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2200,Z6875,Z2200,Z2200⟩,Z2866⟩,⟨⟨Z675,Z4602,Z675,Z675⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R Z5575 u60 60) u124 124),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7441,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,(R Z3069 u124 124)⟩⟩,⟨⟨⟨Z289,Z3517,Z289,Z289⟩,⟨Z940,(R (R (R Z5000 u60 60) u100 100) u124 124),Z940,Z940⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z5805 u60 60) u124 124),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u98 Z2589 98)⟩,⟨⟨(R u65 Z430 65),Z3718,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1072 u69 69),Z5264,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2023 71),(R Z6387 u82 82),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2731⟩,⟨⟨(R u28 Z560 28),Z3874,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1231,(R (R Z5401 u60 60) u124 124),Z1231,Z1231⟩,⟨Z2228,Z6897,Z2228,Z2228⟩,(R Z2899 u64 64)⟩,⟨⟨(R u7 Z713 7),(R (R Z4722 u60 60) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1470,(R Z5673 u100 100),Z1470,Z1470⟩,⟨Z2408,(R Z7552 u82 82),Z2408,Z2408⟩,(R u128 Z3247 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3263 u125 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z722 7),Z4735,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1487,(R (R (R Z5685 u60 60) u100 100) u124 124),Z1487,Z1487⟩,⟨(R Z2427 u63 63),(R Z7561 u82 82),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R Z294 u69 69),Z3525,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z945,(R (R Z5019 u60 60) u124 124),Z945,Z945⟩,⟨Z1825,(R (R Z5812 u60 60) u124 124),Z1825,Z1825⟩,Z2619⟩,⟨⟨Z452,Z3733,Z452,Z452⟩,⟨Z1077,Z5274,Z1077,Z1077⟩,⟨Z2042,Z6513,Z2042,Z2042⟩,Z2743⟩,⟨⟨(R u28 Z566 28),Z3879,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u57 Z1239 57),(R (R Z5406 u60 60) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2235,Z6927,Z2235,Z2235⟩,(R u128 Z2909 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3355,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z770 32),(R Z4798 u63 63),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u62 Z1520 62),(R (R Z5723 u60 60) u124 124),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2450,Z7679,Z2450,Z2450⟩⟩,⟨⟨(R u71 Z319 71),Z3591,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z973,Z5057,Z973,Z973⟩,⟨Z1885,(R (R Z5835 u60 60) u124 124),Z1885,Z1885⟩,Z2644⟩,⟨⟨Z481,Z3763,Z481,Z481⟩,⟨Z1129,(R (R Z5325 u60 60) u124 124),Z1129,Z1129⟩,⟨(R Z2081 u100 100),Z6713,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u62 Z2783 62)⟩,⟨⟨(R Z598 u92 92),(R Z4074 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1302 28),(R (R Z5471 u60 60) u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2257,Z7081,Z2257,Z2257⟩,(R u57 Z2942 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3424,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z808 u96 96),(R (R Z4881 u60 60) u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R (R (R Z5752 u60 60) u63 63) u124 124),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2489,Z7827,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z340 7),Z3647,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z989,(R (R Z5163 u60 60) u124 124),Z989,Z989⟩,⟨Z1948,(R (R Z5864 u60 60) u124 124),Z1948,Z1948⟩,Z2663⟩,⟨⟨Z514,Z3803,Z514,Z514⟩,⟨(R u71 Z1169 71),Z5366,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2160 u34 34),Z6809,(R Z2160 u34 34),(R Z2160 u34 34)⟩,Z2852⟩,⟨⟨Z644,(R (R Z4414 u60 60) u124 124),Z644,Z644⟩,⟨Z1379,Z5548,Z1379,Z1379⟩,⟨Z2313,Z7261,Z2313,Z2313⟩,(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3458,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z875,Z4946,Z875,Z875⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z5783,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,(R u121 Z2544 121)⟩,⟨⟨Z387,Z3689,Z387,Z387⟩,⟨Z1049,Z5205,Z1049,Z1049⟩,⟨(R u7 Z1996 7),Z6081,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2692 u60 60)⟩,⟨⟨Z544,Z3833,Z544,Z544⟩,⟨(R u32 Z1202 32),(R Z5389 u63 63),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2212,Z6884,Z2212,Z2212⟩,Z2874⟩,⟨⟨Z680,Z4674,Z680,Z680⟩,⟨(R u32 (R u28 Z1406 28) 32),(R (R Z5584 u60 60) u124 124),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u62 Z2356 62),Z7470,(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R u62 Z3182 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 (R (R Z3315 u96 96) u124 124) 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z736 71),Z4747,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5691 u60 60) u100 100) u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2432,Z7573,Z2432,Z2432⟩⟩,⟨⟨(R Z298 u69 69),Z3533,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z952,Z5031,Z952,Z952⟩,⟨Z1835,(R (R (R Z5816 u60 60) u63 63) u124 124),Z1835,Z1835⟩,Z2626⟩,⟨⟨Z459,Z3739,Z459,Z459⟩,⟨Z1083,(R (R Z5290 u60 60) u124 124),Z1083,Z1083⟩,⟨Z2052,Z6587,Z2052,Z2052⟩,Z2758⟩,⟨⟨Z577,Z3979,Z577,Z577⟩,⟨(R u121 Z1268 121),(R Z5411 u63 63),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,Z6942,Z2239,Z2239⟩,Z2914⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3373,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u32 Z778 32),(R Z4840 u100 100),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1590,Z5732,Z1590,Z1590⟩,⟨Z2454,Z7687,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z327 71),Z3596,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z977,(R (R Z5071 u60 60) u124 124),Z977,Z977⟩,⟨Z1897,(R (R Z5845 u60 60) u124 124),Z1897,Z1897⟩,Z2648⟩,⟨⟨Z485,Z3780,Z485,Z485⟩,⟨(R u7 Z1139 7),Z5334,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z6731,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 Z2790 62)⟩,⟨⟨Z620,(R (R Z4182 u60 60) u124 124),Z620,Z620⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R Z5497 u60 60) u124 124),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2269,Z7141,Z2269,Z2269⟩,(R u57 Z2946 57)⟩⟩,⟨⟨⟨Z163,Z3430,Z163,Z163⟩,⟨(R u1 Z814 1),(R (R Z4899 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5764,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u128 Z2499 128),Z7834,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u7 Z344 7),Z3653,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1006,(R (R Z5181 u60 60) u124 124),Z1006,Z1006⟩,⟨(R u98 Z1957 98),(R (R Z5869 u60 60) u124 124),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2667⟩,⟨⟨Z519,Z3818,Z519,Z519⟩,⟨(R u71 Z1175 71),(R Z5372 u63 63),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u98 Z2171 98),Z6851,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z2858⟩,⟨⟨(R Z650 u69 69),(R Z4494 u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1387,(R (R Z5557 u60 60) u124 124),Z1387,Z1387⟩,⟨Z2320,Z7302,Z2320,Z2320⟩,(R u57 Z3034 57)⟩⟩,⟨⟨⟨Z267,Z3495,Z267,Z267⟩,⟨Z883,(R (R Z4950 u60 60) u124 124),Z883,Z883⟩,⟨Z1787,(R Z5787 u63 63),Z1787,Z1787⟩,Z2560⟩,⟨⟨(R u65 Z415 65),Z3707,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1054,(R (R Z5233 u60 60) u124 124),Z1054,Z1054⟩,⟨(R u71 Z2012 71),Z6213,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2705⟩,⟨⟨Z551,Z3840,Z551,Z551⟩,⟨Z1215,Z5393,Z1215,Z1215⟩,⟨Z2219,Z6888,Z2219,Z2219⟩,Z2878⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4702 u60 60) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1450,(R Z5656 u100 100),Z1450,Z1450⟩,⟨(R u62 Z2364 62),(R Z7508 u82 82),(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z745 71),(R Z4756 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u62 Z1507 62),(R (R (R Z5700 u60 60) u100 100) u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2439,Z7603,Z2439,Z2439⟩⟩,⟨⟨(R u7 Z306 7),Z3550,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z964,Z5044,Z964,Z964⟩,⟨(R Z1839 u34 34),Z5823,(R Z1839 u34 34),(R Z1839 u34 34)⟩,Z2634⟩,⟨⟨Z470,Z3755,Z470,Z470⟩,⟨Z1101,Z5300,Z1101,Z1101⟩,⟨Z2059,Z6673,Z2059,Z2059⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z585,Z4014,Z585,Z585⟩,⟨(R u121 Z1276 121),(R (R Z5415 u60 60) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,Z7032,Z2243,Z2243⟩,(R u128 Z2924 128)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3384,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z791,(R (R Z4848 u63 63) u100 100),Z791,Z791⟩,⟨Z1595,Z5739,Z1595,Z1595⟩,⟨Z2472,Z7723,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z331 71),Z3613,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z981 28),(R (R Z5100 u60 60) u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1911,(R (R (R Z5852 u60 60) u63 63) u124 124),Z1911,Z1911⟩,Z2655⟩,⟨⟨Z489,Z3787,Z489,Z489⟩,⟨(R u7 Z1146 7),(R Z5352 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z6746,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2831⟩,⟨⟨Z628,(R Z4266 u100 100),Z628,Z628⟩,⟨(R u28 Z1346 28),(R (R Z5506 u60 60) u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7167,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,(R u121 Z2956 121)⟩⟩,⟨⟨⟨Z181,Z3446,Z181,Z181⟩,⟨(R u1 Z825 1),Z4907,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1675 1),Z5774,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2509 57),Z7846,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z364 71),Z3663,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1019 u82 82),(R (R Z5190 u60 60) u124 124),(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨(R u7 Z1981 7),Z6015,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2676⟩,⟨⟨Z525,Z3824,Z525,Z525⟩,⟨(R u32 Z1193 32),Z5376,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2194,Z6867,Z2194,Z2194⟩,Z2863⟩,⟨⟨Z654,(R (R Z4582 u60 60) u124 124),Z654,Z654⟩,⟨(R Z1391 u92 92),Z5572,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2339,(R Z7407 u82 82),Z2339,Z2339⟩,(R u121 Z3058 121)⟩⟩,⟨⟨⟨Z286,Z3503,Z286,Z286⟩,⟨Z917,Z4969,Z917,Z917⟩,⟨Z1791,(R Z5795 u63 63),Z1791,Z1791⟩,(R Z2584 u34 34)⟩,⟨⟨(R u65 Z424 65),Z3713,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1064,(R (R (R Z5256 u60 60) u100 100) u124 124),Z1064,Z1064⟩,⟨(R u71 Z2019 71),Z6331,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2719⟩,⟨⟨Z555,Z3866,Z555,Z555⟩,⟨Z1227,Z5397,Z1227,Z1227⟩,⟨Z2223,Z6894,Z2223,Z2223⟩,Z2888⟩,⟨⟨Z705,(R (R Z4714 u60 60) u124 124),Z705,Z705⟩,⟨Z1461,(R Z5666 u100 100),Z1461,Z1461⟩,⟨Z2401,(R Z7548 u82 82),Z2401,Z2401⟩,(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3335,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z751 71),Z4789,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R (R (R Z5705 u60 60) u100 100) u124 124),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2444,Z7624,Z2444,Z2444⟩⟩,⟨⟨(R u7 Z314 7),Z3570,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z969,(R (R Z5052 u60 60) u124 124),Z969,Z969⟩,⟨(R Z1844 u34 34),(R (R Z5830 u60 60) u124 124),(R Z1844 u34 34),(R Z1844 u34 34)⟩,Z2638⟩,⟨⟨Z477,Z3759,Z477,Z477⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R Z5308 u60 60) u124 124),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R Z2077 u100 100),Z6695,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u62 Z2774 62)⟩,⟨⟨Z594,(R (R Z4041 u60 60) u124 124),Z594,Z594⟩,⟨Z1282,(R (R Z5429 u60 60) u124 124),Z1282,Z1282⟩,⟨Z2249,Z7075,Z2249,Z2249⟩,(R u57 Z2936 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3390,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z802,(R (R Z4866 u60 60) u124 124),Z802,Z802⟩,⟨(R Z1603 u96 96),Z5747,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2480 u64 64),Z7778,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z3620,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z985 28),(R Z5135 u100 100),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z5859 u63 63),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2659⟩,⟨⟨Z493,Z3795,Z493,Z493⟩,⟨(R u71 Z1161 71),(R Z5359 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2131 u97 97),Z6764,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z2848⟩,⟨⟨Z635,(R Z4310 u63 63),Z635,Z635⟩,⟨Z1352,(R (R (R Z5530 u60 60) u100 100) u124 124),Z1352,Z1352⟩,⟨Z2295,Z7198,Z2295,Z2295⟩,(R u121 Z2963 121)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3452,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u65 Z853 65),Z4938,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1758 98),(R Z5778 u63 63),(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u57 Z2522 57)⟩,⟨⟨(R u71 Z368 71),Z3671,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1023,Z5197,Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z6047 u82 82),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2685⟩,⟨⟨Z538,Z3828,Z538,Z538⟩,⟨(R u32 Z1197 32),(R (R Z5380 u60 60) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2206,Z6876,Z2206,Z2206⟩,Z2868⟩,⟨⟨Z676,(R (R Z4614 u60 60) u124 124),Z676,Z676⟩,⟨(R u28 Z1396 28),(R Z5576 u63 63),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7454,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨⟨Z290,Z3519,Z290,Z290⟩,⟨Z941,(R (R Z5001 u63 63) u100 100),Z941,Z941⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z5806 u63 63),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R (R (R Z2608 u82 82) u118 118) u122 122)⟩,⟨⟨(R u65 Z431 65),Z3719,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1073 u69 69),Z5265,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2024,(R Z6395 u82 82),Z2024,Z2024⟩,Z2735⟩,⟨⟨(R u28 Z562 28),Z3875,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1232 u96 96),(R Z5402 u63 63),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2230,Z6898,Z2230,Z2230⟩,(R Z2900 u64 64)⟩,⟨⟨(R u7 Z714 7),(R (R Z4723 u60 60) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1471,(R Z5676 u100 100),Z1471,Z1471⟩,⟨Z2412,(R Z7553 u82 82),Z2412,Z2412⟩,Z3254⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p46588 ok46588)
