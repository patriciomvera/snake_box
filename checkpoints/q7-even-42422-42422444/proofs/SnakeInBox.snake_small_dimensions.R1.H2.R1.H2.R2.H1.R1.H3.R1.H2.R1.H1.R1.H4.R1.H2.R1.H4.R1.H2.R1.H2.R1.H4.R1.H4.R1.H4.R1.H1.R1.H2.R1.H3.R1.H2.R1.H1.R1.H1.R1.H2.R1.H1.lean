import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s35642 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 90117) (lf 90117)) (node (lf 123705863938201) (lf 1008892084880736284) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027736546106338197510) (lf 123157516910646) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1859683) (lf 1130491477735243802) (lf 1859683) (lf 1859683))) (node (node (lf 1400971) (lf 3408241) (lf 1400971) (lf 1400971)) (node (lf 3288670245) (lf 8855446047466539712540) (lf 3288670245) (lf 3288670245)) (node (lf 5436465227) (lf 117661971955796) (lf 5436465227) (lf 5436465227)) (node (lf 7584194637) (lf 1130522266477199422) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013707411) (lf 136348770959400) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 1026938369496236072) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9002984002601856041108) (lf 8855464088253328293964) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147495) (lf 8191020978444014092300) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 1008889885857480728) (lf 1269787) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 8855464070661142249516) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584816600607743361050) (lf 123153758896224) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3416479) (lf 7969849208440028119066) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3195211) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 9150395794262824747036) (lf 15235063971) (lf 15235063971)) (node (lf 1712327) (lf 8265105215404137693238) (lf 1712327) (lf 1712327)) (node (lf 13134604257418382180388) (lf 1130496975696117792) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 7527046286980976582794) (lf 3506553) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1417261) (lf 94566456066088) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 14362329174) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 1130525566220091472) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 12214951990) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388627) (lf 131948912394280) (lf 12282388627) (lf 12282388627)) (node (lf 14967038163) (lf 1117009263874228308) (lf 14967038163) (lf 14967038163)) (node (lf 8121147481) (lf 7453250294686092181516) (lf 8121147481) (lf 8121147481))) (node (node (lf 86871821664394) (lf 810731502924365848) (lf 86871821664394) (lf 86871821664394)) (node (lf 96114251522628260181950494) (lf 1116991671687921716) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832803997) (lf 138002668888144) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 7969741127546529169444) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436579) (lf 117658213859356) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979623499) (lf 868410) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781927) (lf 1130525563267301412) (lf 16577781927) (lf 16577781927))) (node (node (lf 1433759) (lf 9328607239) (lf 1433759) (lf 1433759)) (node (lf 103915728511117) (lf 6040272936) (lf 103915728511117) (lf 103915728511117)) (node (lf 132505178579089) (lf 131956697071716) (lf 132505178579089) (lf 132505178579089)) (node (lf 974947) (lf 7010456377123196321800) (lf 974947) (lf 974947))) (node (node (lf 7822230220957683957892) (lf 15301959780) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 11543199788) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 8412724221582542372950) (lf 66526426865689) (lf 66526426865689)) (node (lf 761917) (lf 6272613642368306118676) (lf 761917) (lf 761917))) (node (node (lf 8117414157133615939724) (lf 10201579544) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13624729795) (lf 7896161325630509187124) (lf 13624729795) (lf 13624729795)) (node (lf 123710025162959) (lf 1130525561388253192) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293473) (lf 7969849215037097885734) (lf 3293473) (lf 3293473)))) (node (node (node (lf 22541666230281) (lf 3539297) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120685952419553286) (lf 9150503880653881835548) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 136347495645242) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040049) (lf 1130517867088445482) (lf 2040049) (lf 2040049))) (node (node (lf 10805715085) (lf 10470121500) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 112156226453544) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 954875278302806092) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 1071953477464621064) (lf 2056403) (lf 2056403))) (node (node (lf 2214797333) (lf 1008923973604081750) (lf 2214797333) (lf 2214797333)) (node (lf 8120623145) (lf 8265060173910305767468) (lf 8120623145) (lf 8120623145)) (node (lf 14564368537) (lf 1080987063388209242) (lf 14564368537) (lf 14564368537)) (node (lf 1720444884832141374) (lf 6125039693076896153626) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 14966579355) (lf 9150593950447406153752) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289283) (lf 1008905281033994292) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944728738600517712) (lf 1130507969470382092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391789) (lf 1071978768916791344) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548871) (lf 3244351) (lf 548871) (lf 548871)) (node (lf 1008894837821505688) (lf 6641602571436743295004) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14430036163) (lf 131953610063926) (lf 14430036163) (lf 14430036163)) (node (lf 15504023779) (lf 1130500273828397082) (lf 15504023779) (lf 15504023779))) (node (node (lf 80999653353768227677749252) (lf 3506545) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 9150666010240467468316) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 126458065109076) (lf 6375989323) (lf 6375989323)) (node (lf 7315497005) (lf 1130512371275055172) (lf 7315497005) (lf 7315497005))) (node (node (lf 1728659) (lf 11543863340) (lf 1728659) (lf 1728659)) (node (lf 131953275027628) (lf 7114276904) (lf 131953275027628) (lf 131953275027628)) (node (lf 52232775721043) (lf 1080976068272013388) (lf 52232775721043) (lf 52232775721043)) (node (lf 8523800663) (lf 6272586616372495335436) (lf 8523800663) (lf 8523800663))) (node (node (lf 50029725442067) (lf 1116976278524985368) (lf 50029725442067) (lf 50029725442067)) (node (lf 4094124061) (lf 1080958476085968940) (lf 4094124061) (lf 4094124061)) (node (lf 6241869901) (lf 1080989262411546724) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 7969903251635556663322) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3178833) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 819740900128636956) (lf 12013887651) (lf 12013887651)) (node (lf 14564335813) (lf 1116992771199811638) (lf 14564335813) (lf 14564335813)) (node (lf 15369543845) (lf 1130514567882424352) (lf 15369543845) (lf 15369543845))) (node (node (lf 253959) (lf 3391869) (lf 253959) (lf 253959)) (node (lf 59926672416811) (lf 963869282075574312) (lf 59926672416811) (lf 59926672416811)) (node (lf 12396644407632502292496) (lf 868442) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1657386792527724592) (lf 5460866824533992112136) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 99516339658901) (lf 1026920779927552054) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187605) (lf 810742494819418156) (lf 3557187605) (lf 3557187605)) (node (lf 16577716439) (lf 9150593983432754987092) (lf 16577716439) (lf 16577716439)) (node (lf 17249018073) (lf 1071953477733056524) (lf 17249018073) (lf 17249018073))) (node (node (lf 15944730714125) (lf 954846689523875864) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819218590) (lf 12080332852) (lf 12819218590) (lf 12819218590)) (node (lf 53332690034775) (lf 1130484879457419272) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 7010555471708161441828) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221568645) (lf 3473755) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 126454307012636) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385855918090) (lf 112156226453562) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805726941383) (lf 1130507971215212582) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187857) (lf 10200743943) (lf 1187857) (lf 1187857)) (node (lf 8707655931444491223180) (lf 14227767336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 131956831289446) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 6125057697579801018376) (lf 811091) (lf 811091))) (node (node (lf 12282224793) (lf 16644137080) (lf 12282224793) (lf 12282224793)) (node (lf 65425170161703) (lf 1116987273641410604) (lf 65425170161703) (lf 65425170161703)) (node (lf 136903762043093) (lf 1026938371241181270) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056413) (lf 7010510426915794632724) (lf 2056413) (lf 2056413))) (node (node (lf 2214846491) (lf 7896161310237346398232) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 8855392017465150701620) (lf 15235375299) (lf 15235375299)) (node (lf 123160269340830) (lf 666609718919331852) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162407) (lf 8191147095726255112234) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061028098481635332) (lf 3457381) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 127005875364007) (lf 8412670146501176623132) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082885) (lf 1117018059967332410) (lf 114912724082885) (lf 114912724082885)) (node (lf 59930564976683) (lf 1130507971886301232) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 11879456905) (lf 1116978478823964700) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 1080976068271767592) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 963882477557563468) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 5682263784414951669772) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233353) (lf 131950724382826) (lf 48930482233353) (lf 48930482233353)) (node (lf 8120606745) (lf 9150503889449974857772) (lf 8120606745) (lf 8120606745)) (node (lf 136904298930329) (lf 125352782102618) (lf 136904298930329) (lf 136904298930329)) (node (lf 17249018081) (lf 6272631660065350516762) (lf 17249018081) (lf 17249018081))) (node (node (lf 1318945) (lf 1026904286380720152) (lf 1318945) (lf 1318945)) (node (lf 15369609413) (lf 1080962874132480052) (lf 15369609413) (lf 15369609413)) (node (lf 123710025179297) (lf 1130517865075179532) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211569) (lf 8191291221909447508030) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 9150359765465805717532) (lf 1335331) (lf 1335331)) (node (lf 15503909063) (lf 918834385582129206) (lf 15503909063) (lf 15503909063)) (node (lf 15504007331) (lf 1130514567479771162) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552868493) (lf 3473779) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884478223274941366282) (lf 954857684640038952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 14228111444) (lf 14966989007) (lf 14966989007)) (node (lf 15906676909) (lf 1130514570432561222) (lf 15906676909) (lf 15906676909))) (node (node (lf 15944596496403) (lf 98965375107124) (lf 15944596496403) (lf 15944596496403)) (node (lf 1466419) (lf 1117015860944044072) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 963886874530332756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 6125039685380314759180) (lf 16712130791) (lf 16712130791))) (node (node (lf 85231410240267290920763402) (lf 7822194189957278826520) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685058221) (lf 1080958477025542188) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 1117019159479009382) (lf 6510321693) (lf 6510321693)) (node (lf 3260681) (lf 7969741125347505913888) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 1409359877) (lf 1409359877)) (node (lf 29140078370853) (lf 918820090991296540) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564237449) (lf 9150611981338590085174) (lf 14564237449) (lf 14564237449)) (node (lf 65427854647335) (lf 1130494776941264932) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 81605370723245044590002182) (lf 3506557) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 1116991671687872552) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448525) (lf 125359358771296) (lf 14027448525) (lf 14027448525)) (node (lf 132507191877809) (lf 6272523563778688778248) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117110136316053) (lf 9328869434) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025196665124454420) (lf 8264952087519248678956) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348821) (lf 1117009263874359380) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007723) (lf 8191327223218675843084) (lf 1007723) (lf 1007723))) (node (node (lf 85837127663780156267462668) (lf 117657945423896) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5033730115) (lf 12080463924) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701911) (lf 1130494775062216712) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277083) (lf 7969786163542802956324) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074183301) (lf 3244383) (lf 11074183301) (lf 11074183301)) (node (lf 1026919682161262724) (lf 10470015004) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 927853687049044106) (lf 117653784674362) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175128805) (lf 1130522264866586662) (lf 16175128805) (lf 16175128805))) (node (node (lf 5435957261) (lf 954846693215076376) (lf 5435957261) (lf 5435957261)) (node (lf 1433647) (lf 15301640232) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 16643981418) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 6494001586253917896712) (lf 2023669) (lf 2023669))) (node (node (lf 14429905043) (lf 112159515033676) (lf 14429905043) (lf 14429905043)) (node (lf 12819292327) (lf 11543461932) (lf 12819292327) (lf 12819292327)) (node (lf 123709622509721) (lf 1117010363385987158) (lf 123709622509721) (lf 123709622509721)) (node (lf 2105533) (lf 7969849205141493235732) (lf 2105533) (lf 2105533))) (node (node (lf 6375596059) (lf 9150539907251877609496) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 963869283418030132) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 720652914447876108) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 7969903260431649685546) (lf 3326247) (lf 3326247)))) (node (node (node (lf 83572548509828) (lf 3424615) (lf 83572548509828) (lf 83572548509828)) (node (lf 126456052433063) (lf 9150539909450900865052) (lf 126456052433063) (lf 126456052433063)) (node (lf 121509793800333) (lf 13690945612) (lf 121509793800333) (lf 121509793800333)) (node (lf 13355992207901063725098) (lf 1130517867491098672) (lf 13355992207901063725098) (lf 13355992207901063725098))) (node (node (lf 14027202705) (lf 9328607272) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 116554273030184) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726246480931749908) (lf 1080976068271882316) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958549) (lf 6272559594774731063308) (lf 958549) (lf 958549))) (node (node (lf 10268876937) (lf 6346382606463792283672) (lf 10268876937) (lf 10268876937)) (node (lf 34638710399019) (lf 8855392013067104190508) (lf 34638710399019) (lf 34638710399019)) (node (lf 51133398212635) (lf 131949851967578) (lf 51133398212635) (lf 51133398212635)) (node (lf 3187075) (lf 7010528444612839030810) (lf 3187075) (lf 3187075))) (node (node (lf 53328528777233) (lf 83571340296216) (lf 53328528777233) (lf 53328528777233)) (node (lf 15369543813) (lf 12214288438) (lf 15369543813) (lf 15369543813)) (node (lf 141302345441441) (lf 1130491477332590612) (lf 141302345441441) (lf 141302345441441)) (node (lf 3424565) (lf 7969930296323065118788) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 3422904355) (lf 810733700873879580) (lf 3422904355) (lf 3422904355)) (node (lf 14564253893) (lf 954863182601158710) (lf 14564253893) (lf 14564253893)) (node (lf 13134604257418382426180) (lf 1130525562596212762) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 112711552966797) (lf 3408249) (lf 112711552966797) (lf 112711552966797)) (node (lf 783720904639398026) (lf 1026915279751708712) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 126458199326806) (lf 16040714443) (lf 16040714443)) (node (lf 1080995317645164718) (lf 1130517869235929162) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46732801187861) (lf 98965375369268) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282405043) (lf 1117018059967332392) (lf 12282405043) (lf 12282405043)) (node (lf 14967054551) (lf 9150548947436481200212) (lf 14967054551) (lf 14967054551)) (node (lf 16577781943) (lf 7010501415318493364236) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590957989897410068490) (lf 774702707247513624) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 12080070708) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305045) (lf 138000521404464) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 7969849211738563002400) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 2483134469) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 85769020981276) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1712265) (lf 737338) (lf 1712265) (lf 1712265)) (node (lf 15504007335) (lf 1130511269615927332) (lf 15504007335) (lf 15504007335))) (node (node (lf 1695889) (lf 3408255) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 1116992771199516712) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206733) (lf 136354475212896) (lf 15101206733) (lf 15101206733)) (node (lf 16174948529) (lf 5903624711100845686792) (lf 16174948529) (lf 16174948529))) (node (node (lf 6641530511650192507012) (lf 14228217940) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098981675319574676) (lf 7822239236948668891180) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287348761) (lf 117654858448982) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007677) (lf 7010456383720266088468) (lf 1007677) (lf 1007677))) (node (node (lf 103914654638221) (lf 126454038577176) (lf 103914654638221) (lf 103914654638221)) (node (lf 13356277955) (lf 7822338320538517733428) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451415) (lf 1130512367248523272) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522845) (lf 1071975469576552484) (lf 3522845) (lf 3522845)))) (node (node (node (lf 73735) (lf 3408225) (lf 73735) (lf 73735)) (node (lf 56628540153895) (lf 8412634117704157593628) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 125351037190202) (lf 1679437) (lf 1679437)) (node (lf 1974503) (lf 1130507971483648042) (lf 1974503) (lf 1974503))) (node (node (lf 3288604689) (lf 85771235426332) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 16643981352) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 16644030584) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 6494019600652427411464) (lf 2023651) (lf 2023651))) (node (node (lf 117659959230610) (lf 116557561413716) (lf 117659959230610) (lf 117659959230610)) (node (lf 3691421737) (lf 11543593004) (lf 3691421737) (lf 3691421737)) (node (lf 15101272277) (lf 1117010363788755030) (lf 15101272277) (lf 15101272277)) (node (lf 1810621) (lf 7969903248337021779988) (lf 1810621) (lf 1810621))) (node (node (lf 12819112095) (lf 9150548914451132366872) (lf 12819112095) (lf 12819112095)) (node (lf 11953940561512599404548) (lf 98963160776756) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 53332689952801) (lf 1130496974353940492) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260715) (lf 8191210149419573297200) (lf 3260715) (lf 3260715)))) (node (node (node (lf 352267) (lf 3441003) (lf 352267) (lf 352267)) (node (lf 22542605918217) (lf 1116978477548650524) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132620) (lf 13691076684) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742821) (lf 1130511271360757822) (lf 7315742821) (lf 7315742821))) (node (node (lf 3422773267) (lf 112159514787880) (lf 3422773267) (lf 3422773267)) (node (lf 62125695672361) (lf 1080980466318344232) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510599237781) (lf 9150593979034708475980) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007253) (lf 7305577262904345001996) (lf 2007253) (lf 2007253))) (node (node (lf 14563877001) (lf 774702701744554008) (lf 14563877001) (lf 14563877001)) (node (lf 34638576050203) (lf 9150548925446248644652) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 1026943868799320160) (lf 50033349713947) (lf 50033349713947)) (node (lf 3285391) (lf 7010555466210603302938) (lf 3285391) (lf 3285391))) (node (node (lf 88521357631641) (lf 10469310492) (lf 88521357631641) (lf 88521357631641)) (node (lf 125908377182341) (lf 112162400469046) (lf 125908377182341) (lf 125908377182341)) (node (lf 9445746397716005191840) (lf 1130511268542185492) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178809) (lf 1071975472529342544) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 1026906483658653724) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736550504384708614) (lf 125356540198966) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6913040483) (lf 1130493676758532122) (lf 6913040483) (lf 6913040483))) (node (node (lf 1663115) (lf 3441009) (lf 1663115) (lf 1663115)) (node (lf 26940786647049) (lf 9150593952646429409308) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 14227816532) (lf 5436465223) (lf 5436465223)) (node (lf 7584194605) (lf 999903578733396030) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161191059) (lf 810742500255236140) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795094032) (lf 1117010363385823272) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9003002017000365523092) (lf 9150611993433217990732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147479) (lf 1071938084570038284) (lf 8121147479) (lf 8121147479))) (node (node (lf 32437673631771) (lf 1035911484024356888) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548349) (lf 9150611975841031946284) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 9150666047623862812768) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 8191210137324945391642) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3260747) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 100066027552796) (lf 11476983971) (lf 11476983971)) (node (lf 14027382921) (lf 1008906378532306998) (lf 14027382921) (lf 14027382921)) (node (lf 15369789637) (lf 1130500274231050272) (lf 15369789637) (lf 15369789637))) (node (node (lf 7527046286980775231620) (lf 3187075) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131685) (lf 12080021544) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 15033172058) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 138004682899536) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117108525670547) (lf 918834388870463542) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 136347495776296) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 8412724220483030745172) (lf 14430134471) (lf 14430134471)) (node (lf 1693419988264583256) (lf 7969759128750899150860) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1286173) (lf 9150395792063801491480) (lf 1286173) (lf 1286173)) (node (lf 105015575691422) (lf 112162266251316) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832738461) (lf 138003608412254) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 7010528450110397169700) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 10469720092) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979639883) (lf 16107044922) (lf 58829979639883) (lf 58829979639883)) (node (lf 15503777959) (lf 138004682539044) (lf 15503777959) (lf 15503777959))) (node (node (lf 1695903) (lf 1138695) (lf 1695903) (lf 1695903)) (node (lf 103915460010125) (lf 136347495383080) (lf 103915460010125) (lf 103915460010125)) (node (lf 16175079633) (lf 136354743648356) (lf 16175079633) (lf 16175079633)) (node (lf 974931) (lf 7969687068957837836296) (lf 974931) (lf 974931))) (node (node (lf 7822230220957885309060) (lf 1138794) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228309031) (lf 918828887084318764) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769369) (lf 8486511197877514797142) (lf 66526963769369) (lf 66526963769369)) (node (lf 14020074998952721350716) (lf 7010483405318030360596) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 8117414155484147122316) (lf 918817893981454360) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161600707) (lf 954862083089530932) (lf 14161600707) (lf 14161600707)) (node (lf 123710025162911) (lf 138004682309640) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195173) (lf 1071978768245702694) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79790579942186610048679940) (lf 3375461) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952352403462) (lf 918820094346887196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551710733) (lf 8456454202) (lf 59928551710733) (lf 59928551710733)) (node (lf 136355549855972) (lf 1130522265135022122) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 11879456909) (lf 954848892238331932) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 1008918473160097832) (lf 12819243183) (lf 12819243183)) (node (lf 48933972369477) (lf 8855392030659290234956) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056371) (lf 7969849198544423469064) (lf 2056371) (lf 2056371))) (node (node (lf 1677893641) (lf 1117010364661170262) (lf 1677893641) (lf 1677893641)) (node (lf 8120623129) (lf 8412634126500250615852) (lf 8120623129) (lf 8120623129)) (node (lf 136903762026649) (lf 1117015860944044122) (lf 136903762026649) (lf 136903762026649)) (node (lf 14093884496544902398014) (lf 6272613645666841002010) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1564831) (lf 1008889887871205400) (lf 1564831) (lf 1564831)) (node (lf 125907840311491) (lf 1026919678201331764) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944728738600517664) (lf 1130511268005314572) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3457325) (lf 7969903271426765963326) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286731) (lf 3277119) (lf 286731) (lf 286731)) (node (lf 1008894837821505680) (lf 94568469331996) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15503777987) (lf 136351656640566) (lf 15503777987) (lf 15503777987)) (node (lf 15369789635) (lf 1130507970409906202) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000833945388945089052676) (lf 3359091) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831877675) (lf 1116978477951549468) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 14227947604) (lf 6375989319) (lf 6375989319)) (node (lf 16175177933) (lf 1130517868833275972) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013756563) (lf 94567328989228) (lf 12013756563) (lf 12013756563)) (node (lf 1080961229026328720) (lf 136347495645224) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232775721031) (lf 1117004865827848268) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800631) (lf 7010456379322219577356) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738724379) (lf 6641602569237720039448) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074925) (lf 1116987273641803820) (lf 4094074925) (lf 4094074925)) (node (lf 6241869853) (lf 1117018059967381604) (lf 6241869853) (lf 6241869853)) (node (lf 3178761) (lf 8191327230915257237530) (lf 3178761) (lf 3178761)))) (node (node (node (lf 873787397950750852) (lf 3211601) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15235113123) (lf 8264961085922410414108) (lf 15235113123) (lf 15235113123)) (node (lf 1712325) (lf 8412724203990356328502) (lf 1712325) (lf 1712325)) (node (lf 9003074083391570215076) (lf 1130517866417356832) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 385055) (lf 3416479) (lf 385055) (lf 385055)) (node (lf 33538124898341) (lf 98962086723624) (lf 33538124898341) (lf 33538124898341)) (node (lf 12396716465226540220432) (lf 16107044954) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175194349) (lf 5682227753418909384712) (lf 16175194349) (lf 16175194349))) (node (node (lf 117108525703317) (lf 1116992772475125814) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074917) (lf 98967589650476) (lf 4094074917) (lf 4094074917)) (node (lf 16577650887) (lf 1035944469642133588) (lf 16577650887) (lf 16577650887)) (node (lf 1153058410315284696) (lf 7453340366678639755276) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 51129237069837) (lf 83568923983896) (lf 51129237069837) (lf 51129237069837)) (node (lf 105015575691422) (lf 123157382692916) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690034767) (lf 1130488177992351752) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293455) (lf 7231916400593078714404) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (node (lf 810742502000967812) (lf 10469851164) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99740291233317385788735498) (lf 1117004865827602490) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805726941351) (lf 1130512369261789222) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1140957193) (lf 10200743947) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 14362001448) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 136354877866086) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 6272631650169745866760) (lf 811059) (lf 811059))) (node (node (lf 14429708441) (lf 1138814) (lf 14429708441) (lf 14429708441)) (node (lf 11437512784544503578662) (lf 112161729380396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441764505) (lf 1035945569153761366) (lf 119311441764505) (lf 119311441764505)) (node (lf 2056381) (lf 7969759133148945661972) (lf 2056381) (lf 2056381))) (node (node (lf 4228128799) (lf 954846689926742040) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 9150539922645040398388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123160269275294) (lf 1130484879725854732) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211559) (lf 1071953479746322474) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740061028098951421958) (lf 3506533) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 100067236438178) (lf 8486457122796149047324) (lf 100067236438178) (lf 100067236438178)) (node (lf 114912724082829) (lf 125352782102586) (lf 114912724082829) (lf 114912724082829)) (node (lf 58830516477995) (lf 1130512369932877872) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14026940553) (lf 85771236130844) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 1117004865827602472) (lf 16040452267) (lf 16040452267)) (node (lf 51132995510293) (lf 9150548943038434689100) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056518695862450) (lf 5903624713299868942348) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972959257) (lf 136348770959466) (lf 5972959257) (lf 5972959257)) (node (lf 8120508441) (lf 954857685043019820) (lf 8120508441) (lf 8120508441)) (node (lf 16711884953) (lf 126452293746778) (lf 16711884953) (lf 16711884953)) (node (lf 17248952545) (lf 6493992588950267789338) (lf 17248952545) (lf 17248952545))) (node (node (lf 18144022470681) (lf 9150620972045170425880) (lf 18144022470681) (lf 18144022470681)) (node (lf 13758931077) (lf 1116991671688314932) (lf 13758931077) (lf 13758931077)) (node (lf 123710025113761) (lf 1130525561656688652) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244337) (lf 8191327250706466537534) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548899) (lf 3178821) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 98966515908636) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 8265060179407863906358) (lf 127008023044291) (lf 127008023044291)) (node (lf 1035953273856082082) (lf 1130517866014703642) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 95118293049477) (lf 3539315) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884532267570048622602) (lf 963864884028997672) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 14362034262) (lf 16040730831) (lf 16040730831)) (node (lf 15906480301) (lf 1130517868967493702) (lf 15906480301) (lf 15906480301))) (node (node (lf 29139004497941) (lf 12080734260) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 123153758814248) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856315822162) (lf 8265105231896812109908) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16712130775) (lf 6272613637970259607564) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590831888008332066826) (lf 774702704831594520) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058205) (lf 1116987274044571692) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 1117019159881777254) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 7969786161343779700768) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 55528357437477) (lf 954848888547131420) (lf 55528357437477) (lf 55528357437477)) (node (lf 1613961) (lf 13690830906) (lf 1613961) (lf 1613961)) (node (lf 1612353544697692230) (lf 1130496975964553252) (lf 1612353544697692230) (lf 1612353544697692230))) (node (node (lf 1187979) (lf 3539325) (lf 1187979) (lf 1187979)) (node (lf 90673421238059478307651620) (lf 98964502642728) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123709085573325) (lf 126458870415456) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175177937) (lf 6493884492663606050824) (lf 16175177937) (lf 16175177937))) (node (node (lf 99516339626117) (lf 9329000506) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 9150395803058917769260) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882133) (lf 9150666041026793046100) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007707) (lf 6051225691885624573972) (lf 1007707) (lf 1007707))) (node (node (lf 85837127663781805736230924) (lf 10201284632) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5570601027) (lf 131953475846196) (lf 5570601027) (lf 5570601027)) (node (lf 53332690001951) (lf 1130496974085505032) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391773) (lf 8191147092427720228900) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3277151) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682631049348) (lf 7822338307344378200092) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 113263389532298) (lf 1008923970718318650) (lf 113263389532298) (lf 113263389532298)) (node (lf 16711999717) (lf 1130525563401519142) (lf 16711999717) (lf 16711999717))) (node (node (lf 2214731785) (lf 1008889888743620632) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 15435874344) (lf 3288719403) (lf 3288719403)) (node (lf 6107586579) (lf 1032298) (lf 6107586579) (lf 6107586579)) (node (lf 2056437) (lf 7010510420318724866056) (lf 2056437) (lf 2056437))) (node (node (lf 14429905055) (lf 1080976070084001868) (lf 14429905055) (lf 14429905055)) (node (lf 16577454263) (lf 123156845821996) (lf 16577454263) (lf 16577454263)) (node (lf 16711885015) (lf 117656200757334) (lf 16711885015) (lf 16711885015)) (node (lf 2007229) (lf 7969876226739257507860) (lf 2007229) (lf 2007229))) (node (node (lf 6375858207) (lf 954846692342661144) (lf 6375858207) (lf 6375858207)) (node (lf 46734412128261) (lf 963869284760207412) (lf 46734412128261) (lf 46734412128261)) (node (lf 53332690051161) (lf 1130491476795719692) (lf 53332690051161) (lf 53332690051161)) (node (lf 3162411) (lf 1071978768514138154) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1138699) (lf 3457383) (lf 1138699) (lf 1138699)) (node (lf 1035927981531652258) (lf 954848891365916700) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8707854109071898132676) (lf 123158993305676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 109412288167125515646877738) (lf 999895882152001584) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7674638256168252833928) (lf 327687) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8781505959783715651750) (lf 1008922871206674472) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400518164) (lf 1117004865827717196) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958517) (lf 6493920523659648335884) (lf 958517) (lf 958517))) (node (node (lf 14563877013) (lf 702645108646051864) (lf 14563877013) (lf 14563877013)) (node (lf 33539064487979) (lf 9150539918246993887276) (lf 33539064487979) (lf 33539064487979)) (node (lf 52232909905995) (lf 136347898544218) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195139) (lf 7453250302382673575962) (lf 3195139) (lf 3195139))) (node (node (lf 10625473221738958618640) (lf 1116976278928293912) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125908377247941) (lf 918834384642457654) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345375905) (lf 1130493676355878932) (lf 141302345375905) (lf 141302345375905)) (node (lf 3473717) (lf 1071978770258968644) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 8264952078723155656732) (lf 11208532131) (lf 11208532131)) (node (lf 1630405) (lf 8265096208204882935862) (lf 1630405) (lf 1630405)) (node (lf 13134604257418382426148) (lf 138004682457114) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 6346382602072256233604) (lf 3424633) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95669055742090) (lf 94565113888808) (lf 95669055742090) (lf 95669055742090)) (node (lf 14966972615) (lf 14362165334) (lf 14966972615) (lf 14966972615)) (node (lf 131957436039342) (lf 1130522267282505802) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 86321931657363) (lf 1008905281906409524) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170915) (lf 125352782102568) (lf 12148170915) (lf 12148170915)) (node (lf 14564384967) (lf 1008922871206723668) (lf 14564384967) (lf 14564384967)) (node (lf 16577650871) (lf 7453223273088327909388) (lf 16577650871) (lf 16577650871))) (node (node (lf 711654513434574986) (lf 810731499703140376) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823216705583) (lf 954862082686664756) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101305037) (lf 138001460928574) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 8191210140623480274976) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 4630618117) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 1116978477548388380) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1777801) (lf 15033172026) (lf 1777801) (lf 1777801)) (node (lf 16577847527) (lf 1130512369127571492) (lf 16577847527) (lf 16577847527))) (node (node (lf 1302667) (lf 3441023) (lf 1302667) (lf 1302667)) (node (lf 95119232770189) (lf 100064014286888) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948557) (lf 15033417824) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107209818288) (lf 7010429355525432049672) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7822122132367603810436) (lf 14362435670) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1098977826827436180) (lf 8412535047308448284716) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882073) (lf 1080981565830021206) (lf 66526426882073) (lf 66526426882073)) (node (lf 958525) (lf 7969687075554907602964) (lf 958525) (lf 958525))) (node (node (lf 6936696433977169445004) (lf 10201415704) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13624713411) (lf 8412634130898297126964) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451407) (lf 1130514566271811592) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178785) (lf 7010555472807673069606) (lf 3178785) (lf 3178785)))) (node (node (node (lf 319495) (lf 3440993) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 8486421093999130017820) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921925) (lf 126450683035706) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040039) (lf 1130511270018580522) (lf 2040039) (lf 2040039))) (node (node (lf 5436088337) (lf 810733704162213916) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 1032232) (lf 4228243499) (lf 4228243499)) (node (lf 14430134467) (lf 954875277229064268) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 7969759126551875895304) (lf 2023635) (lf 2023635))) (node (node (lf 117659959279768) (lf 1008922874092453972) (lf 117659959279768) (lf 117659959279768)) (node (lf 3691421721) (lf 131952938975276) (lf 3691421721) (lf 3691421721)) (node (lf 136904298930389) (lf 1026943867054456922) (lf 136904298930389) (lf 136904298930389)) (node (lf 9445858999802391134396) (lf 7969930269934786052116) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 14966595743) (lf 1008889885857890328) (lf 14966595743) (lf 14966595743)) (node (lf 13758931139) (lf 98964502954036) (lf 13758931139) (lf 13758931139)) (node (lf 53332555800657) (lf 792710508083281932) (lf 53332555800657) (lf 53332555800657)) (node (lf 3309867) (lf 8191264192615101841456) (lf 3309867) (lf 3309867)))) (node (node (node (lf 614411) (lf 3457387) (lf 614411) (lf 614411)) (node (lf 3288670247) (lf 8412724189696705167388) (lf 3288670247) (lf 3288670247)) (node (lf 8707854107422429315212) (lf 131955086458956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742797) (lf 1130512370872401982) (lf 7315742797) (lf 7315742797))) (node (node (lf 5570256915) (lf 116557561364520) (lf 5570256915) (lf 5570256915)) (node (lf 11215841098488869093392) (lf 1117009263874179112) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330671253) (lf 1008918475173527628) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007221) (lf 7453151215494289850380) (lf 2007221) (lf 2007221))) (node (node (lf 88520954912905) (lf 83566776352792) (lf 88520954912905) (lf 88520954912905)) (node (lf 32439015923739) (lf 1116987273641672748) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961290) (lf 9150621011627589025888) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293443) (lf 7969786158045244817434) (lf 3293443) (lf 3293443))) (node (node (lf 123705863954589) (lf 918820090991149084) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670172895966150788) (lf 116560447045686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397716005126304) (lf 1130517865612050452) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3277113) (lf 1071978771601145944) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 286725) (lf 286725)) (node (lf 123705863905425) (lf 1116978477548240924) (lf 123705863905425) (lf 123705863905425)) (node (lf 12027736550504854511622) (lf 126456051843126) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7181475939) (lf 1130494776270176282) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 2751766537) (lf 9150611967044938924060) (lf 2751766537) (lf 2751766537)) (node (lf 6376005711) (lf 123159530176596) (lf 6376005711) (lf 6376005711)) (node (lf 7315693645) (lf 1130525565012131902) (lf 7315693645) (lf 7315693645))) (node (node (lf 1269907) (lf 819749699509993516) (lf 1269907) (lf 1269907)) (node (lf 132503030833297) (lf 117656200593448) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834291348) (lf 1035940071595622476) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147447) (lf 6051225687487578062860) (lf 8121147447) (lf 8121147447))) (node (node (lf 50029859676187) (lf 83569997578264) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124085) (lf 9150620983040286703660) (lf 4094124085) (lf 4094124085)) (node (lf 6510321755) (lf 1080987064327864416) (lf 6510321755) (lf 6510321755)) (node (lf 3482023) (lf 1071961175254089754) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 7527091322972686172188) (lf 12013854883) (lf 12013854883)) (node (lf 1777863) (lf 1026920777310224438) (lf 1777863) (lf 1777863)) (node (lf 15369789605) (lf 1130507970812559392) (lf 15369789605) (lf 15369789605))) (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (node (lf 33538393350187) (lf 918833285130780712) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192783) (lf 15301640282) (lf 62128917192783) (lf 62128917192783)) (node (lf 202317723697232) (lf 138004682965080) (lf 202317723697232) (lf 202317723697232))) (node (node (lf 117110136283283) (lf 100064886997046) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074931) (lf 8456585256) (lf 4094074931) (lf 4094074931)) (node (lf 135804653068487) (lf 8486511196778003169364) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249018103) (lf 7010555458514021908492) (lf 17249018103) (lf 17249018103))) (node (node (lf 18143888236565) (lf 100065759117336) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819284142) (lf 116560312827956) (lf 12819284142) (lf 12819284142)) (node (lf 1008927826794610844) (lf 16846274677) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3211535) (lf 7453250307880231714852) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 123155772080156) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979607107) (lf 16643981370) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407143526599) (lf 1130496976098770982) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695919) (lf 702645114081869848) (lf 1695919) (lf 1695919)) (node (lf 6936768500368374268044) (lf 8456192040) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101206673) (lf 15301853284) (lf 15101206673) (lf 15101206673)) (node (lf 1007715) (lf 7010483398720960593928) (lf 1007715) (lf 1007715))) (node (node (lf 12282175635) (lf 16107266160) (lf 12282175635) (lf 12282175635)) (node (lf 7986405415) (lf 94564040261676) (lf 7986405415) (lf 7986405415)) (node (lf 123709622509781) (lf 8855446079352376918102) (lf 123709622509781) (lf 123709622509781)) (node (lf 2105595) (lf 7969714097152671875092) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615890572) (lf 9150503878454858579992) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15235342531) (lf 8265096207105371308084) (lf 15235342531) (lf 15235342531)) (node (lf 123160269340878) (lf 666609718516678668) (lf 123160269340878) (lf 123160269340878)) (node (lf 3227941) (lf 7010555475006696325162) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9739988966106397196292) (lf 3391845) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 100617059360931) (lf 954848888949997596) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388872717) (lf 1117015860944044090) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930565173323) (lf 1130525563669954602) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 14026940557) (lf 85771235835932) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 1026932871938015272) (lf 16040468655) (lf 16040468655)) (node (lf 48933972369429) (lf 9150539935839179931724) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859795) (lf 1071961174046130184) (lf 1859795) (lf 1859795))) (node (node (lf 5972893717) (lf 136348770959450) (lf 5972893717) (lf 5972893717)) (node (lf 3557105689) (lf 918828889097732140) (lf 3557105689) (lf 3557105689)) (node (lf 16711950553) (lf 123153758814298) (lf 16711950553) (lf 16711950553)) (node (lf 1720444884831944766) (lf 7010483408616565243930) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 1826975) (lf 8486529178191163850776) (lf 1826975) (lf 1826975)) (node (lf 125908377182403) (lf 8855464075059188760628) (lf 125908377182403) (lf 125908377182403)) (node (lf 12986944727638820388896) (lf 1130512367516958732) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522861) (lf 8191264200311683235902) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548875) (lf 3309887) (lf 548875) (lf 548875)) (node (lf 1008894837821472912) (lf 7822194192156302082076) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14430101703) (lf 12214845494) (lf 14430101703) (lf 14430101703)) (node (lf 15369789603) (lf 1130511268944838682) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831894059) (lf 11543085096) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 131955623329876) (lf 14027448523) (lf 14027448523)) (node (lf 16175177901) (lf 1130525565414785092) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161240211) (lf 1080958477897957420) (lf 14161240211) (lf 14161240211)) (node (lf 131953275027600) (lf 1026943867054456872) (lf 131953275027600) (lf 131953275027600)) (node (lf 52232641470535) (lf 9150666036628746534988) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986798679) (lf 7969687071156861091852) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738740763) (lf 94568200896536) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074909) (lf 94566456573996) (lf 4094074909) (lf 4094074909)) (node (lf 6510321749) (lf 9150666049822886068324) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 1071978767440396314) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3244369) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 8412535038512355262492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027366537) (lf 1026920777712959542) (lf 14027366537) (lf 14027366537)) (node (lf 1892455) (lf 1130525562998865952) (lf 1892455) (lf 1892455))) (node (node (lf 647199) (lf 3441021) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 1008905279020367912) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298487312) (lf 16643981402) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175194321) (lf 5903588682303826657288) (lf 16175194321) (lf 16175194321))) (node (node (lf 99516071190661) (lf 475143) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094074901) (lf 7822230229749414133804) (lf 4094074901) (lf 4094074901)) (node (lf 9076798002144061571270) (lf 9150621005030519259220) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 7969849200743446724620) (lf 2056315) (lf 2056315))) (node (node (lf 18143888187405) (lf 112160387203096) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 125356405981236) (lf 1597507) (lf 1597507)) (node (lf 69825498701915) (lf 1130491476527284232) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 7453277329477995986980) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682631049378) (lf 131951865233436) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 113813212455107) (lf 112158642372666) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407143297191) (lf 1130514568285077542) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731789) (lf 10201686040) (lf 2214731789) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 737320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 15436071014) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 6493992579054663139336) (lf 679987) (lf 679987))) (node (node (lf 14429905049) (lf 954875280517398604) (lf 14429905049) (lf 14429905049)) (node (lf 12819292339) (lf 116559775957036) (lf 12819292339) (lf 12819292339)) (node (lf 15101272279) (lf 9150621006130030886998) (lf 15101272279) (lf 15101272279)) (node (lf 2105581) (lf 7969786154746709934100) (lf 2105581) (lf 2105581))) (node (node (lf 6375612447) (lf 8265096191712208519192) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 963869282344288308) (lf 1613893) (lf 1613893)) (node (lf 1008928926440472734) (lf 1130488178260787212) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227943) (lf 7969849217236121141290) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10268778629) (lf 3359079) (lf 10268778629) (lf 10268778629)) (node (lf 126455515504802) (lf 954848890023739420) (lf 126455515504802) (lf 126455515504802)) (node (lf 112713566560397) (lf 116561923440716) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355992207901063921738) (lf 1130514568956166192) (lf 13355992207901063921738) (lf 13355992207901063921738))) (node (node (lf 11879587985) (lf 94567328481320) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 112158642372648) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632900) (lf 1008918473160212556) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 991349) (lf 6051198665889813790732) (lf 991349) (lf 991349))) (node (node (lf 5972893705) (lf 9329164394) (lf 5972893705) (lf 5972893705)) (node (lf 1405152774043533336) (lf 8265096202707324796972) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 9150593986187843240088) (lf 136347495776346) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 141303889133792) (lf 7969732114849716273178) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 18143888220177) (lf 1080947480969691160) (lf 18143888220177) (lf 18143888220177)) (node (lf 15369674949) (lf 98964503085108) (lf 15369674949) (lf 15369674949)) (node (lf 123709890896033) (lf 138004682342412) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309873) (lf 1071975471321382974) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 7527082315773431414812) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575865442498) (lf 8412634131997808754742) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1876069) (lf 1130522264061280282) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093893) (lf 3252619) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884532267569981440010) (lf 94564040146984) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 123159664394326) (lf 13893198023) (lf 13893198023)) (node (lf 131957436235982) (lf 1130525565549002822) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 46731190542357) (lf 954862086377865268) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959857203) (lf 125351439925288) (lf 3959857203) (lf 3959857203)) (node (lf 14564384979) (lf 8412679184486756958292) (lf 14564384979) (lf 14564384979)) (node (lf 16712130743) (lf 7010483400919983849484) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590957989897477251082) (lf 774702705905336344) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12684992669) (lf 100067638165556) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 1117024657037197418) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 1071953479075233824) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (node (lf 55528894308389) (lf 85767947239452) (lf 55528894308389) (lf 55528894308389)) (node (lf 1777873) (lf 14227767354) (lf 1777873) (lf 1777873)) (node (lf 1612353544697692198) (lf 792723702625468452) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 1302673) (lf 3359103) (lf 1302673) (lf 1302673)) (node (lf 90673421238059478307602444) (lf 100059450884136) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15101206735) (lf 15033253984) (lf 15101206735) (lf 15101206735)) (node (lf 16175177905) (lf 7969624018563054534664) (lf 16175177905) (lf 16175177905))) (node (node (lf 117110136348821) (lf 136348770959418) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915996881045) (lf 100067101294636) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106603545) (lf 1026938369496268886) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007675) (lf 6125012668180596998164) (lf 1007675) (lf 1007675))) (node (node (lf 88521223397517) (lf 123155503644696) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 136351522422836) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701903) (lf 1130500272620437512) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440925) (lf 1071953479343669284) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221798021) (lf 3293535) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 918820091930968092) (lf 1368103) (lf 1368103)) (node (lf 112163810721930) (lf 1117010363385823290) (lf 112163810721930) (lf 112163810721930)) (node (lf 1892581) (lf 138004682555430) (lf 1892581) (lf 1892581))) (node (node (lf 3288473609) (lf 1026904287253135384) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 868392) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 136355548954736) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 7969741112153366380552) (lf 2007251) (lf 2007251))) (node (node (lf 100066162573458) (lf 1117004867103031372) (lf 100066162573458) (lf 100066162573458)) (node (lf 16577388711) (lf 125355869110316) (lf 16577388711) (lf 16577388711)) (node (lf 14564384921) (lf 9150666042126304673878) (lf 14564384921) (lf 14564384921)) (node (lf 1941725) (lf 7969885233938512265236) (lf 1941725) (lf 1941725))) (node (node (lf 10805829787) (lf 963853889181499416) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021381) (lf 1008905279020679220) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332690018385) (lf 1130493675819008012) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195179) (lf 7453340386469849055280) (lf 3195179) (lf 3195179)))) (node (node (node (lf 106507) (lf 3359083) (lf 106507) (lf 106507)) (node (lf 26940786663461) (lf 1026906483659063324) (lf 26940786663461) (lf 26940786663461)) (node (lf 8117504253868195217548) (lf 125358016593996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 1130525564072607792) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 327691) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 1026937269984591912) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 112158642487372) (lf 119311307530389) (lf 119311307530389)) (node (lf 2040053) (lf 7010429357724455305228) (lf 2040053) (lf 2040053))) (node (node (lf 10805780617) (lf 85772107743256) (lf 10805780617) (lf 10805780617)) (node (lf 33539064422427) (lf 954857687458938924) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232909905947) (lf 8486529217773582450784) (lf 52232909905947) (lf 52232909905947)) (node (lf 3219847) (lf 7969759136447480545306) (lf 3219847) (lf 3219847))) (node (node (lf 10625756950164884652048) (lf 810733698323644444) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111747289221) (lf 100061598400566) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397716005191888) (lf 1130496974890811412) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522869) (lf 8191327255104513048646) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 8412526031313100505116) (lf 11476967587) (lf 11476967587)) (node (lf 13356277897) (lf 8855392018564662329398) (lf 13356277897) (lf 13356277897)) (node (lf 13134604253569890156580) (lf 1130493677161185312) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 7526974222789667537028) (lf 3449251) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 94569476931722) (lf 1080958476085461032) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714439) (lf 131955757547606) (lf 16040714439) (lf 16040714439)) (node (lf 1080995317645164718) (lf 1130525565817438282) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516071190675) (lf 1026919680415924276) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 1117019159478976552) (lf 12148170899) (lf 12148170899)) (node (lf 16577667287) (lf 1026937269984641108) (lf 16577667287) (lf 16577667287)) (node (lf 1117028512710705334) (lf 7969732107153134878732) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 86871888846986) (lf 98966247473176) (lf 86871888846986) (lf 86871888846986)) (node (lf 11732412989545260630046) (lf 98962086772788) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101304989) (lf 138001997799494) (lf 15101304989) (lf 15101304989)) (node (lf 3260685) (lf 8191327234213792120864) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499043) (lf 112160655638556) (lf 99517413499043) (lf 99517413499043)) (node (lf 972891882010476680) (lf 15301640250) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16040911047) (lf 1130514568150859812) (lf 16040911047) (lf 16040911047))) (node (node (lf 1433739) (lf 3473791) (lf 1433739) (lf 1433739)) (node (lf 103915460059277) (lf 475176) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027432081) (lf 126459138850916) (lf 14027432081) (lf 14027432081)) (node (lf 958563) (lf 7969660047360073564168) (lf 958563) (lf 958563))) (node (node (lf 7822230220957885309074) (lf 1138778) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 819749697295401004) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769429) (lf 1117010363385856086) (lf 66526963769429) (lf 66526963769429)) (node (lf 893021) (lf 6051252713483388846100) (lf 893021) (lf 893021))) (node (node (lf 8117288054694580748428) (lf 131951596797976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14161584323) (lf 8855355988668131672116) (lf 14161584323) (lf 14161584323)) (node (lf 69825364451359) (lf 1130517864806744072) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244321) (lf 7969786164642314584102) (lf 3244321) (lf 3244321)))) (node (node (node (lf 581639) (lf 3490145) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 918820093004709916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140427) (lf 7114276922) (lf 51132727140427) (lf 51132727140427)) (node (lf 1974501) (lf 1130512369530224682) (lf 1974501) (lf 1974501))) (node (node (lf 5436219409) (lf 819740903416971292) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 954875276826345512) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 8265096220299510841420) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 7010555456314998652936) (lf 2023603) (lf 2023603))) (node (node (lf 117659959279762) (lf 1080980468130512980) (lf 117659959279762) (lf 117659959279762)) (node (lf 8120623157) (lf 136350985551916) (lf 8120623157) (lf 8120623157)) (node (lf 123709622493337) (lf 1035951066443415642) (lf 123709622493337) (lf 123709622493337)) (node (lf 69826975096895) (lf 1071978767037743124) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1302683) (lf 83569997987864) (lf 1302683) (lf 1302683)) (node (lf 14295802051) (lf 8412724202890844700724) (lf 14295802051) (lf 14295802051)) (node (lf 53332555800609) (lf 792710508485935116) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326251) (lf 8191327243009885143088) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1155211) (lf 3285391) (lf 1155211) (lf 1155211)) (node (lf 26940786663433) (lf 8486511165991677591580) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898083468) (lf 136353133035596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742765) (lf 1130514569895690302) (lf 7315742765) (lf 7315742765))) (node (node (lf 1220755) (lf 125353654517800) (lf 1220755) (lf 1220755)) (node (lf 11216124826914795126824) (lf 116556688949288) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9003002018649834406084) (lf 8486529206778466173004) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 7674512144379207122956) (lf 2023543) (lf 2023543))) (node (node (lf 119307817394325) (lf 10200875032) (lf 119307817394325) (lf 119307817394325)) (node (lf 94905178124558541550665770) (lf 8412724198492798189612) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357961242) (lf 1035951068054077536) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 8191147086930162090010) (lf 3318163) (lf 3318163))) (node (node (lf 123705863954585) (lf 954848888546983964) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630279) (lf 117659958689846) (lf 1630279) (lf 1630279)) (node (lf 9445746397715736690848) (lf 1130525562193559572) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3359035))))) (node (node (node (node (node (lf 548869) (lf 3211583) (lf 548869) (lf 548869)) (node (lf 725166411895472272) (lf 85770363011100) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 98531217821735768159698950) (lf 12214681654) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181492323) (lf 1130496975293464602) (lf 7181492323) (lf 7181492323))) (node (node (lf 42334217805837) (lf 3482023) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288670217) (lf 1026906485403975708) (lf 3288670217) (lf 3288670217)) (node (lf 5302214727) (lf 125358553464916) (lf 5302214727) (lf 5302214727)) (node (lf 7315693613) (lf 138004682752062) (lf 7315693613) (lf 7315693613))) (node (node (lf 1466515) (lf 94567328596012) (lf 1466515) (lf 1466515)) (node (lf 97318457409680) (lf 123151745499176) (lf 97318457409680) (lf 97318457409680)) (node (lf 1761367) (lf 9150621000632472748108) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 6125012663782550487052) (lf 8523800679) (lf 8523800679))) (node (node (lf 32437539397651) (lf 1080947480969150488) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094124077) (lf 1035922480751755308) (lf 4094124077) (lf 4094124077)) (node (lf 6241869909) (lf 1117015861346893920) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 7969885237237047148570) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3457357) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 7822239228152575868956) (lf 15235080355) (lf 15235080355)) (node (lf 1630345) (lf 100062672404534) (lf 1630345) (lf 1630345)) (node (lf 15906676901) (lf 1130512368859136032) (lf 15906676901) (lf 15906676901))) (node (node (lf 647185) (lf 3375485) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 954862082686615592) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 15435874394) (lf 62128917192781) (lf 62128917192781)) (node (lf 202317723697200) (lf 138004683014238) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 86321931657349) (lf 1008906381418037302) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557187621) (lf 136347898544168) (lf 3557187621) (lf 3557187621)) (node (lf 14967038151) (lf 8855446078252865290324) (lf 14967038151) (lf 14967038151)) (node (lf 141303956299993) (lf 7969786150348663422988) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 18143888236557) (lf 10201022488) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819284126) (lf 117659824472116) (lf 12819284126) (lf 12819284126)) (node (lf 1826911) (lf 1130480481410842632) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 7969759141945038684196) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 125354795368476) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 1032250) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143526567) (lf 1130500274633703462) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 927837191354318986) (lf 810731505138958360) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 8707709976289488486564) (lf 13690830888) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8855446076609906966672) (lf 15435907174) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1007699) (lf 7969714090555602108424) (lf 1007699) (lf 1007699))) (node (node (lf 14429659283) (lf 16643981319) (lf 14429659283) (lf 14429659283)) (node (lf 34638307680295) (lf 94565114003500) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384981) (lf 9150593984532266614870) (lf 14564384981) (lf 14564384981)) (node (lf 2056429) (lf 7969732111551181389844) (lf 2056429) (lf 2056429))) (node (node (lf 1302559) (lf 918817895323631640) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 8412670159695316156468) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926440472734) (lf 1103463281961631756) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309861) (lf 7969786166841337839658) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740061023700435124228) (lf 3424613) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005875298467) (lf 8265096193911231774748) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114947084) (lf 123153758814266) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 59930565173291) (lf 138004682588202) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 10805715081) (lf 1008892087766876188) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 112157300195368) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 954875279644983372) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 7969930263337716285448) (lf 1859763) (lf 1859763))) (node (node (lf 2214797321) (lf 1117015862219309152) (lf 2214797321) (lf 2214797321)) (node (lf 8120606761) (lf 8855355984270085161004) (lf 8120606761) (lf 8120606761)) (node (lf 15101272217) (lf 1117018059967332442) (lf 15101272217) (lf 15101272217)) (node (lf 17249018097) (lf 7969714100451206758426) (lf 17249018097) (lf 17249018097))) (node (node (lf 14966841503) (lf 1026904285038542872) (lf 14966841503) (lf 14966841503)) (node (lf 14295867589) (lf 9150611980239078457396) (lf 14295867589) (lf 14295867589)) (node (lf 123710025179345) (lf 1130514566540247052) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178801) (lf 7969930293024530235454) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 1008894837687255184) (lf 8264916049926136627228) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15503843527) (lf 7822338321638029361206) (lf 15503843527) (lf 15503843527)) (node (lf 15504007363) (lf 1130512368456482842) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293082253) (lf 3424627) (lf 95118293082253) (lf 95118293082253)) (node (lf 90067113590792198824411146) (lf 918828887084204072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 136353669906516) (lf 14027448519) (lf 14027448519)) (node (lf 15906676941) (lf 138004682801220) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220629) (lf 1116987274916986924) (lf 1220629) (lf 1220629)) (node (lf 131953275011216) (lf 123152416636968) (lf 131953275011216) (lf 131953275011216)) (node (lf 65427317907527) (lf 1117004866230616140) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986798647) (lf 6051252709085342334988) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738707987) (lf 7527046284777389129752) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094009373) (lf 9150666019036560490540) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 1117018060370149476) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 6493992592248802672672) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3342673) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 10469457948) (lf 1351717) (lf 1351717)) (node (lf 1777861) (lf 8855464076158700388406) (lf 1777861) (lf 1777861)) (node (lf 56631493189671) (lf 138004682506272) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647215) (lf 3473789) (lf 647215) (lf 647215)) (node (lf 33538393350181) (lf 1026919677798285352) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396716473473078771728) (lf 1032282) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194289) (lf 6051162634893771505672) (lf 16175194289) (lf 16175194289))) (node (node (lf 117108257235077) (lf 1138746) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557072917) (lf 810742496966901804) (lf 3557072917) (lf 3557072917)) (node (lf 1777753) (lf 1080980466318524500) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 7969930265536739541004) (lf 1040507) (lf 1040507))) (node (node (lf 85837127663781805736280084) (lf 116558433779736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4765294659) (lf 126455917625396) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034719) (lf 1130493675550572552) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195163) (lf 7674638258362913259556) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221601413) (lf 3211615) (lf 13221601413) (lf 13221601413)) (node (lf 1026915284114751620) (lf 136349911810076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 1117009263874179130) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9076870067985174806694) (lf 1130517866820010022) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473613) (lf 918817896196046872) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 15033172008) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5704933395) (lf 16107044970) (lf 5704933395) (lf 5704933395)) (node (lf 111830139851395718072385586) (lf 7969732104954111623176) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12282224787) (lf 112159514902604) (lf 12282224787) (lf 12282224787)) (node (lf 12282388647) (lf 117659287601196) (lf 12282388647) (lf 12282388647)) (node (lf 136904298930391) (lf 1035945570495938646) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105565) (lf 7453340371076686266388) (lf 2105565) (lf 2105565))) (node (node (lf 4228112411) (lf 954846691000483864) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021443) (lf 8265105214304626065460) (lf 55531042021443) (lf 55531042021443)) (node (lf 122609909481630) (lf 720652914045222924) (lf 122609909481630) (lf 122609909481630)) (node (lf 3309863) (lf 1071961176327831594) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10268844169) (lf 3408231) (lf 10268844169) (lf 10268844169)) (node (lf 126456052375714) (lf 8855392004271011168284) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912724033677) (lf 117661435084876) (lf 114912724033677) (lf 114912724033677)) (node (lf 13355992207901063921706) (lf 936845487368699952) (lf 13355992207901063921706) (lf 13355992207901063921706))) (node (node (lf 14027071633) (lf 98965375057960) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 963886874261880872) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632852) (lf 1035940071327088716) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958565) (lf 6124985642184786214924) (lf 958565) (lf 958565))) (node (node (lf 10805780629) (lf 1117024658312331376) (lf 10805780629) (lf 10805780629)) (node (lf 1405189058061565976) (lf 954857686116761644) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 52233044189211) (lf 8456585306) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162371) (lf 7969741122048971030554) (lf 3162371) (lf 3162371))) (node (node (lf 53328528777241) (lf 1116976278525526040) (lf 53328528777241) (lf 53328528777241)) (node (lf 14295801989) (lf 9150666023434607001652) (lf 14295801989) (lf 14295801989)) (node (lf 123709622460577) (lf 1130488178797658132) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391797) (lf 1071978769856315454) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 7822230220953321111580) (lf 2886000675) (lf 2886000675)) (node (lf 14027382981) (lf 8855355989767643299894) (lf 14027382981) (lf 14027382981)) (node (lf 59930162520101) (lf 999883787524096026) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 112711552835717) (lf 3375481) (lf 112711552835717) (lf 112711552835717)) (node (lf 96218878664867) (lf 1008900880973791272) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966972619) (lf 125358687682646) (lf 14966972619) (lf 14966972619)) (node (lf 131957436235950) (lf 138004682817606) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 46732801155093) (lf 963869285632622644) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959873587) (lf 1080989262411497512) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881991) (lf 8855401042256591503444) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 7969714092754625363980) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590957988797898440714) (lf 8855211858086892765208) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564735) (lf 9150404814656219037748) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 136347898544234) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 7674701306558673305632) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3473749) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 1008892084880883740) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335753) (lf 14362001466) (lf 14564335753) (lf 14564335753)) (node (lf 16040911075) (lf 1130507971080994852) (lf 16040911075) (lf 16040911075))) (node (node (lf 1433745) (lf 3383707) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 12214255656) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353743) (lf 131956428636256) (lf 132506252353743) (lf 132506252353743)) (node (lf 17248952529) (lf 5682263782215928414216) (lf 17248952529) (lf 17248952529))) (node (node (lf 117110136283269) (lf 13691347020) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098981675319574692) (lf 7527091331768779194412) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 66526963769431) (lf 1035945568885227606) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007709) (lf 6272586620770541846548) (lf 1007709) (lf 1007709))) (node (node (lf 88521223348365) (lf 125354526933016) (lf 88521223348365) (lf 88521223348365)) (node (lf 5570650179) (lf 12080627764) (lf 5570650179) (lf 5570650179)) (node (lf 69825498701855) (lf 1130507969201946632) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490077) (lf 7969849213937586257956) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56627600613411) (lf 8265060165114212745244) (lf 56627600613411) (lf 56627600613411)) (node (lf 113263322349706) (lf 123151745499194) (lf 113263322349706) (lf 113263322349706)) (node (lf 16712081639) (lf 1130500274902138922) (lf 16712081639) (lf 16712081639))) (node (node (lf 5435957257) (lf 83572212711448) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 16107044904) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 16107159664) (lf 14295916739) (lf 14295916739)) (node (lf 2056439) (lf 1071947979906400264) (lf 2056439) (lf 2056439))) (node (node (lf 117658348617874) (lf 963886877818667092) (lf 117658348617874) (lf 117658348617874)) (node (lf 1107989974220161190) (lf 126455380754476) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136903762043033) (lf 1080981566769725526) (lf 136903762043033) (lf 136903762043033)) (node (lf 1941693) (lf 7674755343157132083220) (lf 1941693) (lf 1941693))) (node (node (lf 1319071) (lf 8265105198911463276568) (lf 1319071) (lf 1319071)) (node (lf 11953868503918561476612) (lf 1026919677798596660) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332690018337) (lf 1130494775330652172) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244331) (lf 7969849220534656024624) (lf 3244331) (lf 3244331)))) (node (node (node (lf 221195) (lf 3391851) (lf 221195) (lf 221195)) (node (lf 2751782949) (lf 85769021243420) (lf 2751782949) (lf 2751782949)) (node (lf 8707800064226900869260) (lf 126457528238156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194667) (lf 138004682637360) (lf 7584194667) (lf 7584194667))) (node (node (lf 1812111379) (lf 1138728) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688745) (lf 116555346772008) (lf 62125695688745) (lf 62125695688745)) (node (lf 117112149942421) (lf 8486511192379956658252) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007269) (lf 7231790286609372577804) (lf 2007269) (lf 2007269))) (node (node (lf 14563942553) (lf 9150287705672744402968) (lf 14563942553) (lf 14563942553)) (node (lf 34638576115755) (lf 963864884297777196) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909840411) (lf 9150612004428334268512) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 1071950180137648154) (lf 3252619) (lf 3252619))) (node (node (lf 10625756950164884619280) (lf 85765799608348) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907840311429) (lf 100062672142390) (lf 125907840311429) (lf 125907840311429)) (node (lf 8302034753247350751392) (lf 1130500273425743892) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3424567) (lf 8191327257303536304202) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 8855247889082935050268) (lf 12013838499) (lf 12013838499)) (node (lf 14564335815) (lf 954863185017077814) (lf 14564335815) (lf 14564335815)) (node (lf 107598678076771388835266596) (lf 1130494776672829472) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7527046280383705464964) (lf 3473785) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95668988559498) (lf 1116987273641295912) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040845519) (lf 136353804124246) (lf 16040845519) (lf 16040845519)) (node (lf 131407076245678) (lf 138004682850378) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117108257235091) (lf 1116991672963498036) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388643) (lf 126452293746728) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 1080980466318393428) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 7969741114352389636108) (lf 2039929) (lf 2039929))) (node (node (lf 85772310036618) (lf 810731501850624024) (lf 85772310036618) (lf 85772310036618)) (node (lf 11732696719070832476190) (lf 1026919677798334516) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14832804045) (lf 138002266234954) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 6494001601647080685604) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565667) (lf 116558702215196) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 15435874362) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 1130517866685792292) (lf 16040911015) (lf 16040911015))) (node (node (lf 1695883) (lf 3506559) (lf 1695883) (lf 1695883)) (node (lf 97318390243469) (lf 117653516009512) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353741) (lf 15301689444) (lf 132506252353741) (lf 132506252353741)) (node (lf 1007735) (lf 5903651732698609958920) (lf 1007735) (lf 1007735))) (node (node (lf 7822230218758660702340) (lf 15033524320) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098981675319459988) (lf 8855256905078282829868) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332287332377) (lf 117656200626262) (lf 53332287332377) (lf 53332287332377)) (node (lf 892989) (lf 6125039689778361270292) (lf 892989) (lf 892989))) (node (node (lf 8117414157133615939732) (lf 136349643374616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15235326147) (lf 9150503893848021368884) (lf 15235326147) (lf 15235326147)) (node (lf 105784551419033653416149022) (lf 1130522262853320712) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277089) (lf 1071953479477887014) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 8855355975473992138780) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921869) (lf 131948912263226) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040037) (lf 1130514568553513002) (lf 2040037) (lf 2040037))) (node (node (lf 9731940489) (lf 10469212167) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 963882476215304232) (lf 11879702699) (lf 11879702699)) (node (lf 963886882651390098) (lf 8486457149184428113996) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2056419) (lf 7969786148149640167432) (lf 2056419) (lf 2056419))) (node (node (lf 1253401) (lf 1117009265149542484) (lf 1253401) (lf 1253401)) (node (lf 3691323417) (lf 11543756844) (lf 3691323417) (lf 3691323417)) (node (lf 16711885013) (lf 123152416637018) (lf 16711885013) (lf 16711885013)) (node (lf 1720444884832141406) (lf 6051252716781923729434) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 12819095707) (lf 1116976278525394968) (lf 12819095707) (lf 12819095707)) (node (lf 15369543875) (lf 1008905279691817012) (lf 15369543875) (lf 15369543875)) (node (lf 53332287299617) (lf 1130500272888872972) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375405) (lf 1071975470381858864) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1269899) (lf 3375473) (lf 1269899) (lf 1269899)) (node (lf 2751782921) (lf 1008892085552283676) (lf 2751782921) (lf 2751782921)) (node (lf 1695823) (lf 13691240524) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 1130517868430622782) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403094675) (lf 9329000488) (lf 10403094675) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 1008923970718318632) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002018649834406036) (lf 1026932872340865100) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523817079) (lf 7969660049559096819724) (lf 8523817079) (lf 8523817079))) (node (node (lf 972865490711117960) (lf 963853888912687128) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 94905178124558541550665754) (lf 1026915280154820652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357895706) (lf 1117015860944126048) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3350935) (lf 7453340374375221149722) (lf 3350935) (lf 3350935))) (node (node (lf 88521223381137) (lf 85767947091996) (lf 88521223381137) (lf 88521223381137)) (node (lf 12027664488512300269574) (lf 12214550582) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9445746396616225063072) (lf 138004682407956) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p35642 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37fc07b845905a601f403c83b11d46120400490911d4e1dd441187790f62065c1458ca88eeb01e4224844705160ed44d58e970402415a004c1930f5e1ec43ba87790f4a208c0588009088d0ec622c902908de3a9c7478a9f03a20ec2858c373216242d60ec90b385c60ea2858ce7701ba035475184391b850dce0f1837287630ec40c984470f6221f441150af80f20b4c06c90aa86e738bc85783730346067470d83a9016e2e12857ce2f02be05840b38dff1b8601143c48070a13f427c3d543738f12264c73383a506a2395416c8217068238bc84b8373215a0ea41718e76a15b016c13d825b03e61f2445187baa15707cc05890a9971a1eea1b9ce2f019a034c06d80d91bda370c7518e7700fa010c1718372a14f0bb41d4419d80fe06725c2cb85034e01f46f650a583be2daa851c0fd02a94286451878a8153078c1d480a905da0b8c72a827b1ced02a65a880a916bd423e45b888a932702044c947cb81b63a8a1b9c0c70962027a17ec46b08a502a60f180a906e62d541d283a906820d4405e80c505a20b8c1748e55211e39dc733805b042e096c70d80790f921f2c3e687710eea1ddc3f387d50f4e0a4433c82fd1d4e2a7c2bb80b11d3e037406784531d4611ac6f642fd9caa1b7c36b85a70b9e149c327805b16ae2e1c17e870720c9412e041904aa13f096c84ec77d0f9d426e06283a8a13322e443bc8ab10ed2ca63e780b10efa1eaa4c9c2e90535094e8148ea6815302a484b8e2f2132386c0e3837316aa426c129816f02aa0d4472a827704fe390c6e180511325094e3a586e30da62ca419c824d849a006c1294b298e961b8c3698b28a1371d2c37186d30032009407e824f1653390c19e8235165e06345945099838e4252054c1c701520ea284bc1c70392386c84ac07f211d02ae10b825a815302ac05480a505da0b8c1748e551cee399c10b83a521270d0412d87c90ee21f9c17d437386e60e92848c1d11c36423e08281a0a11b0bec805c0b117231f9c5c6c8a30f452e1e06e82fb0fce1dc43d180b10902120c5484b85834606940d38dff1bda2a86025809a953f122c2448a919d2e418474f498f843609aa1b9c65f06e5221610d826c86e71cb41cb837317162a7c5c94785917a1a9c3c1c78511090dce1b9852f0e5a0e5c4c787828f1302dc1d44783971a14bc21d865d0caa370c5c88b87154219dc38086070e46225c44d87890f0621b4441863504fa1a9a4c7c6ff0ec21e06805872286e70e5c4c78da50e5a2a4432f865d0caa2dcc5c58b9316f62d245c78b850b0e133433b87070c0e1d8445a88b90f121e044538877111a1d0c33783730d9d2a7e32e8655171e2e1454f86770e0e181c3b08b61916a22ec3c4878310fe21c4353827b0c69263e75281e3131e2a445a68533169d2a463a486e10da642324c7c6e10dae05345b0852d0b4e263c74f8083092e172c22b8453003a0eec4ccc4b90be610f44c9c0e700e1263e75289930e421d2437086d30cba263c1b58541211a2a424c7c43f0e921d1c4ca8999132e110433b898f20ca0fa4251847293271d2437086d3132642361f684fc96c3149c5b04b6b80fe06825b0d061083610845b0499396d615044c94b619d1e3a9c74f8ea50e921d1c3a285f51d4611cc2ea845b16c10e9e24d85ce874b0e9c06083a4a1171be41f3859f09f9422637c85490e55421e11282270dd51e1e3c388a0a10b16440f785e2a107062c0d750818dfe41323f7c8ab0fdd41fe1c9812920fb1bec18c8338a0f7079c1d480c50b9941e638a906ea0ef087c0155075809a093a839c70b0ec507fe0ff812b037d41c637c84d50a96168409584fea09b1cbc3b147f18e8641343f8506f8dea1caa447c88f0d9d1ed63da8835913a20d2836c33900a2093a835c84b10be200a421c8b7108541a60768306907b22dc41e5067913a1fc2269c025004e184a1d9c743114e22b43c48783108621b4433857b0c32186c36183b3008218d410984d285330b9c14c44d3899a134c1eb80151026228c3b750658e5e1d7c35288b5116e21fa42dc5e11136227442d506381d201c2227c3c1089d418604184950782115a82fc16f20bb03f409c505b8f92228c3f35059816a02e42e550578936079429385c6a0ab02fc01550538cfe41463778621209f1d0c433904d913a22b210fc21f04421baa825c49708ad412607381d7208f05d41035045893e031a821c10309bd41062cd8478a07f12440ed85c6895b1204256503d804e0ef41df814106661baa81dc16f207303f409d420f8b3611f2104c20f016a082281bc30d206b0304105503387fe12a4818c817205f228c414502d823a08f4015502b85ca1a72227c083092a113a2f9c7450e9217fa2f6c5f30bda1d6a812cdbb0aee37022e4c083077640922e2c5c901861712814c1db0bd6409e24885caa04b11a4246844ea0470924120802a8dab1a4c37086d52043168c1ca875aa03f15ec3a18843203b22dc453501b85d60a6a80cc89910cb22ac43250178e861f8c44388aea02b166c3ad50138e6616ec3af50118c9a4002807c5850af9403625a84c5018d402e44b9009916e22d268bcd171a4e14cc6a24d178a6e14f468b5007949a0e246215005871e2d6a801c4d709b200aa800c22305ce09ca7ffc5850e6616a4268857a9ffb3ff41b08bfd0a6e30027fecacb0a6e2b3a391c6ed0e45) (ReplayFast.packedGroup 6 0x9b24d0c9a102c605946d5843b1c291dee42b877aa2730b841354d818e86226445588a89adf1b5c37081770a59354e43e87a897db02d48614beb90362f7e1da83fe97b315342fc496da27225b25e8c6b10d351e1e3c3883893e30b844c7496d980e25b41d28e0b12862b543a586d30dc60d7c4f889bb06720474094819e93e32b5436986d70e5a1d141b0835f06b226845ec8beb0e56155c2b48bd117be13442dc8763201e22e4422c8ab108925b656a896d06c2365a4b6c96d1ade2b543a586d30dc61b5c3a2835f06b21cac4f88bed0aae15a419c8d530b8a360408e81290b52067c70c489b913a226a3d5c7ab0161452684a8e0a815342d405451479082217c45f4833915620ca89cd1391881435602d80ab04b643547035139a272301a8a2c7450e8e12fc35d47e9852a1f5c3ea8895114a1f343f49143a1a64506316913f86061a8434a47638e1216c43b1513d84220a7289dc03500cd44e61cc8cd2a12b077484a513785e20ea289ac31707320dfa899c0e1214922d645b88b5210126664cc8436a177039c85d499985e22662898c27b1c0940968128daaa25f09ec729512d8926031a895c00500cd44a61da8014a24b0114892510d89161224886512781be4392550c0b501762a826f8cdf1224e372c0d28dcca24f06b40d38dee9be337c470081a91ba5449603880b922471a7c32c869aa2431a5c34f86a108fe0c0288fc29101620ec43ea511391461f4a880d1132202376288ec0df00e1446e72f90611cb94466229910708b200bc0455117912a1f3288ac27504fa36ba889c2b1054e38ca888c7bd221f22543c7510d9c9a4184725510b81ba02c23fec8b70ff9442606183aaa20f020c83084531bca11ac749510581b203546d6510389720832880c2a31ba9402e80582fea03b1b3c3a1901d111543fe87d8762a1fb1bb484090fb8e86407445a50f9a012218a87bce9321da3a8287acde521da37aa879c61b211f1b3c8478862a1e30394877c04d0135430686087cca1db126c86650eb8392069c058808b21d31e8c4518796a1cf013c04f50e580fa010c04d50b98e961d24021804503850bf624682fc8eff207c3bec0b10efe1eb23b8c7c90f9e1dc43be878b103a42e23bbc77721c71e9c05850e181621e8c3d387710eee1e2c40d90b9a172019a86fc0b108021e9c86ec8951035436e15d829aa1b3016c02e8e4aa1af125c2e750d584220a7a869c21704b943461da8400a19f0ed420342fd80fa0bf2866c5270b9d432e73690611cd543268308e94a18f383c8308e1086030c0405850c583b20ea2861c04500e1430644a87a686031eac18087ed8efa1fb285ec2871b5542e60038400a14f01dc03c8e06a14b01f40db8aa0a12f018c5c6c0b1171a1e2a3d8c87d0f61424e1a883aaa08f0d441d24437874a0d44004d0471c86395413b904700121d2c3a38437038e425c71790b5058e424617483a8886f10dc8198e76886f411c7218e550426424403e878900121d2c3a386e10dae0bd416382e9053e00948528e1b00ee429c84980d901ba03547178ea31b8607648148437018e123c0ba90b78a5a055a853c2e9212201f43c4847f153e031c0f38ea6a1270b5402d80b10f4e1ddc1d287cd0682096a823c1e3214e411c6e18e55216e424c71750b7a122002415f8e77208e370c06a82bb1cce395410b90bd21720b4c3c490b7074a395402d834104b64304850d0a10f9142de0d1820684a72e1c8468ea3153e094a823d0b903461e2482390b90346067470d8e2f034a42dc0b88dfea17b424400482bf1cee429c13d8e54a173424400482bf1cee42f46e1828721220e941a090bd1b86016400482bf1cee0aec73382d321721dc43e480ab06a2395285cd0c32122002415f8e77217a370c06a90b91c5e1e2c86050c3874a0d048488009057e39dc85e8dc300b242e471782bb1cce0b4c3c483a905da395413e80ab0f921dc486141b5836a0672861c28701aa01643c58207036e37fc018816300c5430602c815f02de018c85fc0311bfd42f6848804d217238bc3c490bb82ea01c285cd09100120afc73b82bb1cce0b4c84b80d907520bb472a82172172370c85b815f074a0d0485650b987520bb472a9093874a424400482bf1cee09f415d8e67042e016c06c82d30542424a85bd091009a1e2403850b191461f2284dd0b30151424600480a920670b8c4ccc1e3075102a63a5874705960b3c04082e901511e2605a878886e70b3c054c21d053d00264c98e6701520dcc85a8e77054e37b407089931cce0dcc85a8e7701520a9c6f6807d0546390c026809b036e37fc0da8e1b1332068c004499982ca058c752843b1b85002685880a91326399c1b990b51cee0a9c6f6807d0546390c026809b013e116416981d900f21d243a3800910463a7c2bb8ea720523a8c23989990a0e40cc2938e96a06712041da805d07fe205c3b8878b105212ac17c806b0866370a4ccc1d92136173a411c45920c211b42358e971d1e3a8c02e8483075e065c75384970b96173c2e8850720651de64518816832f120c02e81d101621e8c3d387710eee20a440d84a90b520ffa004ce77054e37b40db8dff01ee0b4c1518e43009a01e40048e9f20c211b42358e971d46017424181971d4e07440c9877581621ebc1d8c8a50f49065e83084970b9608042f48998801339dc1538ded036e)) (q (ReplayFast.packedGroup 6 0x476607e874b0da61b8c19b8140a3af1d2c36986e301fa05cc6f183370271475606180b50176114c04e8de70aee37aa6f1c77d22ca44348e191b70f1e425485381c7016a0304029804b1bb247246f151d3a21a38ba8e8c77d016a030410d826d0cb20c328e6c28f054247328e7c78f016a03048d351cd8f1e472e05a80c1060d472602c80b10f4e225440d87a5114a1f541d784010c5a09b41089179a2f20a3a8e3c01b04d9471684a8e1aa3870b6c73351c1a31210028dbd10d0916079475351698bb245a28c2c38f2039111616d83790022004c0cc844505291e3e3c7877d230a39da3c7c77d230a1e3a870c05921c11e3e3c781d71c5d45fe8308e9c8f1f1e3c3be80c301821a6c823874b22fe46dc8b2905b212a429c0e380590e8e3a1c70d8e6722e2460461c8c4105960a1c8468b8708863a8c17e8e9ea36f030c060869b1d0e0be455e80c301821a6c84a877d22ca45c28bfc77d22ca030c060878f0d36411c84a8c4322e23a1a3c7d0950efa459485381c7018201643a587450e8e1a848bf910d208e1aec82d878f05420b1c165821b05fa09b4321830120db3a5c2438e9e8f1f059c350906d00b200cc141878f00c541b63be81e5018241b472047eb8f4602c23c7c78f112a1fac18151b185fa39f28d6c05900d546061bc8b40a2ff1df48bf9185153d45fe35090950efa459485381c700b2411c82d8287172141b63a586d30dc6086c136865120da0932886d1850ef9416e8c982d71cb11df684a81c70186030405d80590e921d140f281e303ae46c434d86a1236e1df47028e1f1c92394c886807701a6416c723830105420a6c3568e450bf6393c1bc85d91875416e0eb877d1c3e034c84a8e0500ee46dc0e3805903ca394c88680b10f46228c41480c3018246c434d86a10d62461c727477d818246c40eb81e5017601643be8e2d01a646048d78e7520b6084410b917ea3031df48d881e504fa46bc73a517f853e39923bed1b7018603048d8869f0c5a075c84a81c7017601648c0877d1c02034c863917f053e00a41088457165201ec708517fa14e381c10b8b28a18f122424590c68efb46048db80c3018246c434f862d0d36075c0e3805900ee1df48d691c116521224245917ea383035406b8e230d6238aa8d6c0c10176084410b91ac8efb034c03b9181236e030c06091b10d361a840e38059235e47043be8b9181622e4418151c18186030434f80bb0912122c8de905b0422085c14f911aa37b18f47355181818603048d8869b03ae09f48c091af01a61ab43be84851ce11df684a91b1237e01dc0eb80c301821a6c8c091b7038e01643be91bca37f46bc7045181a302388a8dec0c3018246c434d86a1235e1ab48c38e70a3770de462b51b98912122c73e90611cf546de8d881e3236e0b7416a91af1cd146de8d881e31c920b5c8d78e46a363078c8d891b59caa0b7474351b1a362075c0f181e5212a071c06080bb00b2395470d8e2f1d0e3a9c54f807701621e8c451878b236a399c14f821d1c86059c8d051b5a12a386c03b81c700b22a7c05887a5114a1f543d780c3016a02ec1bc8217051e0a845c28191032a004400185771d3e41842298e9708b243ac6f682fd032e3a8a864d0c91d3946ce05883498f46228c3c58066868f0d241a3901ca363075c0698e2e96532ca412e51af818603048b5505b85aa030c060869f0d3618b4350825d20b60c0a8d6c29f1c4146ae455888d911a1b3a8d4c21706f20a8414751a78d720c328d2cbff195e0e6461c51a385422a828d0c05904f200cc031519f86f20e728ced10f0fd5466e28385d10b894666316869ea32f399c8b18e42a32b0164032519385b60b4c7345191818603042438e951d4e463e326869ea31b016401a8064a31718b420051898c5a09b28c3c5d9095d461606180c1230718fc34f50c1a18209828c0c6af1c5d45fe71490611c4d45f643e880aa2f71ae418550a9816242a40fb517985420c1a8bbc48901610ec600a80b107621dca3edc8570fb545d63578696a2e345c470d5163843a458a8b9c1e50a32055a8b8c3791ccd45be407881ea2db1abc18642b980fa0ae414d516b8d5e1a6a874d0e9016140be058902f095145a605884af205f40bc3d151679cae0de47345165810245328b1c081056e0a728b0d11103e5457e028821b049537de01780311be6372c8778df6a2bb443c3cd515b86f20a3a8acc58509a216a42be51258b5235e285ec079051d354e6a980b09bdf0b7c14f49a191721ffe45587fe92db2b544b68e09217a45644d08def008a01c405b91251c3545664d08def22b205c46d5515995aa25b41438e0892db26846f7896d008a03a48aac17100e1454e25a85fe92db25b46d5514b903610024b6c96d22a640cc8aa915705c2452a8abc6e30dae0d5a8a5cad5050a0dac701914b19a11e8640787a0a2ab26846f781731375454e819896d0dc61b5c8aa915306ad1e7e3ed88570f3d455670a87490e8a03c40768e131c0217fc2ef8cb4a2a70b8418686af1c35454607182bf060d26864d0810f15aa1d2c3a4915106ce454c0bb81bf19a2292c2b18119191543be03e80e3057e43ba8a9c6d30dae1d143958cd0a2a3043c371874b0da60ce45d8514f8ace15542e249a1821e1d2c36986e3229e0ce44d0477d8efa20ba8a7cad506ca26ea8a6c22305ce0a7a8a5c21b0cb6) (q (ReplayFast.packedGroup 6 0x74403b805901ae121405887a31146427e41484aa9bcf074403b8de71c9e39c4749827d01aa122c8704de783a201dc02c80d7090a47447258e6b042e09f45944d9f80b21cb46cf8e991cda393406b8485042e09f40588b290f461e943d3862d1146229444a86950fce1f543e686a105fe0a5412d867d054a181c1a34b918aee1df45c88de709261a6c26091d89bcf448c5c88de70aee074403b8499213d379e2bb877d1bce476c1d48e589bcf1df48ec4c4d8926474a5c8c577031e1df43a587471722124c34d86b1189a130472f8e6d236e031c03e8de705960a9c48351b79cda397c3a5874701ca379c1659181854e4602260c0830982114a626c74b0e8e020414d829f018e08748ee4b9183a2063c03b877d00b21d243a3819705b6313404190610932114c22b80c70d361a7c22c8029003a0eb41dd80c90d4211f404880e30c7e194412791b71d26392c735848504fa2e428dbc1d100ee016424591d11c7e393c7388279172131362bb81d100ee016474c80d7090a02c43d187a711462254414881b189a1a6c34f86a10c5a44a431e8e90a253121406b8059095e16a42024c4d80ee15dc74c80d703a2016424280b10f4e225440d87a5114a1f543d787a3114620a43c5877d017e02e424e8e9122520a3c6268191231303d4008800307fe0194283815f02ad44a602c82110026085c20091891c9931360d187490e8e0a84626809b0142013c2394c4d9d3212143a4874708f2379c0438c4d0b5a12a20cbc57703a201dc0cb91db223647148db41979d3212148d8418f831a063c0cb91df05e244a474251df8efa44a48ebc3a91d0944363508302832f062c0c6807700b2475c0cb84a323be0b4417282f105d6443472c91b91cd2032c01782a721d202228ecc3a91cf9065e8eb80770e921d1c8ec80830932114c22b8459075a0eec23e808523be0b44178910d032e37e28efd1d90932448a8ecd1d70aee1df489b8e7ca25301dc3be874b0e8e0de47328081229a0bac14d91db053e394c74e8211043a0b747208279006644a4750849323bd44a602c80d709022ca4058862d0f4a1a7c452849d0ee644a474a509f9d3212143be80591cfa3a6417880d707560d041a88e4d05b2085c13f909f0161130626080c6a3af15dc0c680770efa1d2c3a3837923ae37dc040914d05d60a6c14f8211043a476c74891d9091e477e34d80c70d62477607282cea3b70204175829f0052126422b51d980b23a4474c8e4d1c7a127406b848505ba09e434f862d1651475e1bc85770316063403b877d00b2122c8db91c5094603bc24991d51cbe2a840418453019600bc063845901160b4487451c5891615dc03b877d0e921d1c8d880830932114c22b845900520eb41dd847d238a03848e880c705d639828d8c0591cbe3a64040914d05d6035c8d851b7891615dc03b8059236e128c24991d51cbe3884550808308a6034c017845921d60b4416b878f0d35475624982eb23a71ab434d51b7891615dc03b877d0e921d1c8db80830932114c22b845900520eb41dd847d010a47148e88aa105d60a7a8e8c077032f035c0cb51c585a20b5c063829f01c6395a8dbc0591c52397c0698081229a0bac8d8c29f1c9a087416e8e3d069302c413c80330691461e34d918f1cd61ac4749477d83ae1df28bfcded05fa3a8a886ce851cfe37842bb91b0954339946ec8e610aee0bf472f478f9cae1ac4730477d8efa034c8e9477d8efa425406180c115421e3c707918f23891e3e0eb81e515421df406180c10f1e078c8db478fa21a1df43c78aa122fe461c84a9165214e071c02c80b103c61e9445287d50f5e429c0e391d1032a399c1bc8e86a3a3071c05a8e67239f38bc7438b8506f20a840cc800f051d1eb63d680b0a30f075c0f29186a39b459472e918f1ccd46de8db82db1cf6463c74351b7a2ca396472e918f238546468e18e86a30f1df43c78aa1230e45fe06180c1236e2a7c74a919122fd46de34d918f0d623a542428e92a30f1df48b28aa11bee078c6fc82db212a429c0e3805901621e8c4518829230e3a9c2bb8a90a30f2a843c7877d0186030434d918f0d421ac474a8e27230e3a4a6fcce7b1d0a41842bb8e7c9bef446c2bb8e6495432a8488681e31d0d2a866fb81d7154137de88691c495431df48b2910d1cce2a8484a877d22ca429c8db81c700b244348e180b10f4a22943ea87af06f237dc0c84de388b2114a550d0950efa459485391b7038e016488691c301621e9445287d50f5e1e3c05a80c10176068c5508de31be2468c1bc91c90332003c07b828f1bf20a84027809aa34738840d28df49bc72a8484a877d22ca429c8db81c700b244348e180b10f4a22943ea87af1bc60de40cc8df7801e47326f1c1a3239e42543be9165214e46dc0e38059221a470c05887a3114620a43c5878f016a02ec7308e21034e3764877804b013a38cc22c8033095207bc0324aa1834642543be9165214e46dc0e38059221a470c05887a5114a1f543c782f5031647446f18aa1000a00cc6fb8e331baa468c1474aa183ca2a826f1c1a71c42387410a82ad051d2a863c7910d236e42543be9165214e071c02c91c30162473c0c591d10312068c3d288a50faa1dcc06180bb0e921b4c3a386e123a606940d38dff01fa378c8eb91d523b213f41f08457005611e41088aa1002a0a841da828f1cbd) (ReplayFast.packedGroup 6 0x3c407685fea27706142bc877d1d3e44ec876906ca277399c040914d1caa0e5c8da81cf00ee1df402c80b10f461e9c45188950f16206c0c78e7704fa378c86dd0ed1d2d378e1da80810efa01641ff80670a0e00bc01985cf1bda390c06290da831f1e9c44a87cd0f46228c3c58e670102453472a8397236a1df402c919705be09e410991a1053e096c0af8025031d15e60e780770efa016424f85cb0ba2378c8b282ef231e1a6c72e91010d4215e440b881b1146225441487a7095e02c416b878e9bc71df420b8e8d1bc644a68769101a1ce3a4472e848123aa3a4a873c4870906397c8ea8e989d1b0b5c16e8e469bc71df420b849f039e01dc02c80b10f4e225440d87cd0af243b472e8bdf05d646626d1c2eb0c7a1a7a5efc0591c963974735808105d60a7c13e821104b915e63be849f0b9e141c02c8bdf0983397c8ea91b0882f127c1cfc2e522d506160c2839f1d4d0ae616f82b8873f15e40c2841709820e7c3f443a1875239fa1cfc1d100ee0de41d082e11b460e84170839e87433a3416d83a1073d367e25e80c6873f2a7c16d805901621ea443e880b0f4e225440d87a3114620a43cb90611d2e39dc6f18d9f073d378e041917f1d460a9c2468de30eed0e863be8de7153e016405887a910fa202c3d3889510361e8c451882920c23a5c7518d9f07420d04873862d04e1439e02c80b10f4e225440d87a3114620a404189f722520eb435084571bf302e418644c1830a105c2bc8df90fd2020c0628457075a0b448308a9f03a201dc02c837909823a3405844c185a207443d4887d10161e9c44a881b153e016472a8e97098216e41ff4df9830a37e43f44de78106379a6fcc185082e15e40e8807706f237e4746c0cb01ae45fa6fcce55042e0b6c0418a9f00b202c43d187a50f4e1ea445188a5112a21f43c588290faa206c405828f1bf239dc5c882a7077637b423684549bf3418474b8083153e1df42608d9f1d46379e24680f1018d367e02c80830b7216b41ff84a9075a116422a4579830a15e43f4c4371d0d15e620b8083030a2a7c0e8807700b21d2c3a38579018a0b44229845708b200a400e83ad07761fa48b282e11bee396c72b91d1006a035455080b1010a1e8c16588a30f2e204c04683d92202185412747e9882e15e406282d10fd20b7c6cf8da381aa035c87082fd1ce1367e0c284170106115c1dd8a9f03a201dc02c8c6781621e8c451878b1723016472a8e771d1e09f489d47e9830a399a2bcc417030a1fa42bc8823a2ca399a3f4c0830efa032406a80cb01ae2a84063848d1ce20ae46f44579830a0e5c8da8417153e074403b805901621e8c45187970af11dde017808c8af3020c03b877d1cce0a6c14f82a10052087422a8e4308b2208c019808d1bd913061a183a0882f15dc0c28e9e87573a643a487450bf638a42ec8c6685530d0c726419782be063e1a08154830b01dc3be8059031e065c0c2808320c2126422991db08ae3a5422c8e65075a0eec746803505523a8417e8deb01960d1c16882e505de39d472982a7042e09f41478067221e1f5a1a3c49909821a6a154c07700b2035c24182a905a20b9417782f11cea394c742827d039e46ca154c48301ae1a6c34f86a10c5a12ac81889f6830b065c0c7807700b23a740c2849305520b4417282ef05e20bac73a8e531d0a399406a821704fa073c1a38e950756110c3f443ab80b202c43d188a3082e1e2c89d8e8c868f124c2438d9f16510aa66268185832e3a742b885791b46063c03b80590e5a3a8406b8481030a031416882e505de0bc41758e751ca63a14732827d042e073c59480b10c5a1e943d38695114a225435087d50f9a402c14a80ab05520a943358346830b065c74e8ea109021df43bb81851cca0eac0e791d687571a7c31681971d3a1df46fc8e8507562e446f390d1890201648684df98d3e18b424080d700ee016416d80b10f4a1e9c45288950f5e1f5440d844513ee379e31e8e9493ef016420041858d361a840cb8ea101ae063c03b877d00b21d2c3a38081229a0a6c14f8e53054208740638e41060a09e473a82cf05aa402c047818513ed1dde0cb8e9d1d421df43bb91d697233a7424080d700ee016440d88950f4e02c416c83511ca51dde0cb849d1d2a0ed405c80bf0902035c0c7807700b2073c1a48e6505b602c43d187a50f4e228c452889510521f5440d84010c5a1a5c35084ab08b2110422d845f05263a346f5856f8542439a1a4c059229a0a7c729821d05ba0d24720419780ee07442bb8b91017a031416882e505e2065c2b78df91cfa39a422b80d5075a1ddc6cfc62d0b771ab434a456f832e128c5c882eb05de0b9416880c5017a15dc0e8818f00ee16ec830845305fa115c1d68d9f21c212ec02c86950c5a1ddc7258e6b04fa15ba3bbc05909161ddc6f350e181aa032c6ef4de780b2452a6cfc57703a201dc02c8aa11cae446c72280cb005e122c13e91b28b770bac17782e505a2031402c8e5f1cda393406a827d0d5a15ba2bac2a5203915be10b86950c5a097459487cd0b762254404839e832f2e4417882d1018a02f42bb81971bf239f473f845308ae11641d691d0832f2e4417782e505a2031405e856f0aea15dc0e8818f00ee01640cb8d9f20c2114c22b8459075a0eec6f3862d0d2a1a848708e4f1ce23a4c745827d01aa122c01a91b2a1c3)))) (q (q (ReplayFast.packedGroup 6 0x206c452889510421e9c22380b108be0b646f082b91cb1130624180770efa01640e784c1236a02c43d187a5114622943c587af2346141c8f3877702be05bc85f8064a3cf06143be83a0a3471e9c44a881b0f4a22943d781cf0906061403b8059103f0ffc008819906f2063a260c1cf018a02fc24180770efa01648f384c10a0e468c05882db05ba394c722850b053e394401287a182ee055a3bbc6e30dae0d5c0ad44c18932073c06280bf090601dc02c91e901620b6c16e84c11c8a0ed415c829b07fe375c150881f08be1e843bb51e980b21e943d388a5112a1ebc40d818907fd479e24c81cf0906128c0c2807700b21d243a287470bf6468c05882db05ba13047298e451c3e0ae42ec84791bae117c67651a38932031424187a50f4e229444a87af103606244fb8c678c5a45d21d0c6e30dae0e843e9c35702b90e860e780c5017e01dc01280f501fa0a7c0cc819306f2468a0c4c1cf030a01dc00883b503320de426041858efa06140c483a10192034c06a80cb01ae47443e98c6705c642d403e8e2b23cb124406351d38f321fa21d0c18907421fa288cc5190bfd0e861d087998efa44da1d0c3a1030a1df40c490ed1cf50e863cc8189074246dc3f4479b81621e8c3d388a3112a1e2c40d8065000e0ffa1d0c1890fd21e6488c879b23c2474c24381850efa172c0c483a1017a0bc473f8e7d23c712e422943a18efa1a6c35683a0a3c30b4434d86ad1c9e0b5473851d9875a0ed440a8e98a3a71e6c88c81850efa1e642e7850700ee01648e980b10f461e9c45188950f16206c1ff83ad000e0ed440a80671cda09f472651d3831206140e4912305e2474673f90291c491e6e0c2877d0f32172c2e885cf0a0e062402c91d10fd20bbc3cd51d1a23206143be87990b9617442e7850703121fa48e2c48300b21e6c16882f105d639647248e69042e09f48cb83ff075a0ed440a8e7ca32f205c40e88a310ae20a43e784af04ba1a843168694a27707248498e248f37120c34d869f0d4218b43cd51198f320624818c39f0fd120ae81490b51cfd205604184568f37101481884ae8f3306240c28295893e1fa2045c02f076a117c045879b0f322254452881b105644ea0c4c1850312034c06b80d50fa60a5440a510785c2031a633cde92052374a40ac39f1d4640a471747d39c4640a473844ad9bd20ae473043d79cce0ae46f642958312035c8bf81848313061463382db06f212b421f849703120a541d9d1b715210a560418185092e115c1dd90611d1236741d6845308b210fc2d380770e5a392c883839f1cd609f410b803500b2019c3c5878d114622943e487d3102a097414a828f07ae0f64303867d054a161c1d95107887e2a420c4c189030a12b424b8c670906441c8db8e8b8106125c22b83bb0efa172c229839f09720b6c02c8e4f1ce23a2c13e803500ce1e2c45187c923b1441e0418185092e1df42e5845309723a8a0c4c1850efa12b424b85cb0ba2173c283808308ae0eec1d6845308b2418463382db039e01dc02c80b10f461e9c45188950f2e20a440d91d11d1200d40c491c50ee639ac2549107054e02323b9c08308ae0eec229874705c2379c06380e3041d06262568083030a125c22b83bb20c21df42e5845308b20eb42e7850718ce0b6c03b81cf00b202c43d188a310521e9c44a881b23a23a2401a87a5114a1dcc3cb85d1042e00540c484a9223112b60c2877d095a3a6c8cb91e0a31f0bbc8c7519798ce12b41bc844318813a6e3be847f0b9617440e7805907fa121c241906d1d3240a42f38c4d1c523a6c17282ef02d239b4726827d222301ac88881f6895b465c0c2877d23a6477c8db84ad23c343b474851df8efa436a256c1850efa474c2e585d118ce0b6c03b81cf00b202c43d288a50faa1e8c451882906f2169c8e28217052a110486d91df237a1a5435084ad098643da8dec0590c5a2ca413e91bca3bf0b948e9877d22d6436a8e9c49b093e3a5a8cbc18523a6465c8eece9f23af127c8dbc2ef2305465e63382db00ee073c02c80b10f4e225440d87a5114a1f543d781850efa11148db9196a3a7475c63382db00ee073c02c80b10f4e22543e691d31c9a39b413e91d9868602aa8ebcc6705b601dc0e7805901621e8c4518829030a1df48eb82e1232e3a7c24f869b189a172c3508e990ba212ba8cbcc6705b601dc0e7805901621e9c44a881b0f4a22943ea87af0f46228c4148379030a1df4222919721a244ec1ff862d08b2110422f8507238e24cc14985cf054202e424f809f1bd9475e0c291d3082e3a7a8e9cc6705b601dc0e7805901621e9c44a881b0f4a22943ea87af0f46228c4148379030a11148cb877d00b244ec1ff84410a0e0a542e78217093e39528cbc77d00b2465c8bfc491093e3a8a89dc05907fe466c2544c67839e061403b913b087e020c24b845308ae116401483bb18ce470c8a691db053e0a7416f82a11522120c747917f172200d48ae808ca387020c24b877d0b96114c21f911b090612e47304c67892e020c22b83bb00520e5c02c91c3229a476c14f91b505be319a8e8c05907fd470e3be84970b9617440418457075a114c22c843f00b2446c8e888171036228c44a88290f4e12a40588e6105a20d1c8e151d18efa01648cb51c58efa43b472551b7818a465e2e7850707fd452e3a487450936173c2e580c70a2e) (ReplayFast.packedGroup 6 0x9f48058de10ade39e2018c49901720314008818500ee1df402c8e571cb2391416b827d016238ec3d187a523d218b445188a50a0e1a5c3c587e70f5e1a8403382ff074200bc01882a11bb242946fa40118efa0bd40d582e1002211fc0458773239a461c3f48a9f030a1df47538379239e24c48a54773811611fc17083fd090e122c3b98de717a241b23b9cea11d321dcc2e5408b88fe120c24090c91522172c8c787731d2100460d582e10efa022c00881cf227642d441591ea8023004404581ab05c2459417a81850efa063c8c387e9103e399a0c7d1e709261274749401183560b84860808b03560b848b2807700221e3c3f4807700b206ac8b282e1011600443c79191016206143be818f103f0de449880c701e23a8a3c7c2f500b21a6c34f8bd10f1e18b473f91d905b6437a008c011011617248bf8ea68b93127c2498ea08023022c0d59165030a016440f91910fd201dc02c80b10f4a229441087d50f5e02e404581ab05c20614396818f06f2317463191c9033206543ae8e8f0022003c07d80f91b4a3a8c2e4828f1d3e0e3c33e866b2352111a40fc0770e5a12642498e991cfe368473083b505b60de40588c5d18c61e94334866b0eba22943d787d5104206648c28194811706ac170818500ee1df48bc881f039e44ec85a80ed23d6031c2e7852700fa020c4988e7b1bc239f40c1808a903f478c8bc81ab103e468c8db91df1d4d207e8bc81ab22ca01dc02c91a323de464405887e90f4e225440d87a5114a1ebc0c280770efa016475385cf0a0e207a8f7c1ab05c245aa8d1c1ab22ca01dc02c91ef232202c43f4917903560b848b2818503021df48d180ed018e45c449851a38b4e468a8f7c1ab05c245ac8bcc1ab05c21df41d49178a3c706ac3be82e1075131466318c570b6231428bcd1e322f247b60e787e8a2f3478c3f481ab22ca478c8c8807700b202c43d288a50faa1ebc05c82e1030a063c1bc8199001e45e28c2c4470b2e003c07d80f9230a0a3a8f5c1cf03a23a128f1c1ab22eb0b8431f9174851b128c3a4874503d217642fd828c93ef06148f483790b62318a146cc571aca357c146839b1cb106263d3889510361e9445287af21a227dc0c48e7ca1831df41d441ab8efa42cc0d54457a18202c214ac2d9015506ae14a81ab1cfe115c5e887e8a353165c80e4bd185ca2f4222bc295035639fc24987e883570a543be81ab08fe115c1cf91a921da473e23f877d0b9641b485f8e92a35311fc3be85cb07fa41b475190bf8106478a22bc457153e3a9a22bc47f073d06ae0e7829500ee01640d5917f073e46d405887a7112a206c3be85cf0a0e016485f91de8357115c1cf8e55039e01dc02c829508ae0e7c8da80b103560ff48d44e8981e23a228d4c1cf00ee016405887a5114a20843ea87af030a3a8c0c78a9101e20de410b8445088e24c40ca828f08b2021c0d182a1014237b20d5d1b5052a1b7c36b864f1d2e1e9445287d50f5e073c0c280770e5a3a9c6d28ea3031e03c41bc821718ba318c0ca8199051e316c3ae91cf01ee03ec07c82a1071e19f4317901d1bfe06ac8998dec88af0a5422b91b52351479e74b848f1d4546a672a81cf00ee016405887a5114a20843ea87af030a1cb47538da51d46063c2468e9f06f2130610b844518ba318c0ca8199051e111c334866b0eba165c07d80f92309115e06281cf052a01dc02c84990926127474c8e4f1d260ed416e80b10f4e225440d8c6708010a562608457052a40c28c4c8190fa7229441044c1898211fc2418481073e2a42260c4570efa13041cf91b521da1f4a744c08105be031a3e9c77d0b9e141c1cf8077039e016405887a7112a206c3cb8e9688a7020c229479780b242fa260c457093e46d472a8077039e016405887a5114a20843ea87af0f46228c3c5849f0936125c0c287971d221f4c26084468f2f01dc0e7805901621e9c44a881b0f4a22943d787a311461e2c0c2877d0f2e0de46f2d18903311e5e03b81cf00b2063c058445780ee115c3cb90c91bca3a1472481d10fd21df4172869b0d3e0c143168e5905b23a22864c485090243226f2c797073e46d472a8077039e01646f280b09d4b0d0c1314de58f4a22943d787a311461e2c0e7818500ee01640c783790332000c6f24e8984fe38ee02c80b10f46228c3c58067000a2ca2182c08105360c14063479788ae1e5c73d849d0fd11e5e23f8457030a01dc02c81cf0f2e46d40588e551c761e9445288210f5e073c23f80b9017e061403b8a91031e111c1bc845908b6117c0ca8e8f1bda068c027809c9c771e8c451878b00b2001c6f2c27f00cd1e5e0e7847f018a02fc03b8499093a3a4472582dd01621e8c3d288a3114a1e5c3d787d510421f4c2238007088a397415c829b1bca0a8404647d385ba02e405f807708b2116c22f8e891bca0ae40278e5d2352027a260c1cf00ee0164003844500ce397413c91631c75115e260839f0fd213041cf91b5090601dc3be80590dc61b5c0e780b10f4e225440d90bf0a0e3a940418457004e1f4a8ddce450572375a752c483030a46ec3d288a5104201dc7538e9f0a16111c752845b085e3a3a8ddc3b51d3d468e25187450e9217ec0c28ea71c5e063c2ec91baa17f0ffc1d683b5102a3a7a260c4c11d0a39240e887e9018a120c0c2807700b2126473e83b5217e319c86850bf9032)) (q (ReplayFast.packedGroup 6 0x39840d5c49323050626072809a80cb000c03280f9236a00440018ea300ee016405887a311461e2c2158b9081f7016405887a311461f9c13e91bd227d0196001806501f3073c0e491d123d5019603280f90022464c018818500ee016405887a5114a1ebc3ea80fb1c920de44988199032a003c0d1828f05420a9c1518dd721e238c207dc7a7112a1f343d188a30fce124c02c827d228503e600181851cfe022e1bc8c3880cb00c4001801100ca124c8ea91e11cb2073c0d540658062000c7278e611cfe0b7404082eb0536073c15083a08063004473b8799002239dc0088e69039e000c738849300ca45941778031230d019600180111ce2124c73481cf1b32061403b80590e5a3a3472380b10f4a22943d787d51042019473590cb1b4603e472b9167098239d2032c0111cd2073c0018e7123aa00c60c48e56800700443be800308fe120c24090c915220ecc3cc90cb21da120c2408a91219206147258e7b1d2209f48ed808b2385000e0188437000500268768e74800700c40019165232201dc02c84a300221d143a386bb01f61fa40e780b10f4a22943ea87af0f46228c3c582fe8007019401880090efa3a5c00190cd23d5000e01880030fd10d26150913c80070d240408031236a01dc02c80b10f46228c3c5800901f62a4472a827d00ce01dc02c80b10f4a229441087af030a00b40038003005e111c0c983a11bda11640d182a101450d2601891b5069203ea032c0fb006211148b291910fd2073c03b805901621e9445287d50f5e1e8c451878b22ca0192222c03100123a5c24d91eb006203ec8da87e90062031405f834905360a8472a83a180ee016413e908c869301dc02c80b10f4a22943ea87af0f46228c3c5806580620604733917100c903ee00880311ced03e63be90cc80631e640048011030a01dc02c872d00620d248b291b720b6127c24c849d23d636747488e951cf6397405883790f4a317463188a50cd219ac3ae87af0faa20842228199088e003c07d80f908ba15d41474349801200c43be83490742073c8f58449a19a39ea1d0c00900620d24008818500ee01641d08e7b1c9241846d1827d05aa39f472c80b1042e1e948de88a50d3e1a543d78821017a02dc350900b05420a9c1518de11c6e013404f809b08b2068c224828b03290e86004803100ee016416b80b10f461e9445188a50f161ebc3ea83a106f201921d0c01100ee0164004803105ae02c43d388950f9a0d240d582eb1b461a7c3168bde8693004403b8059018a127c24e91eb1c9639ec16e827d01621e8c3d388a3112a1f9c3e683490c5a443434b43499c9601648698bde806300440c2807700b21cb47348e6b1b32073c830849d1b4639b48c78e5722ce391c746821718ba318c8de80b10cd6316c3d28707114a18cc3d7886f033222ac07d80f9111900260188437006247b401887e9006200248b2919100ee016405887a5114a1f543d787a311461e2c00884a30e8a1d1c35d8e7705ff399c1bc82fe80130044018800900ee01648da834923da02c21a4d1b50f461e9c45188950f16206c3e687971cee141c3be80591caa09f4033806b000a057c12d834102b500c6004803105e2448a018c011001246dc3be8031039e47ac2e785cb0a0e17448e24031802201dc3be80590062464c05887a30f4a1e9c45188a5112a1e2c3d787d510361f340c4806506f2392413e80ab00ce01ac1a0800702be0ffc283815a80cb061403b805903320bfc001806700ca19841b58c60831301dc02c8011232602c43d3889510361e9445287af0f46228c3c58289030a1df48b38de48063004401881891d1a0b5472441898062002403b8059016206ac8ed82eb233206220d5c07700b202c43d188a30fce391413e91411c7500c60088e691cae476c1758579035639d2004c03123da004400491650062411c25187450e8e1aec73b919100ee016405887a30f4a228c452878b0f5e1f5473382ff06f21fa217fc18500ee01640cc8c5f0006003c03382f9051d00c600480c50efa127c018909323d500c6062877d0752126424f80090172031405f8011030a01dc02c8031232602c43d187a50312228c452862d10521ebc34b91c70d4212bc255845905fe3a74742845f06f237ac0ca81a301390bfe2ea89f71d0239f422d842f1cf100c624c849f00124594008818500ee016472c8e651cae397c16b83b501621e948f488a50a162084731844708b610bc72d4009806247b4008803100120bfc1448e771caa01dc02c80b10f4a22943d787a311461e2c0c2818104fa019c00187e922e20662004c00923690bfe3a3874b0022031405f84a30062399c14d829f043a0b3c01483fd00ee016405887a30f4e228c44a878b103639dc17f84a11caa3a7c13e8de285ff11542368b90806303143be849f00620ea48f54031818a1df41d4849f018a02fc008818500ee00c47298e751d0a09f41a48e6501170de456040318932031405f801100ee01640458031053e08740d58e491cd238dc16a827d006646ca0d5c4a30022061403b80590e5a3a348d880b1076a1e8c3d2818923d2228c452862d0a1e142c41488210d2e112c22386a10c0e19ec257866f0b6221d445b8661112e1c8c6b9408b893202e406280bf002201dc02c919301621e8c0c488a30c5a20a434b86a1095e12ac4fb84591c9239f4734845f08b6) (q (ReplayFast.packedGroup 6 0x70c6f88a23068646ec7288e4f1c3e177c52b845f0551105e07891e4860b018407c808105be0a7c247844880c303e404082df053e000c182849f093a01842478daa80c303e4182849d093e020416f829f000601842478db6860b0b7c182869a80c301dc030818501f2020416f829b05420a7c15c91630512436420b9101091e063e001818f1b75123e01286e30dae1b841ab815502ba05e4296418f800636c46de8daf1b4e0b7401c845f01a20236874808c81f303e403091ed1c3501860c78e0b082e01820c7c41723d50626219847281f3062407c8e1b031e123a25ace851c4a1d243a285fb1cfe17646af43d79d4e1d243a283d6891f112424784ada09242e485d448f88921fa42478e9e8943130c2ff448f8e921d1420685cb0b9e146421c85fe881b1d243a28ea70aee10e41ebc5fb095a3a8a0c7c0f90892063c1eb840d08920f5c0ba80b90942170410641ab868639520c7c0f9214e0624224818f21da12440d587e91d460de486c847f01721b8c36b8e551c5e085c06d80b10f4a22943d787d5051e0a845c2819101ea03dc6ff817106ae05520c7c4a107fa123c74f87450e9217ec7538577031e1fa4256c37918ae176471744a188721282224c0031b8511160ba854d04190f5e0ba877681f303e41cf43b39d32036c71443a19cfe036c7124347800636b406d8dbc8313062473342ff9cca0bf62bb8008836b010c88e4189873e397c7038e590dc61b5c24f8e650aee06220d5c1ab05b60b6472441ab888a396207dc341234a0aa42bb83431ca503e605c801185ca45b2001c003072e474a001c00300224522052c47f090e463c73d40118022029417f8499236d0296008906101f2000c3be805901f602940568061092e173c40a8507075a0eec84a8e0d1c12383c702803504fa06ac03340fb81f2004484a8e8d05fa4184001877d00b212648ed8815004e0eec5b58e0d1c12383c70290a71c0e00d406a827d00ce1e2c45187a30f9202c486984830c5a16ec709406b80b2057c0aa83412256096a008c2ff002246dc035801101f2425474680030efa38447078e05219a000c7078da31c0e085c03d8e0901aa018470c90c701f501ae84a8011000638448db83b5090e03e40018e0905ae03543be8e0504fa448c1758e07042e06d42e785cb00d6153470a406b8efa172c2e885cf0a0e000c02c83ff102e465c4518e130f1640a403581691c0106d60018e0504fa448c1758e07042e121c03d82d701aa016403080b116521e8c31688a30d2a1f9c886401181f242540084031a326416c72b40118006127c0308493036a127423f80b9018a02fc02c8e091c22384c70782d700f600c4008845908b6117c3168e0d1b9a013c04f82a1224103e607c82ffa12a0bf60018e1a8343143c286901c81f30d1c172916b030a000c17e81a101f10bf6001849d05fd0686001849905fa42540d091650006127c030847f030a06d41728e0705b60e820d0c00309320bf4001849f00c211fc05f82e50efa0ecc0d08025053e0f5c16d844585ba39121ebc185036a0b941d043b38006127c030847f030a06d41728e0505ba0e866338010868f000c8a441b580061df406980cb01ae38ac6f481b51c250bfe84a8e0e85fb425470841ab87fe06563bc878a830b124c5e840f9a12a384a030c1d3212a3862018c07b00b20044058862d0f461a5c45186a1213d004602c807b0efe4342001c77d0006032406a80d7002200c48708e7100fa10dc178912c8063004400180d70196034c064877d05c642d47158dd300fa031c24984368023000c06a80311cee00c43f480f906f21df40c2800301ae00c475180c9002224c4883849101a638bc7538ac1091e1244001818500c226ac6b784b518a1004601880110fd103e600180d501f200c473b40f98006032c1eb80318062124c5e8800301aa061473491a50efa00c42498bd100060324870807d018e0bbc8ab40318006035c06580d5019206143be8e711cfe37a425682e506f201f4063849f093a1724560800301ae034c71581850e921d1403089ab1ade31442b385f48007000c21b87990007061407c808b1d0e065400182ef1899000e018847f0efa000c00891b908923a12008c1850013455c8d24003832a002407c803108fe1df4243848b00063a1473e90bf0b95000e018848b090e000c008818506f206ac7458e9a83570a243a587471d3a0bf41658deb054e2d120cac0f90062000c3be8e7f032a3a4c8308e99091243da0cac03108fe46dc001848709163a647458ea0801300c423f800300221df4738800905de461c1a384871cd900260088e6901f200c43be81951cd6432c2448008832b00c40018011090e122c7368e8b1ce903e60c280f90dc61b5c3f48e67010245340c4c357234903e601880651cb203e488d843f091215e473240f98916439c8e18e6480cb11fc8ed8da3220100c601884370f3200c60d587e905fe06ac00180f900ee0164018801100ca459482d80b10f4a22943ea87af030a0de44988199032a003c07b81a3051e0a8415382a31d4637fc6f68e4300a2062217fc1ab104601920d5c00301f201dc02c8031002201948b2905b01621e9445287d50f5e0bbc17f83a1035639fa1d0c2ef0006061403b8379126206640ca800f01ee068c14782a1054e0a8c6268dfb1bd238fc8db80510172026a17fc2ef22ca) (ReplayFast.packedGroup 6 0xde4751877d0f4a22943ea80fb042e395207dc0df008601f43a48747051e0a840c440cf80c200243a58e770e8e0b2c733842d00ca018474680fb0922172c2e880ce81f701840048e771cce085c02d8e8d039e01dc07d88a50f4a15bc75140fb86f201dc3ea828f054e37b2032c06100120aa418282b901163a3420e83d71ca500260308e8d039e01dc3a5874701f60a2404082eb05360a7c150821d059e1034070841700ca031c0048493093a39347368e3d1d32436413a8574882f03ec175841680131d1c3a5806101f60204175829b053e0874167840d01c20a841448e8d039e01dc03280c7093e127486c85bb001215dc2e4912f0aeb0374846440d81f60bac040829f043a0a6c150828900c23a340e78077081a39347368e3d1c52016c13a80d900ca4232206c06101f60bac20684178186448a206c7470e960204175829b053e0874167821105420a2474681cf00ee000c032840d093e031c06f85791b6910363a28e8d039e01dc3a4840d0af2037c0638493093a17ec86c85751c9e387c20b8e528aeb01dc0e78e8d0aea1e9c44a87cd0f46228c3f38ea50c5a1a5c35082fd1c5a390406c8275060515e60018db1220a445402d908c881b000c3a487451b6a388c73a80df0aee031c24985fb081a39c207dc0fb01860304891442da302375a182c3050af10aa67228305098103ee37186d701f6397c1bc835705522fc217fcc39188e1d243a28e9d0b7216b461b8bd9187503ee07d842d05fe1b4c004837901de31042208c3302ea440a369d0290006409400442ffa0520bfa216c0fb092610b47228379188230e422085771866394c25c85ca885b018407d805b060a124c2e5842d06f21b4c004472b858e027a216c4930b9617447468e571c420364004842d0da7310422084b9186510b60e78077031607d43df887d0f5244a405840cf80b61d2c3a487470596070406786d30e560de461c87490e8e31042208c33085a11ea395c0032302369a369c3791c46377c0d38a2e819f073c03b8e571bb238840d380cf088707d45258a430f7e110c6a945e98f5202c2182c05b00c23a340e7807705720c141bc85bb001215dc71680d91882110c05887a910fa202c3bf45bb85fa39d2182c08509462a8400442b98e961d243a382cb03820ae41bc8305187215dc8c08dea860b388c6ef8e75034e15dc51a42b99bb2388473281a70aee290a045c0031b66409404540fb80c23a340e780770da61b8c36b874505720c147278e451c8e120406e837901f615e424f85cb0bd216ec3bb82a106ae1cac496908d17e21d761b08c448b77391c7228e4f0e961d243a382cb08f2375c22f82a7168515e617e8e5281f70c1472283790e921d1461c857701f6394a182c0610572016c18285790eba16ec3b987768eff0d0c8cf477d8902442a3bbc04300fa039c3a487470313062404f4773842e0de474681cf00ee0a8414787d5114a0d0c403919e8b77127c2e785071d1a073c03b8e571cc203742dd475d893e173c28385cb0ba2169c02d8e8d0e961d243a382cb08f21d741bc87731ce237a41538b47168a11045a1477380b6073c03b84810ee6377c06e80b10f4e22545f590f48ee7120402d81cf00ee034422f902e8ebb127c2e785071d1a073c03b8e571bb2398406785bb890202c487687a71cba22545f5457980b63a340e7857905fe0de410b82fd1d42120407380771cea037405887a5114a1ebc3ea828f0542439489981a31bfa064607b81908af31d2c3a48747059611e42bc83790eba16ec7388ea1054e15dc5a2475d85fa37aa2ddc45f1686312415385771ce915e637186d71bb23994730857708be312467a839906ae3042182c06105723a343a48745060a03ec20ec05b039e01dc2608379042e15d43d288a50faa0a3c150841c8aeb15bc7388e2b1d4203648bb456f890202c406e80db1c45107602180df00fa1d2c3a486d70e8e1b84872809f037e11cc07e81710862107485b44c18e8a1d242fd8e211cca398420bc577081b176465143058e8a1d2c3a4874708f2070407d830506f210342bb8c38860b1d143a485fb1bb238847328e6108be176463942b99d1a073c03b80031b6236f46d98db500b603742408379042e02c43d288a50f5e1f5414782a1054e0a8c6d38daf00fa013415c913301c236a404d80f70346064215cc3790e921d141cf80fb893e03e62e591190b9d018603080f91c360bd48df40f981f6000c6db842701f103ee07c800301f6109c6dd40fb898203e407d8423089103ee03081e503ae130407c83fd0e961d243a39157082e0ae423c81c101f60c1220bc4171d4e0f5e2bb83d6898346bc0304305a34a0c140c58a22891f159c2ff44178e8a1d242fd8e611c4237dc73285d9184635941cc8c56881b37ac7168ea1034e117c518439f8e8a1d242fd8003204a37046de8dad0bb2315a182cbf717ea11045f940f980c203e4061903081f303e403080c3073e063e21c844881f30184061839f1d3e0184061839f236a41b486c80770dc61b5c0eb81e508921034733916306ae46942bb8e411d4238b415c8deb08be034401c90ea80c3018470d80f900c21fa207cc06101f2109c22440f9839e01dc36b806120da436407c808105be0a7c012829b05420ae48b182890e961d243718747060a105c23c818f01d2031c1ab815502ba05c40bc81750b82))))) (q (q (q (ReplayFast.packedGroup 6 0x86c8e041859c1203ec707805d05de459470390a71c060a8c31f912080c3003c00491751c35003e030800f000612b46db40a585de022a030c00f095a0182045c63f04e1018603083790012112461c800323ae4092030c00922ca003c0018db300c242e482440618006459485d8db28063075c063400f80c239f40049165214e003c3f48e691c4a03640e4916500620bbc07d80a51cf601741da80b10f4e225440d808b0926462c34f408b814a38940e48e6901b2459401880fb1cf6017405887a910fa214c3d288a510420ed472c8d9b0e8a1d243968e7f236e127c2fd8e850aee176425a844718ae16fc334866b08ba0dd41bd81a080c300248b280611cbe0de48ee82fe80c30024045843900c103e610d824e80c300240078745011645940308e6706f2094c0c2874901f201c40c4914f0bfe415a07cc7490e8a02d405c80f8831341b48b28e6706f2073c038815f02e224b473b8e2f1bfe0694857418583121302030c009001e022c0e791650062429c17780fb030a124c34d869f0c5a01840c883790356094e3a48747008a010c85c80491be211ec51a8a39088228c20d5c0eb00e2130c2e2814b0b95064672b8e212202397406c819080c30bbc249869b01d6128c8b282b9010a01f402180c703564694550837900c231020d5c14900e1061600482ef001e1d2c04591650e921d1c8db80bf0172127c15c80430c7e09b4219821b08e61caa045d1650116475c2244061888212ec619400f80c2003c3f44061801e0024224818500c21f2c71740618d7201820c2c00922ca429c0078449039e46444118061030a109c83680b100ba3a5a0c2c0e905c21e9445287d5060e0a848ad82110cb209b2030c0e905c20c32007c06100120b840018185093e03ec34d869f0d4218b40078db71cfa38940528e7f074239ec02e83b50802205c4518829095e12ac2ef845b1d0210c473c400f80120b84030849f0d3e18b434d86a101f606148b290a7039e003c72f8e9907663a4416d805d090602c43d187a711462254414881b095e466c202400f839e00241708061093e1a7c316869b0d4203ec0c29165214e06ac0748253060e0a8414682db06f20a3c00782931c56389c06883b51ba610048a888191c3a229410a87d522b50a4e16d82a1030a03ec12982e10d3e18b417a80db019a461c14d83b5042a456c3ee916f0801003e1bc82db0542094c0e786a101621e8c3d288a3114a20a43d787d50526456c0078005042a0664220808d09560a6e71f82bf1bd10a3e24f88c103ca441a146c25322ca38847308e5d01b601741da8401102e228c41484af0956177c22d8e630862396a129c48709023a4a0d5c0031b660d1c6de8db905b612040c8c05d076a437a030c00922ca429c8f580611cfa3a142bb87e91d0a12240018db701d238948b2818501f639fc1d08e7b051a176402e83b501621e943d488a510fa208442984470b7e116c2858e791d0201240bc807080c300248b280611cbe0de474f80031b7603a474e8e290e921b5c3a286e1030a03ec2fd8e990756176462b85b918a614b40bc8071008a010c85c8df1146d0186004916500c2399c0c4c3790311018600482e122ca061403080e922d903ee24e918e80c3000c6d98379073d0026004806100cb000c2568daa80c3002470880611c163a347048e010322386c7058e0500ca120407d406581b2072c02d807b01621e9c44a881b00ca06aa07dc0fb1c2506ae06c81cb00b602c43d4887d10161e8c45187e706060c0415081ab1c0e020480d41ab92da0a2c1ce8c4304b2196461f4065893e1a8434d8695018218b431e85cf00ca383a0c8c0610012382470080d91c16072c702805b1c2201ec74686e30dae386486380b10f461e9c45188950fce1f341ab913106860c0c49090d508ae1a84062862d0d2a386a07dc003087236aa004c061001239f407d87e903d2392473480031b6e06440ed91d1035638dc02390ba8357127c2e785070b96174406e848105aa016c109827521da39ec1da919707fd064637186d706ae064400184391b6d06460018db701ce1d243a281d702ea056c10684450be903ee00480611cfa1fa47348e2501b2072472482d500b6000c6db807704f6064474280fb087239fa07dce691c4a03642b787a30f4e228c44a87e7103603ec181419180ee12242bb908d127a30e465482a10516406c72c40fb8902127c350869b0d2a0304316863d0b9e39ec032c507219d00260048e9f0012018403280fb20523a340e780771cee3954751805b0902037405887a50f4e229444a87af0faa1f340c88081035609ec129834904b506460018dc301ce073c03b8e6722e2085c14782a1054e37b48729133034606446ff41f58936193a07dc00901f63a7a032c0091d3e01940f280fa831330e42bb8ea680cb002474f80610012019473b80fb031238bc7468e5500b6036404081cf00ee000c3a487451b860a6c2e585cf0a9a17fc0fa87bf10fa1ea4058848721b507d62e880df008607d40d184b901390a6e02d8081018a45fc14d82a105762e1c13a8e4283133a343a587490382033c06285cb0ba238bc0e7807701b206246eb81a711be110a0c4c1cf00ee016c22181a71bd903ee00482fd1d4d033e040874b0e8e0dcc14d406580c2002474681cf00ee0bcc73b80650892033c03e80df018e124424d90d91cce) (ReplayFast.packedGroup 6 0xe0c37e86dd17e604c419b822f1aa60e241c38a3f1446290450583170996091462b8a469aa728bc117873f071e2fc45a08245157a30f412c860318be318a633c8370d9e318e301861a98c3132c29884ee98bf18d462ec5c910c531262658c4898b722e430188650c35315e39f873b0e72313630190f297eb1c441c186dd17ea0e246268bf31491314e2f18c518eee22fa626c385175d3126298843109de20d445d4bf78ad216742fc4bf58e2230fa5f9c12906712fae2cc875a97bf16641d0414381fe066a09ec143003204f25ecc3e707652f4636d906e9723186443cc7a710f12e1e26087830d511e963d28880970b039404f4b778dce0f5a5a3c7630a012d0e389906e965316b42c285e2958320cc43286190d9213b2550c245067919c627e862b0ce12a7e1f68a9189aa0eaa51cc3ed076512863b584a0946f13542064a3586320cea4fbc559074126ae1f983d692db1d0c280492d906a13ba46fc3cd0c312306306860b0055229e29e84ef09da043c1e681c508fa07a425185e48407161c45341fb840607ec06348b782561032459c119036122c62ac85f4915f360439148ad862a0e02455c135067d22a609a840c914f13342c048a580b6207486e909d21c6002c12e48a380fa0384063424b8032092a44ec6350e56115244ac04f0139224e22988150776083a0cac401032a019a448c6fb0dee0942447c59d0389223601a8401111706548ca48879efe3d3c0d48f2a90fb010c04e487b820a06f243ac1dd033921ce349847a8bfb159c2fbc5fd0e9e17da438c15502ba14640bf486d849a0e4c324c24d049e0c6c19c46458c8a192437548698c261baa433c3c507861baa42fd16f07fd217609d885787260cda429c59b08e5212e09f85a1038121063d988470af520e610991a12142096a417c319066d20ae07891a6904f126c20a48258fe20cc2411c1e502a9208600c8070903f0d0c14a41f383e61ef48879194901f167c3ad479d81121e742b781f28f33079c407423b842a0a443cc823a9037151c26a908a9033177c2544817875e0ffa408c0fd02b90d4e01781a705710d361a9834d0dd5203e1789044901b12442e646b78b0e15ea359c6b70d661d6a403c7970f5a1e2c8b788069017087c127480780ce001c1ff42c9a13a1e4c8d642c585921d5c16248058cfe13fa3fdc04d01c20b0c0dcc1b901351fde827861e8feb443c8d647eb817a0e8a3ebc3bf077a1baa3ccc7990fad1fa6073817b21851f9e28087770bc11f9612d909d0f26019a3f1c15f23591f860ab871b06ad1f663ec917d07390a6e06c90ac811b016414d407580ea02323eec05b1651115e02d84568fab1cbc87f47cf80a640f23b8c05d0ee11f36096902c8f9701e48ad47c981ae12a23e3c72f21f91f1607690368f871cd489a47bf8e5e41ca033c05900cd018e02c806280d3016403446718e6219c2339c7310ce519be398866e8cdb1cc4336457f8e6615fa2bdc7330af51876377861c8c3f1bbc30f425b80b6096a148c0790521064e03b8192833301dc0cc440380ba100a200c05d0801022603a808887ff01741ff440780ba101a202c05d0809097e02d825e84c7016c131425d80b60972130c05b04c1111e03d844686631bcc19844f38de213ca278c6f109e113be37884ee889701ec225475f8e5e1d7a1bec73506f9160639985808afb1ccc2be47b98e66403a1c0c73507010dfe39a837e89db1bc427647618e5e1d823b2c72f0ec91ede8028a4c8c431bbc31046198dde186230dc6ef0c351ece44e888e8f5f227443847a9913a1fda3d3c89d10cd13fe45584fe8f4b22ac3f047a391561eca3ccc8950f891e5e45187ea802b228c00a478f902220123bfc8110fe91df640887e48ef720443dc477790be21723b9c85f10951dbe42f88408ec7217c41c474390be1eda396c88710f51cae44388728da7221c41346cf910e21a2228c8b708a118ae45b88748b9322dc43645bb901e20ba2bcc8570f8d15d643e87fa8adf21f43df4505914a1f0a281c8b30e851406458874289ff22a43a144fd914e1d0a260c8af0e8512d64568742895f224c367445591221b3a228c88b0d9d00563b780148573034c02c82b8888b0de40e782db07390a5602d829483ff16840ff44438e664562218c72f0ec510b638990888533020414c40a380fa028a04fc07d013d0cee37d833a867b1bec19e441d8106114220bc08308a90a7e040829e853b020414e440d8df213fa04ec07d0139026e03e809a814301f405043d78dee18aa1d9c6f90a090eae37c850087431be427e439f8df2140a19cc6fb06710cfe37d833e866f1bec19b419b80fe066a0cfc07f033d061621f818486e702046f74003800637021a4c0031b7d0d1e0018dba860b000c6dc4301800636d217fc0031b650bf60018db085e7000c6d642b9a2c2018a154c1d702de428a14dc5df22210a4e44387e2837b075c0ba8154837706f43ac81ba851f0e44146c693058d094e16b80d905f506ae34984728343076c2e7419190ae2032055c2dd00b6073c8cf80ab0f9a225440441898b622dda0c2d033001103ee40788248163011c8314065808a4552030c4bb08e5002684a8008801f00543bd87ce801300240078e111c3603ec7078487076a01840329165214e382c70081cb01f6383c02e8e0705b6382406c80b10f4e225440d82ef030a)) (q (ReplayFast.packedGroup 6 0x69c0d48f4091d7230c03e80811de2069478948e78cfa2542471c53f118f133427748c5918a238c463811911a1238e08a81131229231646288db022e238a472c4cb0a6a13ba425c6050516110433947eb80fa007c00b807f109606ea1a9c07d010201fc7828f69054e3daa01bc353006e1fac497801f017605540ae80bd0746239231bc6370dd523964a480bf017a02ec2ab8b430ed21d9c2e5869b1252243447288e711d616b47f7492980fe3e12492c4c10f061a92490c557168524360c5893c920b13043678618918701f4040807f1e123d8c0d68f36806f00dc1a9c92f06a624823e3d0fb0ec1063639a83871b7d01ce03989690d06242a039c6770cfa243201bc9210fd6238405d80bd074601cc3f5892f006e24f20a0c1410f8d00de1c483170b06007c05d8155010601f403f818b1e163dfc1bf8801106a37c40c685990b3600dc49c8937021e133423084f0831b01f403f8f0b017602cc105893f1eca06b479c81730262063449c4073803e02ec0aa80730aaa0572039c0731279221e7a881a91e5905066eb8f4303523c52039c0bb003e05740a08a370fd624bc05e83a3124200de00f80bb02aa057c1a988e10316162c1c48705062e020c03e8073010201fc443837f1e723dc47858801100600dc0d687a90ee63d941a589391186412416c84cd1d8215f44a580cb232a12242de8b8c8f8f37647b2418d8b0a01f403f84cd0a7a13bc7b381ad1e19050605d80bd074605040c68df10722242433e8942831b02ec00f815502821d443e3414182821d340c64141810600243f58141003e02ec0aa875b0cea1f1e3e381311be11f1e49e82a9021e1fac497892111c21bb439a83890b1624e426687c71bde24b23e3c5f91296169c1cc87c68283007c00b86fb0df205020c6c18d127a1fac497892111c2062c05f80bd00fe24fc3b5894b0d360e647c2418d803e02ec0aa817105521fac4978905026224840c6893c92473e047cc81a71e5906360af818d06a70e644a5418d80fa248c0c6818b11c614f47cc8f2d1dc60d841a949238ba201fc6f78f80920b244c05d801f02ba1fac00b814109aa0e84087892f120a0d7449249058dda16141ae8315070a1cd403e808111ba062c1f383ed124624a43428501096a1d0c83381b10662021c11782cd12091fae497801f017605540ae807d00fe37a46f68dfb0fd637d43a787511bed1fae05d87ea9bf701f403f87550eae37de0e082a9038537d6041800920e2020403f8df10df60e4c3ad8df50b4637bc49b893d128611047e88fe306f23e226fac07d00fe167410081c09be324841ae89129bdf24fc29e89389bdb007c05d81551bd205746f787511bd937be00f80bb02aa37a40ae807d00fe37c41548def038537c600f80bb02aa37a40ae807d00fe07046f7c74f1bdb2d0c4a44deb8f0e13ba6f4c07d00fe05cc0bb81ba9bcf1ecc45d4de58f061302496c92d0969378e5a384ec9bc31bb439188991bbf219427f86c50c35376679c81ad1e15375e0d281a71de9374e0d48f169b9b0b9c111826c9b870b844424dc1809e027a6dfc67d051613f4115c7fd06f908a6114822b0dd536f642288590bc536ee03c82d30f5536e65c28395013936de03d84890f2d36d613c8213047136ce096833e9b631c1c3b04daf804e3124801813a9b5b039c6d5c04700e136a633f8c62916b22d444b43c589b614941e286ea9b4f102401548a98b3a151426a88a88c3f181430f4da588be116c77b4da38d4e36863c1889e9117222c1ff4d9d81de038477e4d9ba2ba02226ccc7770a0135be04082e9018d042e0858b6a9aa701540154c498c1e1c643754bf7817202dc34d4bf587ae1a3c34880a285230b4c10a82a3052121260ee810502b91cee18c839306710c3e3b988bf10921cb433686c10ebd0c2618780b706111ce61458fce8e4f168c04c81c48e4b0e0c36e8bf506721c9c1c28bb70e4a0e141c486dd07060ce438a87130e221cec39c86fd0db62ebc5d38a13172a2eac2ce8399062e15a43b482010bf210342d38ba50f7e132c5d888b90c0e46aa392c3830e2a2fd436e83390e4e0e241c28387176e1c4c39f86fd0da21b5c5d38a13172a2cac2d88399086222e445f8833108a1ddc5fb87250eb61a343498bb31aa62e8a5fbc7410b42168c5d28ba318922ea2393c6dd07062fd419c8c4717321c9c61d876917ed1c9e1c58b41071a28bc3898c370e7e0e0c37e86d10dae1b6c2d8875f117222fc41988450eee36646cd875b0e4e103461a832d1add366e34686931886354c6194d998e8216842d18c35186630e4624c4cb0a6213b47ff845b0bc12fde36e838317ea0ce45cc838b16820e345178c470da21b5c2ce875b0d1a310c3b48bf697eb1c4c37e810f1892311c5fa838d145e30dc0958c351ade30ec3b48d989adf1d0463085b11add36666248c471b322fd46218bf7871a28bc39f86fd0ad216741008bf70bfe169c251906497eb2fd46248b989b332fd46248b990ece3124623810f0e261d041c186fd0da21b5c1c6838b145e2d0461b812b0d1a30d43ad859d187230ec2d48c611adf20c4804875e98932fd46244d53894e4192624c387070a0e2408787150e261d0439f83830dfa1b4436b8b2b172a284c5db8ba7073204ac5d28c49175615a43b4859d04021d6c2fc85ff0d1a169c251906517652fd65fa87150e26) (q (ReplayFast.packedGroup 6 0x19ec33c8d02a1ab039404e4a598cf619e452c50d38ec613ca867c35d181943365ca83611545432e1b38ac690b316c442c8c60a193130c2fa4b47968e13ca863c8990a661c8a6ccc5b11b31430e39886050cf24306827861aa16f0bc435d44698b3e11a424690b7074142fe21a83a0a16f135c40a50b5886a394a857c7090b721f52856c815091a11f278acf15148d34d62d88d3497cf1bb43778be6a08b03040619044a1570e1462250a786ce2b32852c36715b542861ae8bfaa13f0d745ff509987d2394a844c6f50ed21d6a2f1d0890bc5424e26d802aa11307a408787269e27128c72948a78b46226445088330eee229a5f4cbe91e25420e38b852ca0e71c4c296506d84ee18d2831d08f0c39416e3b1886aa08b0a7c0148814a06740cc5da503d8aa214b281bc6cd09dd40ce1c68a4ea06325b40d9502f8c0619fc482502d90ee40a644086a4a04b1c1c3af42759b521a9c13a8634a0371c4c2a9852ca01f03c4186500b871a2932688c5ad0b623442802c4dd0dd53ffe21785f49a8716e46a14fe39afe16b46b64fd186c22b527e7c67919613e1600e82509eff1dac2fd46d18da21d6a456c385115919c633b86709ee314cc2778f6b8ec622847084f69883611f27b2c4b90aca17d27b1c8a10e453d461fb8f4f848e0f5a7a0c6ed0de22f2a79cc3e907ad3cde39784ff1132384243cc8790c353cae1b389f89e4b33441b38ad49e3322643914f1583de26da789cb991e1b0e2450949c98a6e2722785c67719813b061cc87c313421d825f4c385071a28ba338c7310ce12f8e5f48be30cee2f925f4c67f0cf22fa2711c59d1c4521c60f28870811b035c0464ebf8e0e18ca48ac91d12293a8633f8ea08c3f19e430f4e7d871239f2471c58711c506660e881989c371be470d430f8cee0c3a6dac0331b693ae6078917a895b425425647cb85b61f2a4fbc59913ed0ade02a82b69d6f07840cd4e538b46394a714c1d71c513ab633b8df097e70e4c5f94c618b1a31826dcc0e51b71077e0cf8027033a030c40a81df001104360f0810c9c0f0e44703454f8ed2153a485c68912153aae3aa874d11613a9e24b84529d4b129c2f04ea38de61cd41c284c09d4308d430d455b8ab641ba74fc54707413a76119868718c53a6e17082709117009400c82508f371e6c000800d1115398617080e31cc106e607081b89d33086c137425f8cfe18620cac19504bd3a5e06a825c9d2b056c408817e9d27039405042538546094a748c49905d61a6212ec19504b93a3e109827704b5098e10b82629d1b0e144ce4e63986a0e2451f4d2f8712290252ac58714a9187e1e8861e99ff34bc73186810cfe33fa731cd2f1b121a146844d2f8cee19ec33c8d0096df2dbc3418d2e94ab16542c98a5496670e341c78b32910f221c7c04dd39cc6374c7b34e8b8b3210326c9c70d0e061c246c94e8781e203b42fb4e8581d20c32683cd2d07a2341a065c02f01950e9e28f83a69c1338243534e8184260b7412d487d81be21f273fc04501fa05c409d42b7856e18a410e824e9cfb162c8414e7b8dd61f5c73cc61100551e0637f87810ebd366e2c6853d1bc10a6611182988197032c6cd8062821b04345b54e7782ce034c0314e458722391272ec59d072a1dac72e4e7581060d541a790870dd60f240154697843609ca34ac695018a1a5a62fc60318be36a2738c04f013539b629a85390a7634a2735c6850c3139a62cf839e9ccf161c26684ec8bcf179c2e34dbba17a1f6c6dd479d819a1e72732c4df0dd5398e0d681a51e19398616083069cbf168451b48398dca0e7a3c3c7870e4509e613c88389cbb1a343ad4347807201d20c2c185068d231e2c388c69cb7181433c861a9cb3180c30c4e578b3e28da203c00d080d395637f875e9ca71a4c04c847c9ca30ed42234e4f9c9e3ae475481a71d6d393e7278ead03523afa727c1ad034a3aaa42cc83310b216342f14195802600140ca4df78d0e37da726c5850fa9392e26584ec911b0ebc4464e4984ea09e476f4e478e0e19fc8324727872a1c9a722c691048a2ddc19b47718722093a12ec77104b9390e09f81391c8316841d04e3f803a008c0148e3ba0060eaa71bc643110938c61dd841c9c5f072c8554e2da10e09aa0ccc577033138ae1e486ea9c5305bc0ab426385b2098a713c1090a460572712c54d201a17d2711c3950382223c07f8b6a9c4309b401080c69c3f226443286189c3b1c043914e1b89aa386638d86ea9c2b157c8454e138c0a1862705c6770b5a382c36486c30cda42643af4e0b8b5a19dc1878e0a9c231bfc3914e0f8e3614b25c8c67f0c0a2e443364e0d863a049419e4e0b8b0a16b42bd4df18c0e19b2495c3950d260264165491f87be0fc401549019be224ac48f89009c131e9c441491f86b2247a703c07d01021a4412282cc9c0b158c8374e01879a0eaa6ffc831107a144a6fec595022a23926fdc4b9208137de1198620909719ec4254df58ad641ba6f7c3b5076136666cc85e29bdb154c5a14de98aca41ba2a7c54f1685376625c85fe9baf40243b04dbf8ec613b25c6c4411ffd25462d1847891cf1a24473494b8ac21032485c67b12151fce36787f2927f16642a28a3692533cf40d38eec923b0ab41518f24922b3c641538fa8921b2434118823711f924364778233123923ae302861a91870a2c04088c311d6) (ReplayFast.packedGroup 6 0x48fe2668587238148f66478c9f0a6a26fa411c8230a5919ce1448672a0f31da483c523b8fd210f291cc7071a9919ce21f8672a46f1b7483752358c0a19b269dc4cd099634ea919c9c106d62b6a8f0c4cd23c1368e6d18e10a463159c250522f8a9a1282814c865205147068e084fca45b1c248a3875e9bb31da42b28dd8a45702e42e752298ed215a483752278e2a37a63b48de8a44b48942c3858919c94896690859319e5488e25c848ea44313342688d18a0eb087483a521f8b0a329268ac5371a2948762c38c22929704ac4a5521b8b0a32b290cc7170dd639e63078e7880c31a2c1f38060a42f45e4015521586d626d2909c3e1073d451e8a38512a4231b342be520b821e482a8acd1591339429e8538ba8a41f35945da520d8a5e482e1e683b2a41319e480c52078a8e28da867c3cd2335430e8678bb68c3f0f44869861ea13f136c62448eb8d0e19e45c542aba13e2ea2152c6870dde0a9427f84fd2186220431586a7054647c2152c2a51102219443b88eb055647c26ddc2d31b7543c6377873121e14066391901911d548162a0853313ad47de432883311d647dc2775203907a225a6ebd05b0c3d21fe6eb887ea40321142be51ff95c6162458351fd8f4e36a254ac235152947ee2a48a3698a7314c82651f98cc233028fbc10f045e0cf243cc6c30f710abe1178336854b181435382a5055e21e48f84b7f96fe19dc33e8679170147d62d685b11a7506262d68188a3e704ac2b1840c93ab16b42d889d4a32716b48c951f18c0a19ba8f7c38b16a9413e398904f1c25347e2c685851a3d34762c685851a3947b630391eb8e1e096431a51e987ce466a6cfc4991c562052258c4b11b3d479e278905b1c2543c687884b4a3c71bbc8614e6787a2399c82d8620a3c3132c64951df8d1e3ce28eec6770cfa2d6a8edc4db204547661b589aca3af0d844d251d5821205628ded1bd0bc1474e17c8ac8a3a315044da51cf91061a9a8e6c2f91599472617c86a6a38f136c37551c5887e0f3423951c390fe1a928e0c8430af946fe2d89024a37b1ddc44451bb8aae26ca8dcc4411d5946de31a85c910fd46d61f484729c3b1c2c3af4da189fe22e43af4ced8d4a368470e4813913e1cac31a43d98caa332a00ac01510260f6266dcced19b5337626687b899b733742c7858519b5337666e85891a35378e3618de2a2f70f8c1eb4b71a2f62ed25b7cb6f0cee19f45b840958b461a3c00e809507ee42b27f5c58d0b0e358a7f4cdc11f37302c1ac8ad89b830d9c1ae8ab697b7161469041ff8b4204ac0ff8dc103852f4e303866e979b2f345ed85a917a52f362d885ad17991fae05980bb041a1faa7cbcf971fd2177c7cd4f978bae17547cb4fe79f323f9c2ec8feaa36301fc03e81c286b746c41ad8365156d46c64d2835912f946be6048c071d5a30128d3c7050e062ff28d2c20d0381468e0df81c301c208328d0c7330e6235b2654c7330e6232a28cfc58f0b0a30426b2cd6518160d6c4df50ada15a11ea89ac5a122693a7e26a8e9e96cb2d9433d867d0cee2d9a684cd090cfa19dc5c74b3f8cfa19dc59f519b8b4204ac8ccc5610765465e33d867d1695464e2d88c92a32313542a483a0a31f32e41ae8c00a31716c429b8780a30b308c2c48c12a26b158c8c250858e6644d242cc53110b13656667868316b134266ca868317152e262d8908496cb2d946848689171141ce1dd841696cb1a043418b649b1313548394b7f9b121a0c33f8b7e9b1336243438b88a30f012c04d4a778b22161453b518582560eca8c1c38b16ad34d62d68d34952f08dc11a8a96a0e715248395181871628428bfc23716b945ee1c58b5ca2f31c6430886eaa2ef012c071809aa2eb16e42d68d46a2c31b9436d9160a21303148844cfb99f6286c2c58bd499f716142c88a1899eb33ec2c2858f19e935961ae8369134933ee67d85891ac945c61b3836912f931ce8b88c730b12328a8b8c5850b1e31c28b5d0190e452a5611b8a94a2cf290c2c28a44a2c3099c32748af8dda22ba6a0c5b91a8145762c585911945455e8ab8cb8a2b71c5c375512b8cf244aa8acc3631729455e2c88a4ea2ab4554530858f150545562cb859119f1453e8a78c7322a3165c522514f8b1e164451e4c199832161460d485b90b638428a6c367159136fe6df886aa29713348a4c4cb1a79450e11b8235151943de87b8a12a22b0e3488a51118b2a44428a0c38b046e414289fc68716b144f634283d11bc544ee2c3858d194544d62668de2a2670f445604ced8b0e164c2c68ceca14b2edc8528cd8a263038404d512f86ce2a32895c67d16a944a61b38ad0a20b166c8825123898617f2890c4c1096a1b3c833911d86621b2c30d50d3a1a621aa88dc3130e1e114288cc0c1040d378e3788de2a22b0e2c50551118b1a2912886c76719a140de81b8330a2170d944c65105897e17d2881c6611985440602680a29c570f1c71550ff89821cb46f850fd8a6614f46a050fb87a239aa87bc38f165543d625a87a71cd543ce1c58b4ca1e31e9c30f50ed8efe0cc2533c77b0365295e6428591147d294e52b90ed14a6163c53350ed8b22165c66e4a578b2616342ca8a56a1d7013404e50e794aa439a874ca710b2e3392873cc6d0b2e28fa850cc8f21422e92872c23515b1438633d90df8cf231d286dc367159d3c967928bb0a1b3)))) (q (q (ReplayFast.packedGroup 6 0x168422e518f8086463a5c2c04d17094b5694483bb00114b4e49f85990a8a4b4602983a086fb0e6418b837c8d37127c34d52cf8d5e3a42966c5a1073d214e25f8852a543020417592a09e0f06b40d28f06a5971bec19c874b0dd5495e36d9256a593333461f839918094b1e175829e90f316b4804884310f21d7a962c59f07654b0e2fa80ef0bf14b06378859509fd3cd679a8eee9e7f3bfc79d81a71e893cd679a81a71e7d4aee01992baa57f00cc8ca469b85e21a6a95ec63f04d946768ce82faa5770a0c03152b9876a121c20052938ab23a2a8d2c10902b9468e18b837ea11b01e416982a3211942f61ac8baaa04f1da42ff4fe783ca409a7cbcf971fcd06f60de801921750b9e11182e704d540a607e8bed02a922964c78047016e01c23eed1a303ae06fa24ac1052525004e24a83c1082900364528401001a004c3ee4667936207bc520423b8cce08ea7b8c0fd02b13ab617782709bcf2fe41ae8ba29bc31c5c208864e9b4704c419f4b61a4d200ac08e833890ab1664261876b116121462658f70909f19fc409c6ef1bc21b0435f90c0901304c42b083aa8fb304d439d47d39bce4132337c6fb234916fe8148e5a8ae7317c1a182f68a13167c23e445da0060e821dbc75908190e761cb825506ad0dc639588bc85ef36c487c8da884af159c4ed4219871213fa0c8c6070dfe1cc4376836116c2204c3b08e5503a606443538881110621dc3d78ead0cde18cc31a82db0a16095c10c828b073a0bdc404421985b6074c10c91ab0ae60edc27f83710fb10ede28584890ba616fc42882f7a1ba12320c8c6ff0c0e2d843b08e5503a6204c1b087310dda0be417b827b0c6a21bc3d7887711063ab433786a50912175410c889d0a120edc2b985bf109e21540c887d3073a111c1b8845d09fd08661bb82190fb31f6485e48138c0e1bfc6d1872304f6204a956c0dd090a4232816c6050d9e1cb4956861a8cdb40b4336506ba0d615f274bc2d51d2d4ade56d8bb706b2303295acd8b0d0a342a8d9c05923654ace843826ea3cb020403e82c511d9079e07581e723c9123624383b507fd11ae072848d08d6027400e841c8c2f0354033423b8c2e08ea45bc5a1116d3a962c78ea48887062c221494b8b42252a958c315070a0dfa0f9c0d303e543d6301868521e94abe18884509bd737ac39152ada22208bc14482c684eb180c33f88b9117622f443287af0f0609d2955c83907ad4966128824f246b0e4483e400f8426003c7404f658b363d9262fc70718bd21ce04c8872a3e70e4c92c4dd98b3637628f8c679246944562d091f2a22319e48f840618b3e018252bd11114ad43de88a90f69ea31a4c7a84e138cf2384a4d5c68f13552f9e3798be69c5303f47144daf8e2a48a223bc0291b5d0a6e16a829a88eb11dc3aa8474a5531784628904c9bbf1bbc6ef52a78b1212d2952c7030a761c8a951c3910eb54a86077912ca40322640c59200a53f1574745529d89861aea3dac58b099a045427787b51cf922d645a8e10a53716b43df4f2780fe01f4793520f80fa020c23d5005a4ce40128c7c0df013d3eb67d68c710b26320a4a7c5870b26253a8acd18f175535969078d6522b142162c39084a5330d5c0a483a8a4731bfc91c464b8c961baa94bc5a70bf14a560f383a8a2eb105c00447eb8b4246c409587ea83ab07545b54d11a2ea34446b151c789b60f2a866c71b238d364e6c990cca4ab45c492a528d8b621f9a936c12b040215742fc81bb021a10328ebc24924d90d8e8eb8ab706c625f28ebc36b23ad432e8658ba2a34b0c646244fc785160aca7d6c5870b1231b27d3c3e509ae0e7a0ecc1d90f1208327d2c75103893c6e78d8fad054e3e92793c0b301764692791c08325193c7678e8fc71e4e0ab47d84f1d9e3a0a8c1588f229e3b3c741538fa6a52707740ab52918f120b8c183528f83ba04140aa424b804a092a946c3bb00554a2e174829ea513205400452878dd20ce2942c35703c6055a8edc6f71c321bdc80291daa45702d49154f418de63d0291ccd93247149b61c9926ca5070bb41365171a2e226741b58aa2a5030bc434f5221a0fe0c643f04e19863238628a4d22122923482936d02324d249b293fc71924ce1baa93ec689056949ee315866ea4f32e9c93bc367159549d68a68ba4a4e73f5c7db82a31f9949c608486eaa4df499c1ab526d82420ce2802c71b200949ae090802aa4d30c6c18e802aa4cf0c7c933451d8a3a14543755267864200aa932c3991579498e177826ca4c331141cc8c0a9a2316c469e49d79a22275a92fc5a9195d4976706833d063600aa920ce23175548f6920923c89bb1c6c26e83210dd5048e2d090030056048c206525b8132254292cc129067d495e37483569a37270466c8369176d276e10085f693af344c2dc8d1a93ab27544ed85b913ad1e6e02e879aa4ab2ed456c8365137d494e6058ad906be26fa928cc3507322fea927ccad0b5a32e23d4c7a9117549361ad8aa2a113167484441018202040c375524b8172030c106524986ca2702439c5a310e5491e5fc83991865491610681baa1b70d9c56b4e23a1b632e20fdc589215d023e0fd80c7011e388a921c681115d43363808d4e9f3737047cd8bb49b8337048665241a48214cc9208541136144be8978b2aa083322c2998c9a889b4104449844d20954906640853b135d) (ReplayFast.packedGroup 6 0x7cc20f87971de60b740788eef1e063bf416485d91df607dc21187bd08321fd20f9c07700023ba40f981a30335017e780814d014e1de42228eeb00be05fc0af80c907fe001c1d791951dee1e442b785e708523bf22f3c1cd02be171e2ec81f6888b367410281771dfe17542858c9488330a147768055088900b602f80ed014e05340bf815f01e23bf4064842308323be4868916f0f2a46b495f919504fe3bb40168eef088b18a4713442381e23bf40768eeb019202e405a8ef71b4a46343ca85bb095217442ec85c71e01107e0e582d70f2d0b261a783551b96371c6cf429b839601e416d85e91c5e45f40d1844503363ba2075c07905b6438a055c63f0d31029e0a4815f068211fc0558ea9014e0b240758ef9090e0a6c77d8f031dde020c17780c681d70534075826188423bf2053c0ab1d52029c057814d02be0d0420f8efd0906120477c8efb1e0610640098ef70c5a19348c68eef0f1609fc8588260883f11fc0a68149083e3be424585e71e0102ae0bc80aa8783108477c41e785aa0b647798e891de102ae0ba83c11dfa02ac77a84231df2079c1788f028783053424184811df23bec78180830782004c3cc87190c9a01b493742c9829a0b24037817e85933674075c48309023be477d8f030c7a004a055c0ab01d605fa055c0ab02fd0a6e05380af08fe121c77d8f030106031c17582e51de23bcc10b827d0592096a055ceeb028a05240af8341015a11fc2118ef9090e122c77d8f011e06020c06382ef05d60b947778ef11de6085c13d829b0156068c75b8ee88f33020c2428f011e0601bc3cc4d538fae354a810cdcb1b8e4aec0318eed005a086c01a802b0fae3bda40cc15f02da45cc77f42139032084c779481981d2408478088190396072477a8ee900fe20a63cc8f02903310cc6d280e925fa036c02e848100f62064414879705a245b4781530383ca055a810c4331b4a036c24085d9095220b486e93030919084e24080db00ba01ec97a82131e0207342ec879710524082109c2130396072477a8ee900fe3c0c3c4879884274bd402e807b0902036c3cb88290876036c2408eff0426206297ac2d105a60b547788eef1e06088c95e5021890612a4109c4331b49037602e8ef301ba0a0c01980670f161de485890211dde0b54109825b1e060d0424f84991e023bec6db848d03a2141c4248ee8a0433bcc06e82830066019c3c5877908fe4c243168f03093e12647808efb00f61234283850b1dfe05dc97a849506a23ba477a81cf20414c268688efb09323c0a0f3c48b03ce3c02983cf0305de18fc136801b21754c1628381d701ce05d44108156a607142c97ec43b1dfd4bae06b80669c4f086c92c4497892e4baa22bc26108ae42c400092fc8c8b10e477e41e7890e120c77d8efd0106079a31dc15d1c4e041c32246378c7618da980c33720fa49de028813aa2d745ac93b8b2aa4f732c429e8c86a4ef45ac1c38b988a4b300c1cc8c3c8a3f147c2929086a367498466c4b2d98020e6461d4a09992232ec29e8cd89323323c52781191769262e04e82c492e325c44c58a0d022e28224c5c113022a2cb24b8c99112e204644c5516b87160e145a0515b8b4611ca746ce8d134d3d5e8ad8f5708c23bf28adc46508b63bea810c2d723653d8e37b86fb043609423b7c5130ede3d8a7afc531191d3cfe02a83fa9e7b01f448582cc9e4307f42fc4f1199be25f2784c58d0b2227f266fcacf03de27e24b0caa322862b424adc5950b2e337a4abc4d522b524f62ce82012461241e09a893c9207241c4888387120524f61c985a1236124de49b85330a7a258249bc9570a6e256a476c0bb0166082a2f2c4a70bc92366265853309dd230e03e807f0376236447688c311fd24be3478f109213133408a84ee91c324f44708909126e24bc1458942926f24dc499c08300fa020403f80871e423c24220818b1265374e6e98f3e9e6715642504f118b3e0fcc9074f0f87da3a7a4acc5990ab228e2498c7330e6a24c24a7c3e7241d241e1c2838b120d242e00b802104a1239e473890b169525364a789590b12253276cc74f0ea23c9a765c07d01021d343a882cc9d671a4c81047df9f8e0a2c93d87de925324a47994def9e1e3d7c0d48f3c876302f405d83a8830f121c6f741838306061c1d84eb18d1e0fa49074eaf83523c42158c0bd01660c32153c2b1054e3abc1518eb2854f0a9c1568ecc85633ac476582b11db12f662af8bd89073167c1f988391355459e398867b0b2e13fa8aed16b1c252a0e538858d150529a62c8858d14d13d3e8ae91669abf1a441fc8f4e97bb0b34071809c94ff183411f89aa94ef29dc53f858b1abd2df61c7859109fd2cc61e88e12961b49dc64f4aad955a2f741198b30952f2a5c5be823116194bfe0a68f9aa11f423c30c52fd8f16018a97dc46f11294be63018904a09f19e48274e258b82389297bca71022e288297ac155004a09ca979c4c5040a17fa978c70b0e5e0e641c487c6a5df1d8487c8e5aa05b0bd481652ed8466396a975c3c710294ba6080802aa5cf1be41ab81e324e2386c0ab4fc7870e3f1a560cac11e31028e02580a2a5cb0c6c19b52e38b3e0fcc1d05005a00a00aa970cb57198e0a2c61f519da5760a0c8ce52df8b5a39528a3c709228e413296ec4cb0e1210c42d88531228d4b6e2ae83b2a5b31d543ac82caa5af)) (q (ReplayFast.packedGroup 6 0x29c4be406381da3bac0b380631d35065e4388f0080c7370c776803301da3bac0788efd00b2032405b86af050a018c887826d1b9a147c77880eb0c7502b605c80b70d32032405c86a10956116420e4067806603240ee80671dd60a0c0768ef2815709f416a86b101ea022c8879117235a065c07d40698f2a004c2278422806301a477986b10d5a124c0458439084210d42158ea91df23bfc77b828702da46b41d784070f161de485880ad01563bbc01892a11de100c6077849301ea022c14a834102ba00c4283819907fd02b63568493015a3bbc22381d0815b10d421c817f1dd601a47798ea9050e1ac477f816d235a1e2c8588779080e10ac77b84211df20ebc3568493094603d4045815502ae0d04283829507fe3bc4056819906820b5414381670d6237146e483b91dee00d473b82b90f221e4c2b785750fda07dc1b682fb060616441c6868312490ee616a81670d620d0413c8eed043a0a1c07a80551e4600ac77d83b91df2121c7448456888f02dc05544078d620bc417582ef1dea3bc4777834304f60a54858878b08723aa41d1c16d2359074604582ef0c7e3882034c3a30c7a3be431f8eef08723aa4316843508563bfc77b8035075e022c0b6827f00d21e2c3bc81d1033210021d1c4930d5a40aa0bbc0f50116141c285815702ee3bfa1bdc05920021a5c7788eed00f20b6c019909686172dac77441d181e20c2a0ccc0831df6121c1e04005800a171a0c9c62d080d04161d18ef4800b001403340fb84fa185c002c00504b503d632580f5004e0414774807701f6074478182e505e20bac1778ef31dea3bc477786b106f2016c1bd81931df238dc780887b1df606642448774832703ec78182e51de60bbc777827b05e23bd41758ef1103e03ec78182ef1dde016c0828ee905ca3bcc35881d1018a01dc3258027222e438c243819286f73c0c08481071b96371c31b4375884e3be20e8c0fb016e0414774801f03a2073c78088291de903ee78180fb1d1d064e40a8efa81f7191c777805b020a3ba403b864b01ea37146e4847f1c5e3a4477890111df23c0c24f84991e023bec0e88577076a17a487187ad0f62437407d819903263adc246844b088e0dd41bd862f0c623d5a808c49d1e053d5e2868669235138be7178f029d6f11fc2004e91804a0a7a747c109020e372c6e386370d3e3c0a71bc5270fe90986242848b04c23be2717c01f011603240e380c709263bf2323c109020e372c6e38e2f0c8e3c0a717c02504d936b632182728c973c0c6d682d1004a4af2323c6470c9536b677782dd1dea0b4404583a890f7126440a444f8baa12140e385bb089e12a23e4cea90baa12140e3841b0f923bda40bce911de11f268c687950b761f24227c459089d1e6618f916122f1185e13e8616883f071c2518efb1eae1204254430b85ca44b20eec0d302d24652045c8171dfa022c24281e51e01022e40b8efd0116071e06b80db0615022e0ee8ef90116109c754408b838e022c77782dd1b59071e0ee8ef9083e071c20d8ef6838f21ec0458eef00b6071c8c6878b0f321e5a20fc1dd084a3be20eec8171dfa022c777805b038e030c060848303c607740f281d71dea3ba47808eeb05ba01dc06d90e321ba107c3508e2f0a163bfc7818e371d1318b434e4e3788020ebc2178ef69c5f022c77781e31dea0b740e381dd1dd201dc40b8efd03ae3bac06d81e51e02016c20f86a10906438c86e80c301821014316869d1e05205e40b84391d51205e40b8dad83c63bd240bc08b1dde071c16e81dd03ca075c7748f011dd601dc06988171c5e1eec6d64e2f81163bbc02d81c70f2e122c1e04dad83ee175c21a8efe8f3301dc0ee8ee88d63036406a830b9dd6039c754425381aa4aea0a7c0d505ae467415082a305323bc2045c08b03ae3bac0a78ea90f3205246d6897c829f075c7758167029e075c77580d300b2079478081dd1dd2078c77a808b038e02d406080630f161e4c88791130fda38bc13582e70422086c7788eed04a603ac3e58ef3090a0a841858f030d623bf2717c08b029225f20a7c0c10176372c6e38033006a3bb477b821b04da09ac38c834f029e354a713c64304d92afe71b8eec8f33022c05a80c104d60b9c00d842700e23be477881e303ba07940a581791dea3ba47808eff06f2142c55f408b8f32022c7814dad82d64bf23ccc0c11d521f944428798811703046d68149011536b605a80c100e2006c95e487b9dfe05a40eb8eea902f075c0b38eea8feb127420a47e58c7e3c0a3ccc2851dd9039e07384271df23c0c3cc80111de51e663cc84830c891e662198ef7260e3bbc97a9305102e207484e81bd02ea0d046d68e8f1dd91abe0e5863b86a23bd2057c0e91d5200cc0788efd019202d46e58dc7015e120424184851df63be47808f030a4e004c31d864d06820a143f28eee8a3f372c6e384810906121477d8ef91e02147c00945e78a0e057206ec1d1039a3ba4775887b01ba3aa22e3c43b1d51111680890011df210a631684048847149c780441f890a45a220cc0831df610e477e81f3884e084c77c41e78c5a1abc34e405f81d2031a005cf0100be142c77f81771dd6073485880a70682057c02c80c903e63bd41a88eef04fe46b43c8856f03ce1e5c005825a83cf073406480b9016a079c2e38efc83e70734053814d028a057c02c80c9016a) (q (ReplayFast.packedGroup 6 0x2c0068ea91b96371c0038eef00c61c5c0088eff0a2a421c89c8005000203c477e80ed1dd6002c0088eff0a323c042ec80071dde1eec064800d1d52059c35781f68023002c002800d1d5200040038eef00c61c5c3c580ed1dd6032405980f51b96371c0b48067231a3bb477b89f104360d3c6a940078f160034754827f000a00040768eeb0192003475481672359000600580011df2149c780851b1dfe00347548ef300223bbc13e8005019202ac3de882d000e3bf424285d50952106c6d28ef71df63c0c01a863d00d1001e00580011df2149c780851b1dfe3bcc0068ea9000a03bc7758169039a175c02f40018062002c28380010f161de42468efb1de60044777800d1d52001413e8f030f2a16ec77e84831d2e0ffc31683ad015900060068ea91de60044777827d000a032407a808b00021f8c0aa4001801a3aa477980111dde09f40058507000a03241a080011e0214640e8400185aa0034754827d000a122c00081cd1dd6367497580fb000e217c3e84001800a03240068ea900b200c40008efc80233bcc0058507000a0324059800d1d52016407a808b0022055438d8351069e3bd416b8287005a3be4053878b204220640b38f011dd6122c0cc8d9d0003201c00092ea814f00b477c8ef30022022c07a8155069e002c38d85071b96371c06e862d0c72029c37585211e0103760068ea9011603d40aa83511dea0b5c1a7800b0e36001406480b700b2372c6e388851dda037477f91731e0206646db8efb1b3e3c0a06ec00d1d5205b40a7402d801a3aa4779808b01ea00440aa83511dea002c00280b70a363bfc0b6814f157d00460058005016e372c6e3814d00223be4291852b210e36b2008c00b029a057c7798005019202dc0068ea900221e2c95d898f1dd900463bc800b029a057c779850700223c04245802d05a63c0c2228ef0805b00347548ef3050e001405b808b005a0412053c48b0ef21012016c48b0ef2001406480b7001a3aa402c81d30f2e064c1bd40118016141c00280b7001a03d46e58dc70a4214a443890871b3a09cc24184288017001406480b70166003475480f50116372c6e3815d02ae057c05380111df200b4779800b1dde0d441aa834f1dea0374776821b1aa63bdc446862d110903760af800d029e3aa2005c02d1de6004477c80f5011605740ab815f000a032405c800d1d5209f401880f3040a46b43c585cd001500b60088ef901ea022c0ae8157014e057c1a0800501920034754802d1dea0d44777827f235a1e2c8588195000a02e405b80ea805b00140088ef901ea022c0ae8157014e057c1a080b9016e00b477780dd01d7079c78140dd800a03240068ea905ba09e477680ed1dd6072c02c888d1dee0adc0758ef0805b00140068ea901ea022c0ae815700c618b40168efb05923c0a008c42501ea022c0ab8005001a00446ce817e802303d40458157000a003406e80111de50376781800d1d523bfc25180f50116055c0af800501920bd40798205050e46b43ca85bb01ba175482b8f00838f14dc29e8c8081bb106c77b863d0026107a008c0ed02fd00160028ef92022071c00880dd1dde0034754827d01ea022c0ae81570682057c0ee878b21620a547788081018e0bac78141dd801a3aa400880dd1dde09f435891ac83a30e8c77f41c783a23bf40e380051df2037477780110d620034754851b0a4e3bfc780816d0baa1f240558efb105a12a420d8da4806b00d497541d1800a0f020e3c0051df203d404581d1038e055a0e8c0051df203d404580a702ba071e29382611e0100160e383fd00220374777800d1d5209f404580051e060744778808105d6031a0e8c0dd1dde0034754801104fa0b5424186b104ba18b478183fd000a07449408ef483a30374777821709060034754801101ba3bbc16a827d0d6203d404581d104b61f44858878b0c2e46b4003815f02ae141c42f41d181ba0d0c77740dd81ba0bbc78140dd81ba071e0188efc81bb1f940e38ef90022022c13680dd1c41071e781864301161274710401180223bca018c0311e0505de16f830c81d703ac88b826281cf0b9c4f882cc80230044781406b8af21e4a006c00d0c89017e35881f6801b039c77580f5011600340e4830a801b00340738eeb03e63bea006c00d1de6039c775841901163c0c24c82e500bd00361ba843b01ce3bac1098efb0906017497a81c71dfe177c0b5806b03ee3bbc3e087bb04f61fb43cb800d06063c0c03c862d0d42205a035c0e71dd6084c77d848300ba071c0358eed05023c0c31f8ead1b9a1abc8468ef080d703d40418047043600ac1e38dcb1b8e39d43f28e98800b3be477782d500ba071c23f80f501163c0c24c849f1df63c0403d83b500d61eac3cb90e3213a1e2c86e83ff0bce142c1a080051dfd01ae07a808b039a3bac07381771d52123440e916f213a1e5403591ac81bb0bd478184991df6127c78083b500f6084402e81c708fe03d40458dc51b92095410d82231dda3bc416982a301ba1eac8718dbb0fb6437414883ff080219ac2f3850f0a1a22741bb863a81bb031404580dd0333074c31d408d82ce1abc069834100b203d404581d11de60a6c0cc8f031dfa077404684830902121477f8ef91df63c043268517002507761428eed0c7e370a0ccc0f1011611fc0cc910683a3059c14383410d62016407a808b0536) (ReplayFast.packedGroup 6 0x11642328e311ea5117e22f848093a30e542a687590ea227424ecc113022a2e6a4e8c5f91393075c244482989aa2f7a2dec7e320b9120624080748b0315341ca83910ea2118a244d2c3040e17e2231cb4312110d1e41988c683db24243978f41070616f46568c8f134631144a389bf0b0e062c26688290f6a24b4418883b03d607b442187fd0ef61dfc2c0857d25621eec25584890736118c1a345bd92121cbc7a083830dfe0da44d988c9135e269c2c3818b099a0464277892d106220ec80488430ffa1dec3bf85810afa404c9588e7d0f7612ac2de839b08c600e406680749347268c97b811502262f2a4d1c9d112ee04644d149a997321f0c5ca49a58b1a286a4d0c6f10de62a9a4b9c7511bd925b633f8bbc92af2b9433f8ae89213284c4ba8369149d2396459867f10a522ce56b8bb306ca26f244ec677197d223608c89ae90ff3f3c65a487b90f628cc08b897290f7046408989a890bf0d7462247bf8b4e1f0c4d087be8d5f1abc65a4853975a26dc1b28ad08a4b1494662482d87321efa288c70309a216a439192030a2104be6888d72823f047c097802a8aff16642bf45e78d0a179a0d7c38d035d20a62c389088a371c1c28d48258df2255a411c67d1f8d1fae48387ea8f7716543dd4645890e3942262c5610c89078626281e0903f0aec83a4069872201a23d0c1d70f4120662cf9212902f167c5ec48078d16214a3f9c17120511f962a38a9e8f5b1c7c3d642e58ed23d920dbc1b705c91f8e26a92d28fbf039497d4477804611da3edc70124850a9639782a48fa31a1487847c98dda3cda3e0c59d24d91ef63428e668c3f164c30f47bb871a22ca3d8c6fb1c311eb637f8d928f57166c911479b849a094410e92d881c3038444a42ab855632b23c2c05120ed1dd62cd868f097246d23afc76b22091ac621c84331ca50bb617682708d5f26ec0f78a4a8d5b163c1e8853d15811a6e09880f08d3316346f1829a8d2f1684095866b8ac228e2326c4a3087e456a2f2c58f0bc9192e1e68e6a8c8f22bc39186c51c3d191609783ef075509e63408278845b099c116464384ea409231ec6f1125918ee0ab8daf02b918de8d28811081918c61ee83a08c5f04ac0bf46178aba22da2f4c58b031647022f3c5932265077637881dc8bb3104438b84d50a5915fe2ae857e8bab1c4483745cd894617f22e3c60323d515fe0a684d3127d098637c82608af32194419861b0e7a23920d7c1190b2a06ba2bac61b0fe612aa295d0c319b114a60f183512145148e33c913e8a3f2d84096907c8a37181c31a4519871e021c2cb901705690a4617c82908a2f21fc352450f8b3e0e82286c079223d03ee2c480fa89a70aa42fc44af81fa208a255c315070a0cc224ed237066d122e18c91da890b1644506446d89c6407222bc735062e46aa225c8b90895113e11791f28897175481244478f5e47aa222d07d105e04b407c44298d0e08dc43287ef2239108e379858d0a7e045c2118428886f323c49089ae88531bcc2c681171049108e366892c883f14dc80c441d8f0a1d9220cc4c50bfd101e0e8861309a6006c09c44058c061c3425744019c1e05446d343ffa10222e43ff884524220dfa1e0ca0b070e28ba1dcc38f07122d221d7c6f1168d0e8e7d482851db90dee00d802502750dde05b9118843304cc0908e788143038405041878e6a086203dc07b030d02b614580ac86eb0f448f341038206424a1b6c3190cde485a187c76708590c2e4608245014d0bee1c4896d1cf90bae02590d485cb038416cc04b01390b2612280eb8eaa1d640758b7706790ae62c285ad1b7a15f215bcd111b0d0a8e014829c853714f44574295804a006412742918d06382474e4279894e1a92139c68b0ed64052130c76b17d509761c892690679096e1fa8e6884270c64096833a84230e540df41f38eae20ba0f3c3911541078610285fc83bb165408a892c83a3009c00e8138839b073453281131785073608a81171431066673681990a82150c68941999cda06646a341cb8972083a0ccce6d0a7e34620cbc5a91aad065669b85b11ab9064e6b091f51ae105560aa89e113a214c44ec416983c22daa0aac155240a27320aac53d1391053e060826c820b373c6e8903081f71104187857e81eb1a6c21b40f3879a4572078c54b146d03ae1f283f909f6497206ec391063a048455040af8df64a8a056c67717a502ae1f392c4814f1a441eb408d8a66022e26583d10b2613b2034c243026e0cf2033ca830b2a164469440639fd62f6c694405f81ca026a02cc7330de248fa01ac69324b500c6688875e805b1b9c36c835680231a0c30387de801b11b4839400b934a27041cc89a6800f1d3c7d240058436354a000c005001a3aa400080ed1dd6059c0058eef001a3aa413f800b1dde001c858801106820a5477880050002458c7768e810f123bd2005c00d1d52001400080ed1dd600441a88ef5011a3bc4005814d22c63bb4142897c802300040058005001a3aa40088eef00c61c5c0164011811603d40aa8005000203b4005800d0022001c3bc8005000203b477580f11dfa002c28380c9001a3aa407a8483091a10147818efb0c5a4b3c77882d90f3607340cb402d800e1de400280010016141c05b800d1d52372c6e3806313e218b47768e2d2272148c1088ef9015e1012008c17f0a363be2003c0050002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xda4297906f0ece2944526865b14921c1c0a68a41237e197c523827513f10da66d78a45029a29041b48a3f099629442d8922c86d305345208daf148a1c542b1906f0ece171432d8a510b620d1e34a8ffa85c7164c29987da85b711c444a42d78b1e4542169cd171b0635542988d3285830a644c9835685572f842dc8bce847735046bc42398df2203a101c04525d107c683e83a483db43a42ca859314c107ae32291890919073e2c983d121a643ea0d7c4791ce211ca09ec13d1a061a245c1413d8d0e1a145b440d991d62e0c33e8d8a81931a1c3428b4a81574b8c37289aa80b31584055400185820324000875100b232e45a18557047226d202cc0590ea2032465681ed0581016606480d900b2323c3ac8f0f019203646618059191e04f434282aa827b03640648059191e1d64903810f03d603246658603188a0b04872857481b31d440648059085a0b045648365086d01663a880590a5e2d0c29f80c9137e05340648c4505820e54527818b09c20e444c8823b256200049308a0880b30b040648001072a0e44150805901b231140c58a4e81b30a841c883950002032416080590eb21d4406c818b039d03662708a2f01b22484104813d134e07bc2a98f4480b33d3c3a88ded099a13843798383188a293c4a389910476231c02c92b1115a20c441d82db10861dec3bf857d040606bc25585ab0b5e19a40f882150a190b064b982c085a31ccc39a8b9c85871bbc82742c1872203245da41eb81920e4432d81eb17690af63ff884506fe1b343dc42b9a49e336211dc801100620d43a18773118e06bc2eb8cdc80b313340c5873500b224b42eb82fa83d7032432d8c4503d632b40c5800119720e548ab8cd9057208ec66842b9988a1cd4379838310f213f2155c81b18f908ee33c86771986194466a423986ca2b3a0f6cacd06ca46ec5a141eb8ea20e441ca80c9149e284c0e7c92112ea0d944fc4113868e2262064c3950e3e0e443ac80c902263e6a0cec4a70d51044e74f920707de053482e40c9822603241b38ac901920e5438f8391054214f497f81ed1a35060e33d83ae822700041c8871f248103260898391000203240c18b9917562ea42a181ef1cfa1dec4308b29176d060e1c8899d07222e640a6811307222ea40c5800117561cd41ca8cfb0e3e03243768383172a1c1418b819d2142133429e8183125a20c44218451040619945d8419d8e3e0e440898ba903161cd4000839519f61bb43ac838310363c3c5d18bad0d0a140c3c789a90a55060e29e88c682270e441ca8a12819300041ca8391033a060c08980c91425044e38f92410a7a49d2064c11302c203241c8819d029a2672089c183072200040ce811317562ea45d2818b099a0ae45db41cd8a0a08e2064c391033a03245ca419d872a067408c8f2a833b45340c1c759021e481a089c3950eb20e4406cc10f145e2e6408c8113186a03c44d340c987220d046e0404180fa0b1201ec3a900770b8c85b4001872a0e443a9874b00761f8c49f854f007a00040648040800300f41c187510e961d4c3ac8391072a0004297803b01b2060c01e803b127e1f8c1ca83910ea61d2c06441838722370206cc54f127e1f8c5278cad19b2062c06484d3181649843df40c989ba053409c403d807a0e441ca854f0192036452781118b1632b206cc36906ba03640a6890901cb162c4d940d98556162c51140c9819200ec3ac8391072a153c49f8f0f25fe101a064c03b000214bc414803d0de60e0c1e68609019225048278942819324fc3f180d8807b03241c187510e961d4c1c883950076000429788290a9e2ea45cc803d176a1bb4509858b079a32a45d780e5176640bc3118bac807b284c0c5858b176a24fc3f1803d027213746b2403d807a2eda072c93f0fc60e541c8875920be48ba064c39107061d443a58753072a00ec2a78bb51732244c5d4893f0fc6032406cc0fd1cf1032638b8a130316162c5db893f0fc6040409c803d8afe169c1ff8399029a2e5201dc0010a5e00ec3ac87510bf20e5401e89c880f730341b08ada807700041ca83910ea20a842d3803d007626cc64185411bda32b201dc03b174a26bc2a78369191d00ee654852f0ea2118c3a8838300f600ec4d385411bda311201dc4cd0b0e1bc40c5857d108e213483388350ef61e3c2a780c90dfe15041ff8059133a0e6c18a81190f7622b419887b309e200ec1b3823a8193268c4df816b1cf901ee4e085410a9e336203ac6810cee31e202ec5950316133483591a280832fc442f8b98805f28bc0178a508003000401ec55107221d445a192fe805f0e64511400180020e541c885bd127d00062c0854d072a0e443ac8751054204f44e885c30b820674293803d1e763d5403b805d000217fc6e98f4508d60af416182c10fbe07247ac8f4b1e8e3d347a98487076a0b4c10a804101b2060c6dd400180ba0e540ce8f3b05420ddc2f582072092228c1d48f5b019203b475e88870002120c7a6802f039e0b5c22f807509023d6201ec395033a0e4443d81cd03163e1c01e81e90f6900f602e8391072a21ec0e6818b118a067409e87590ea217fc6e9846b057a0b0c16080e5018e0b447b38f891ef63dd47b680d9007a085444681eb022201ea446c88d133907360e689cb0232267a3dac87b0f6a044c44647b5975226743da8ba490f7276443d899a8903) (ReplayFast.packedGroup 6 0x2d5a5ecc1350726175c5eac33907de0f749344bd3a14216348ac4b3d8726215c19f813324d12b8e1c9926902ee0ce2539cbf1070e2cd2531cae314e6164c5314ae38b2a165c67349fb944616545fd42d785ae2b8c2c889fa96772f4c59d867916792f4e33e86871859148e291912b197d2f4619b8339052a49da556c3611579289e5568c0f0b2e289a556c5950b262892555caad0b2a2aaa534cc750b2e291a458ca691162348a5c2cb851e122bca5e6c5890b1e3572519ca33058d2f2e26c902287030c5c145818b07012f0e5ad838b1765218637c886081e3047c0784bbd8b2e162c6084bb1876e0ce25cec38f16a92e6e38f84a094bf1bfc3b049cb8b2a272a363c5950b26297a276c6c709d92e162ca858d14012dde1c78a8c90e31bec5f98393025247cc3718870968f0d745d641c5a31e071254fcdcd153d0406080813a96530e1455e4b2593f22af40c58acc925b24b450b859117892c262998c9c95cb333c33d8c7a928f1d344a34ac193da19f44cb4abfa0062a0a0bec17d0be92ab656e859713f92aae2c989fa89c341f43ac84e0954f182c3068908895703f40ab80c103c612aa550c73116492a7e13682e1058d2a5e54e867d1641264e05b80c5098d120624089929507047c94f4a6598da1a245a64a5b9e623e2c0d38f9c94732d441c78a4289571834136802c871b0e344fc41c7838e12aa519d0eb0595286e1b589f8943302e4061820a941b1dac0274a098b26296a4ecc67b088243fa4e8cb55070e30f24e5c38d023218f24e4c4cb0b62451a091c3dd024526a63438b7c87830f041c4838f16812696014801d049d08ee11d8d5a93472a54555499f8df2400c93f499b9a2a348a4c9caef0a6e2bca23bc01d08ed242609b890887c3167c1fa840d07420f8408f43f58b3e135c801811f07ea0eca4c5c6110dca183c08f840c92e74b4420649478eaa17fa496c595134918be100862e925303fc0cf45198d121462484c1250055077626581dc83c348ac0f049058d021992475c38d175923163b08cc4916329a42ca8a7a915b0e4418c92350f9a0cda15ec38907324a6c2d6818b057a22e2438c31d10e120a62a28828911f1dac25f859b0bfd21c62ce8201111e39741398b85231e21c47bf48ab8132168c0e048a58b5a3932423c59b108d228e2ce88958402223684a81be820b021c08248878dde241227ac4f517a121ee1c988aa90f3218c315911090c3135490c485f879a4142426c13114691f7e05b90348fbb075c0ad47c18172030c10341d583aa070a30bc30d058911be1ca87de83770b1c16680e381c60c32086d28f0fb9013e2d087c10c2e04ac2ae82010afa17fc2fc804f08de04340dd48478d2602ba41dc22f23c5203e1178e5a84bf1d041e888010d821b0c6df825e900704a439345eb8b260f442f586c10d8636fc73548018bce3c623ffc1af0136007482547df8d26026416647db8f0619fc81686a68f970c641c883368f7f08bc19d41d583aa07123ddc68f041d1ee6345820e8f3f1ccc80f408987c2143a01cc039055a0854044879f0f9505de099926a81db03b40bb47b581fa055a2bdc4cb0c7908e6345823888b7116c2bd47a99086110a3bfc66906791d76147898a80bb0e2402e47538d1e46d2366c541022a073a356c389258119be3748e8a8cd31ba41cf41bb837e36e40dd46658e664a9a322c39501321a4c1674623872a1a4484445eb8d0a1ab22ebc13507264a1c96645c384f63b322dec599116116be33c91f685070a0c76a45ab8b323cca115c22b10c516061c38389142115fe38a8e048afb16841d94575952e2ab20d2c1a5125106b68c990a4834b37bc0d681a51e090aae5e682ab17a9137e2cc84de8a571f248524079a08e002203bc07900ee3dda293c7030dfe3282282c5cf0be9036e64f8cd90b7232b2068c0d101b63c5a27bc5590b320eca270d003073d121e1cc8c428333433480241558332055215ccbfd193e0d84565420389c2086c243826d018a030405e92631d32080c21d8433008e05c40a2814d24b200ac32f8e3f0b9e0ae43d681c70e46225c804883d0a0a13dc265850d89a2320a282cca125be324a27bc5132326497a15cc5d1191e327c15c85311ff5138610d848704da03140608e99040610e402384e124b2197c32e90bb029a173c2fe8cb719662b3c65c8cb51976064633b819089c305c410144ab992a14cc642441f8e06107a243c21b008e195412880f90c72196c10186590c8210ec213843302e24964238826b006e1ba4083926901820314404815d238e14b42d384870d62114a243c43f045e32a41a784870942134c255859509bb162c64144d387122fc43ae8abc895719fc37791e3096a13f43d388430c361b242bd8c2716120d846b644a19806330c1b08ad0890f32ac803858b199e478c6178b1706c236321a7c9f914460d845274203808e3d8c10d80b1114a01c40da80b3016e221438c834f0caa18e407c825108e20e442438437213e080a246c3c70cdd121e3a391650595120e34981ca890314cc29e8afe88f3173c2fe4471843603e4128846b87220ce21a5c7a90695118e1b08c0888bf2adc55e839915b510de0b880fd17da055a203c2851ced10163b38b4283b717fc0ed85f481eb03d400443ff89ee410a1dac4a1098648ea1b4c6f30e1a08d42028c5721d909d638a8daf148a)) (q (ReplayFast.packedGroup 6 0x2342d78457101e3704553836115ae0ae41a78ac90cee16542998723115e22642798b7687e3161c52143df848a381c1c88e45066e0f7c1f89268954f0d8c2ae85990262079c7458fa707661ba426c83f311c2408c19d4a7f925e29fc1fa92e2901f197422bc71f09420d844078dc1011a1c1438f86ed190234745de86050cf21cc45538bcb09960e0c22b92c1145d34761b08ac899031c7c376839115922ef45e5c6790e620abc2658d2f1a452ef644c87230a660ae2157c6050e6221948d58e5b06220aba4d5c013087914368f0850c901f37042d7870506c61c7c376855d0b3204c420683b309921ba41e683390722148c5568317101e1282438c55d1d1605fc26c81fd02b9203e3988605211d13ce41983911c0e09147228337067e0f3418e831b021e04b401584f307c628fc731916718d90b261f9883910322f2c73441e78592381c122887103ce3e9c1fc92688b5f02341b18dc10e0a0d842d78b8d14ae071c39188991356227c395889910661c7c40782b8971b04c42b083ed1b7e01641d58e3f1a3a23845e545af86c62e340e38a570e3e0ae4391889711321cc437685af0a4613fc1c18d71173916be398871f0dda0e4425085af15912e36098856100b22e3444c8ffd0e452e364328845171a384c72d83cd045e3472407ce07048a203c0f386e7063a3722407c10f11b2371a2f3c73109fe459c86f457d8c0a1cc443291ab1c261324700408d86c60234100859d1b8204a414dc393037f21240df404f8ea2013a046c361159e0d842be81c70e621c141b1871f0e4622644328833011a32042f38ac9053619f47cd80dd1519179e39887050e3e179c14d86790941179e8508c870726203c19f408d8e0a15f40e38723113220cc1b087310e3e2b240468bbd0572318408785e6977b1cfc6dc45e781ba3e6a046c7050afa071c391889910ee21941b1808d1736396c5de822f23e645aa046c7050afa071c3918899011a179c64b408d8afa0d84564874107061c140e38723113220cc44b835d0e621bb45cd85af01190376703824501ba079c3738dc98636247c0534dc7959219548f68c889903043c094835d174a31845d345e798de179c640457d9ffa15f26e2cf1923360f3443288451c26371a2bec36302561c143918899108a37142be83cd22ba371e8f48697171b31d46588c97171a32926e2c56106c536fe12283ed10e12c867538008962b2c5433f8b20826b175c09a4dbd897642626ddd269066d36e65678ac9151a2af41c3829a8c8b1914076846e8baf175c48383e51b051ab64fc8abd0d5a2b224d5c7310dda27e456789ab151921ee7298f23006904d643d81350bae01544364961a28625841198b2a811b2e9c5d1808d174936de2cc8f0e99472e7429192c1148d0e06651838118752ef633c8bbc982f19ec60b4dad86220cda513c731144e13fc59bc67d0cf62cda5ded2090c0a457411783cd0ce52a9e6b08d22944b2ef45128665145126ae33e8b7c907326ac4978aa7107121c61c88e0d0616029c373806884b71ba412d462fa0fe21c22f5c55d0c5d144629e85ea885314dc288438b871610a2321c7070c85369e33f8e588f7312fc3dc43ff877a0ffa203c033080d206626b88189b4b077c85c4d9f8e961d1c1b9c2cf06e60b320efc01903be1d2c3a48043008a0752453c58d114d17a639a85e88d3314f434c42fb8e6a0bea007c05b001d1f4e39787d286eb1a141ba429b8b1a0a6a1b6c6fb06d9367618c93008cdb19dc3364d938de6446a2dfc67f0b7d1f462c987d08593381c164430b9c0e0c2a6c1d1d7167919ce237867310e521fe35786791e2a21fa6b9c1351cbd35c62d78d549adb25d41c7898c9acb288c1c78b349ac32d3c1c78a408b5f18142d74d5d97e20e245114d57948a0e2461d4d2f9a5e30da65accb51916318464d45af89964abc2d74d55969a0e3c51f4d47947a0e3c5a54d43988220047314c4198660e2451e4a4b98820e245254d418fae014c1fd4927924e27da69fc6fb09aa24fc3f1812524311f062cc876b0ab2130c2d585f50f82068269ad25119212c265848c8c9a3f347c65b4c25901e47ca53ac5850b2229d2516ca2d0b16309212dc31b1212096c9344d2789462e1a60ccc191a4b163490e4beb97d626ba691cc8125822902286c50d1901231629288c497b3241c5ec492787de0f7448490032525237646e8591124d34761d98759067d346e551838b1519345e1c28c3e9a2b460c5d74d13a1e62e92673d1ef1759338e09585a10421325664a8c3c99c332346308c9c992b0e245234beb8a7a47425dcc74d0ea20b1a53ec131127d29ae26885b90bd117662a385d888c7118c56b4a17862240721d7c3cd075d2826504858d0b2a29f2504cd250b2229aa4adcbeb12b6282250acbb9142e164c50a4bb98b2a165c5dc4a6d992a29b42c98a5c992b16542cb8ce08d8f1b1c64a4cdd823223625e7c53d0a662f3a615cc2b0b2228b2540c72f154129be5408a6f0b22349a540c58d0b2a2a02475c8eb148d3256671859714dd31e6484833898af0fbc02883b28c63158420685610c62047a617c8c711b234fa11dcd35047530b60fe85fc984f32842998c9098233cd47838eaf1ec12ad65568ab4981f3474658499ba1fa266a0cac1950b5a350a5f6c08d19312fae4ad8a6a973b2e745234be196ee27e25edca49071e) (q (ReplayFast.packedGroup 6 0x134e1c884d2821701b439886ed02162cec53984b50f4e2e6c72d806d166a08cc55b453d8afa07e60368bfa821701b4600836300da060c6e0857d02162fec1c8853d1806070e398867923c622bc11786c3067e043c31e410b9aba0e4404c81290b461c9c5f981c303f2042a2becdc10afa060e03686ad00da1b4c382806d0bce1d843988183166e22bc380806d0caa30120c1c06d0bce1b4c3b08dc10e620e441228e45067e0f34087867b1836060c609467b9c8a0f34036873117f22fec33d86988ec3179c03683631b82113e6ae844f14e51c16600853d17f51b4e1b185e71b82175c5c645e780da179c356d19f2309179e03686ad00da0d8c6e085e71aba1c7c36987048cd304c48f182c3045e0f346d1833b0eb219a2382c7310dda1864260872d17f2300c59a8bf110962ffa369c3911b4620ec25046ad98022fe4601851117f5179e036836317f2179c60146198cf219ec60a45e7980214445fd907117fa469c29b8dc4859324bc09882c88bbf0e646d8457d86c61546098805889e7020422ac07d016602f4102c30d0595063630c86c909e101b60368fd081bb14cc400409b8996229a046c68b01b901b6036808d06c61c7c3768dc10a96115404d836115922a341a78aad0b2a0c5c0c6839900f5026e6e0806d06c6168c0948393112a11541b1806d1b82026c32e91dd09e5026e22a8363011a01b46e0854b0e621c142ef857d06c22b2404d8ca31172231204dc59b06c615441e085230bce1d5c3a884b90bfe17d410285c1089a06bc04d801d1029179e1f886050e621bb48f188af045e1b4c50b83368afb3704036836308aa148c279c08d0a961cc438284f288ab0d8c046806d1b82000422a84d39c0e0914256812d023a0c2c1f18dba895b0914349833d095a1b9c8bd44ad848a381c19e825d0dce3d4222ac71f09420d8c6e0808d00da152c2698d1d08aa0fc62ca83f088ab37041b1806d011a000426986930bce12b4382854b1a3a12e43d986050e621bb42be86d30d5a115436787608f670d8418b8ab48ec318142cd869300021cc472d8e13045e0f3419b84730dd20c4436e843f20c221042d3903c8d5b181439886ad18720c5c22a46d3899a138c61c8a4307120b0a2bec6790af912b62a880010df6223c25f875f04e60e942e0800925aa4184256843c8afb1bb439188990afa0aba356c7db195515f644c84cd0af9179e1b1808d00da3704269854b0e0a0d8438f8ac914b2128433c87310e461ab444c457d9486061c61c454b8b3e1a6a269c0010b4604a48d884d307ef09141fb44d38e3e200c838870506c212848f98acf159208bc29e920881bb15442cd888f097e1d7c10287ff089901b61b08ac7011a01b46e084d306c60374317857d0e0a2d9439886d306c21bb427e900909821cb439585e70caa152c3b083430a362b4a369c06d1b820d8c06e862f0781179e38f84d3011a01b46e0836301ba18bc2be8b6514fa1cc437685e71a8e28e42208d551a8e1edc5ce83d1172118be100859d02520e4c44644d386c602340368dc10c5e1b4c53e90e70e621bb41b084d3159a2b1c4ec865115a5134e06e91970dda1b4c036808d06c6370453e862f21ce1cc425a87a706c21c7c26946d380da0d8c6e080dd0c5e0f022bec36314fa439a0f3c68d01023cf206ecdc107be370406e81e70e620d8c38f86ed21c215f487385e7896a0d843d384d389422b245988ac681bb134c1b18dc1025203742efc3631b8215f6382871f00f60d8425091f324ca08bc977435d8b4e0d722a5ccaf19ae46e4666435d8946095a0f3c1e700da023441483cd06c641c453e83ed06b9119e2cb858914850d761ae8de7168e284c2cb82c283cf01b4046836320e229f42f381e68703402c5d941e786ba2e62036c57d00da1ecc0f391970a96453c1b1808d00da0f042338a4516a61cc437685030f1e0e02233d1970a5e1cc4376835d0a0613043bd86d308ce04c434d8a910eb223845ea4467a32e284c5d18b2b010e119c1e683ed05862eb2233c52f1522043c5d481b30882177c23347b38a7a34720f3ca7b1b82152c046800100da1cc438286ed229e079c1b083df24f619e430282c323c612d4117833706221ecc2718ac883cf14bc1b1871f0262079c54883cd0586128253dc54b09a5296629e8ace89a71c7c269834e81c3038416745e7870a3c322a5c06d0a9614f42bec361159d152e1b1808d20e23472036c7310e0a01b48cb854b229e0f04457454b80da465c04687310e0a0d8c83884f386c236e2036c36300da37040f3854b229e1c14376872309e622622a5c06d06c63704227c24523e501b6398870506c637040368523089e32c463a858f13a222ba227c705089e453c1e085e6889f1c14227920880db1c14036914f0bce01b40468dc106c61c7c25087050e462264904822f1a86152c2be406d9b821c145cd872311322194612836280af01b402b45e78e621bb439188af1132179c52c48038402200a0f3c13103cd15f61c886ed026236b42be43f78d1e0e4c19b86e7063a0c6c1eb83e307ee00aa14dc5990262080414d477f8eb21d5c95543f99f4e1dfc1fc925c920f356c2c58a7a90e3241c098881904b62fca407c68f0ace19541f487750972072c0099127087916be5e78bc10a6e2f1222bc3fd08790ae62cc855d10e210cc1d9408d8e621c141b1871f0dda) (ReplayFast.packedGroup 6 0x76a3fbc6ef0fed280663e87d1191d24de49b8d8a93f7353469685311af527ce36d929293db06dc17585fe839f332c63e81cf191d278634486831a19237e3eb8e648e03180446f408b8e46226441988652412318c6a58d05011634aa361c6ed0a0222bc3b186c30e0227824f3c3b1005905f60be8f7e876f0edc83e449b824a04dc37d802b0fae11721cec2f7073a317a0d0c7590ea217fc2fa843d093606822decd550a663582244c5210911076e2de922b03b5278e3d688ae8c6b180c31a405f80be11ca4f0ca5709de32220e1c6a50946070a4d5c9ab08e52776342850293b3311c1c48a5093a72cb465d46658d1219924e7c4d50112242472b49c78dde4be20f7c9bf03de293a284c68b09760f9c284497792ee16444f049c3938e274c28889e29083164c89e448381320f6c2414387870e401a3c6c3dd12110e1e731884119290ade15b8b8f0cfe2e0a0b1c38716b905860b08ebb02ce3d0a0b0c16302c23b120e6c1cd0f1918de0eb8636935b159c3ac875125e5081e21585fe83b7076c10385fe88bb04dc22e49958c0220ea4acc1e51d2924de634828b1705027e0ea809f016a2daa1c3c387188906260c48b528c67180c3198c5d0c35152e698854b189d22361b88db088db1ba4236453d911a14f46c6493599422ff41cc8c368ec31cbc6d04195832a1d82493d025199523f66948d33094e339247dce630a6634ba29ec67f0d0a3432163cbdd058d0fc629e8d210b1629c214dc3f1053519be2ae81310cdd23e6487828b1269237665488ae918b158c206874f20dd097e3db8b9d1a8e097c6aa41ef83de32e244ac6870cfe2d6a447c60313d52236340867f1a0521c6801892690ab180c41d484b8b2e4142420c25f188119be337833890771bbc8604819936616b44da4807a29618f2401c41508791ffe399873518b100c691c80308f7f44946b447bd926e257c4b3853112c515f67f3843c871f27ac696853f1af50416545857d1a1e0e3c08247b38f661a0c340867f16c51ece3d98b810d1234023d9c6850d0e2d9a0cac1951ad616a46a74761832a35f215bc6830d0e3632097cd11056e04bc2d48d588d5b23e447e88ff0c3e23ea2c0cb3d047a090c57143b98b020ee451d46a98d5a1aa23a0ce4f04fe3042296c1730a5903461c7808724f900e67618ee31dce3ad476d8ecf1d8e03440d3803887f319e433b8b1681d703ac1fc460987421d541eb44ab8c1212aa0cbc19701060eec38247318b721e7a382d26918f10a0e2cf847a80d701ac6da427d85063924767827d1f610a0e7de82831f411b4e0298100819b033485446ad84f609fc77046a99dae0a1c7df46998d3209ec13f8ede8d333b541438fbc8cf727b434189948cd3273c4f389dd0f7a270a328c38914d518be013801d027518666aa84b48bcf0a1c142827f1f3d065e0298055067d064e0cb819288db1b9c1e54115822a11b22bec9f31b0e07bc545454b85162dca29ec5950b0e29e20c9cd451b0a16e40c94197a3ea065c0c9450ba37a1aa226ec3370672014481c44d38b62190a236c5950e6a0e2431e4467883612ba0e7c603039d118e5e68cef0b0a33da228c59b0ed61d7c25f880703b6435a227c607204a142c319430b8616321a1d3c59907662f7c3b584c310aa0ed40ed83a686c731bc29d89ac861714cc64b42c988ce31c42c58a3c854b27fc2c389fc8537137451f41c390ca21dc70991c523e106fe500858b160d042e6248e7924fd025e3818537115d02365f585430a82321203dcb29154501b60368c0700f601b40df829b13f501ee0858dc106c6023403d868f053601b40e187310dda19541f48775039610fc04b8d65167e130439691ae812f0e442568097023a0c2a046c06d0386023414d8dc1037e01ec376846307be359451388810d4e2cd417c8ab685370d8c085862f1b8107e625c90988387197403d41bf80f6042c1b18dc1030704c44ac408d8cee305a03dc10b1b8201ec1b1806d011a18bc4fd408d8b061cf43a086ed0aba04c41d983cd011a28b470987a700b22892046ca7d053501ee0368c0302160d8c0df8dc103061cc403686790c0a0b2416191e3079a08bc8f981f90386023415281b90622113c37f807a889f1bb423688ae83730cdc19d87570ea204b40e581b90f550a9659c8c1f054a30720e1d1e3045e0b0c37686790e6213f43028391066e0c445fd81c309c61c8422841f985921bb433c873109821b3c0c1806d03f10b266e0810b00da0d8c1c18d5d04021674094888c837f1c7c25081bf1b82469c0c1873100da19e416488af17f614cc5fe42c9a34e042c03683630dda0e0c1648bfb17fa2f2c86341bf80da300c03686191b82060c085873106c61bb40df84c10d9e07e20dfc3831aba08042ce8129037d0b264018a7283f32fe45988bfa8307042c1b18dc102624a7c374833907061c7c33484a0821701b41b1871f0306042c0fc8c1905923e6a12dca2b0b16308a0fcc18300da0d8c22781f90aa21c120fcc10b00da096c69281f884b7113c085818300da0d8c2a58131234e20644388c2b11ba482412d87be889f042c0c1806d06c61c7c5e991590b2247a4511410b830601b41b18dc102160b24382853d06c6060c6e0810b09a601b4227868f0e621bb46008b350cfa130434c88af05260f343808c050c1219441eb8ab708c62fc411782f91045)))) (q (q (ReplayFast.packedGroup 6 0x309c132450d8e3e4292256d23302cb01b4256850d109a05942cb8535943625d20b2c06d0d0a12b418c882f0e96143439786ed096a1e9c29a85030ef61f24297884d07222cfc0b2836b1bee08cc4d889a712ea0f3428c8651239a0e9c655416593f225f404381648a6b20a43808e1a8a1b439c03684ad0e5e1a1437684b50f4e14d40a6872f0d0a1bb425a88350f4e28d4087882f0722143433284ed0d9b2d349768c8a8ccb2b545988ac88c2324ec29989388a6b14d41b589bb166226ba29ac05715aa181436644618e5e1a1437684b50f4e11845a68ac91d3a3222276c3d109e112b6397868500da1c7c3769255029a49e4256836713f22af43288acc895b1cbc5098b990ca22ea2230c72f0d0a1bb425a8835154e2fb220bc6030f4e1ebc8368c62845b08b41b3895682d71cbc42a416582d605940d9426587a20992116c4ed04590e7e26885e8867b15043e4428b8c062cf2116cbe50d022eea0efc611045906a61c884ac8113135c044404980e236940da80470036367c3a586e3008a0cf43a486e100920e7c6f98971053a38cc71c801d0e8e42b420b8e3d1baa11840ef8e03035229741458a30835b06b492041dd8a6a07722f4c3890bd1107e33c841e8b9b432c63e43758b260dd2276c68512d9113e17c8518815b2c3c573851115ed029e57e8b130a222bb2049c5a70b9901d69158e8680af19540f9871f24aa015c34b844e80af07cc38f925513ce29b4332844f09da07cc03a80a700ae244c049407583e61c7c32e807524ea3c94852916b1c221f2444c859310ee02b463d466583e61c7c92a866513cf13b40f9814d142919960f9871f24aa13b40f9814d079a3eb44f3412794f61992056cc33169602b463b4093828a230202bc093024e015a0ddc1bb153d199663d8b5b0cca32aa227ca6d09da1974227914f00ea07cc38f814d15821cae93c85372481113e32e81f317d232a416481f300ea29d46db87ad0e3e1bb446e84c109fa1cac8048f2524f242942278b7395a60d9c5d7491392260d9c47b472d80961cb2572d0db176529d60f9865d00ea29d48738a1515832fa42954a7583e613b438f8a73829a495203ac07515c90996376826511321c8c35f8de284cb20cc1324a6d83e645c2295c71f0a55285693a853324f1279e38f927524f242947b58e4a930f10cc1eb402d87ae2a7c016498595560d9c50a422d863e08b24c1d16525160d5a103c42f040d25ee2c78b8692f310ac7ff4969887225624adc759059d23c60a3871c91c305fc0eb815c89db07cc6e0426589da13fa0ddcdcd04ca06ea396c2c705b21b1e05b829e83e70f7c0f98393105e01b20f9c65503e50a96133822d24ae052484841f383e601b437683c1054a23c4417865d23be1d5c3a8875907ae10bc215814d0e5a309c39786c716ca071c27f85f51172169c72a472d80da0a94478814d0f5a19748ef83c103e61bb43918ca90d8e2d946c042a5854a197441c92328cf712fc0be42a58e3e2a0403681f30dda0f0415288f1105e19743ab87510eb2477c1eb8aab130210bc21584fd09fe053480488990f5a1c8c53a85f50b4e19ec8128ad28cf72bf42998b04854b0f0454081f30cba2b6c47082a50cf61bb4260872d12b61504564495b930a25e44c18987015a25ea33dc67b0a822dba478c60d0c1628d4109811d165a23c44f348e187822a04708889916e62b2496089f890730dac4dd89b9032226f20f9c3ed00da0c645398137024a20e40f983d711c2230246ac53917111b1e4ad8a6315561b1c0c88a6c91a72bf41198b7491a30794790417782420c6437d823d02ee354c24688728cf72b0433b867a919f234c46888cf0a2223524aec0811e4e1d5422a495392d2254c1ba895c970301f4059924495d32ba456c4b778632215a5b9ca8d0cfa2b525b4c44319491dbe381876e962b09141c886fb0fae3cfc002869304090fe61fc8b1496cf12c423e48f1844e230405e826c9187230c4784b6380aa46625a3c63902012d163a8833890f30a2c43c46cd95922b444be8ac70d9a27e259fc98d0a762d3a2d5c7e90b55081603e80b30409185e040807d016602f430b4b3d8b2e20ea309c0210046184a59dc6fb101502c60da80b085971d5c94e40b181620b2a59cc993201d2cde8f18cd095d32ba466a4b359a06359c2208d8a91fb1bc447e8e6e965b0474096802a90f321e472d4b29861a28ca58bcc7d19a211046564869843e21a2588cc65189e14c462a4a8b951647fa583c2010f552a7686c92b492af2a744ab8b1695e308cc8f149c599f2339429f89c495d30be45ae4ae18d0219fc63a49578d02255a53ccae114f216245304ae18b2e162c6794ab5884a193a54cc6830cfe2a62556c26f1d324b92553c3d121e901a60348391066e08f43824a9d8d0a255a521cd511afe14c4698498194862a743448ae892ff26042a1853712fd260657f853b13012a3e2c289fe951716142c78ae0854b0a942c5859515e110663f4841900e129ee3418681169529d62408b11160614c457d4a738efe0cf2535c7330e6a2d1252cc3ed101127864f08b690d022e3a483ca75120d290e3418681151d28f60369252947704dc4304a398df60cec375822f132928b65278389188928ae6d4905b18c1289e69e8c611ac5289668c8d21088634a217dc58b05f5288e8fe84b4942f1bc464341db8b32) (ReplayFast.packedGroup 6 0x106c210842720c2103c0d081ab0b9e3aac519403580461c7c30a8663141a0e9c38090a502ca2fa41e685cd0e5e08bc34282c920a1008e0118035246a0e4418c8337047a026c116838724660e4418c8337047a08bc91a80510902048428884bb10f5144637f84ad011a131e9048801191512061c882f2870f19640928319066e0b4405d80bd076222143f042d18a8e135418c833700a21c143c6840108124164038857c845b00d41c88319066e08bc38f809b045a055491986ff24120b4491a4349824221ea168c71f02aa48cc70888991066043c65a422d8046196401a809b2466029c70888990f460e4418c8337045e1bfc90487d90a6a48d40878023045a14240428a770d5e292c0d9422da466029c708889910ca1f6429a8319066e08bc37784ad0d0a165c0c38c63187d029e4bf836b0cca26d204dc14d0046196401a923502620e4418c8337045e043c3d681c70e46482444c88331969024646388d9192501866178c90806b1c7c92a814d0046196438f803505f649e492092750f5a132c3918897107a42942d88512806b008c32c8561004600d402c83e70976018428480130122019421e4035813600d40b2409b8ac222dc264871f24f249040d685370edd00d6117871f070d008e38f86150cc6026c1688001082208b44179235045e090c11e810f0692029c00f80831b3a008c439842b0069008e0598071017e008c46783fb098e0dac21e852f0d59029e30a871f0cc6026c168822d246a00044178243047a0d2408180a707ea0e6c090887b015b3f9c20040a7800220bc11e8243246a040c1a48319045e104428387190c5a18541a080a70dfe0fd40908ae306da0eb43a3898301620bfc1828403103a427413182fd090214bc904866906d602b2240c103080214a459043f580020bca1a4c4110a8e1764092905902a63f9c03885cb087a0f7482a42d185a21f2c11642d18136185438f86630e3208b437d8319048608f491a839105a205542b682f302424a141348e270c72080c1a486eb09920fd42d1887b02ee1a4c215920e87eb1c7c0aa856d0692043c18c86fb0e3218546a0843d0946029c38f81551c2222843bb88991066336c277848113ae0dac42d89cc814f270c1b580a685e70c6426e42d1845a48d418c871f013618543318719024a4a1431c8319048608f491a8719024a4a1410183190b8a04943ec86fb246608241688f1105e611dc47b899e85a30dac4ea88cd0006400c085422da2e2026e0a6822d0f96185438f822d0a220a5c34982d1072a026417d871f24f2490493a870301361c8a168c2fb0e3e49e4920927517d21c0c3918899106617a41688d9a852f1a4c331856100b2167c1f3908b241e0fd40ef829702922d9c21b84b1012216be21780c68a2308b430a871f0cc6059483f851104470e5438c8561025622dc8cd85a123621ba41f785af03be088c14b929886cf2e141b3892c8b4b0fe41b38be2883f0e5c92b422d8c2a1c7c331822d083e169491a810f20fe08bc52b81c70c3a398c697885113b116960e386930e3e08bc93c924124ea1c0c265858d0e46226441985a5072a026445345a58bd22fa4409441f8c2a1c7c331822d045e01640988387a4f2490420f8f24845b1c7c117822d0a2241fc3b68a530b4a19d40e38615070e204a2d2c39109e648d408e8391048641fc18c86fb0f9a39e420585a50eb618c41349165165202e43c48453001118c638c83570c9e052489b45118e3e1734920851124e908b61168131246908b638f822f0c2a173493c9241045a1c0c29b858f10261c8c44c88650c42433c5f441c38cfe070a30ecf4f23c6213c66744e7922e236c48d891108862462194c8330fde2194377861d206e0ca427391aa8bd3295c33f85e917650b4652b8be9038e1c8c44c8833115e1cd4168832f186e30ec6308c348bd3293464e8cdd1919010604080408247048c96b45afa00618c2247c59d0402123a2accc830b0a3212240caf315f22bbc2ac8adc885f198c207843c873710bc85a437f8dae1b4217dc48106ce16ba0e9c0291f0906c621590be819b1cbc281878f0ef613fc45c818b0bd20bec1bf90130362074c1cd80cc84f709ec62f48d3943e16545e4472d8dde13fc6ef82d1046e29aa380c3e7074d096e12d85910e0106fe0df8591151d1c062c28a288ab316c475243a78ab20e9a0b2c05702ca31d4380805702ca3252380c05702ca1c04469872d14d22e6c3768cc50e5e13fc44c8c970f924a94185884d136d234e46987010d12059402b87cb16a9234e02b816517351ebe568836b136d1cb602b81650e3e2b44250836b029a26da380c05702ca09968948bac82cb05941c1806d105e0992286c72d06e509965f4816481bb1c0c06e416580da059413284ad109a439c132806d02ca12b44268a35021e1434325cc6f18fe2144636450d80da05940a684ada3b22b1a132c1652195044e0898e1082cb05948a7816500da12b4286882f109a0e440a681c70d0a09943e488d31025143628681650d0a1c7c397864b0e02388c04b92788e032eac04b8ba68c9701b40a684ad82ca1a140369171063220bc919874b0eb21cbc3e486850dda12d43d3852f011a192c4bf836b095a26d2325c4d51c360e84300864a8ccb14dc4d844ad812e26c20b2c2c900da059433284ad109a1432332c4ad02ca01b4342814d1922)) (q (ReplayFast.packedGroup 6 0x35b43438233030e03944d78595134e1f24828883b09d2138c36580cd1365039641483cd01ca41420c3c023131a1a1c29a92330dfe1c7c0ed923d030d076e4c6897d04661a1c6b6872f063218542cc82970a5e076c14a8c5701f24a1436d89f721160f344258362852f263434386ff0e5e0394457427d8b160b0a0edc82f02ca1d4425c81da845b02240f092330632008c30a87d910ae1cec1178295021e014407c822d0e360d5c1cb827d06d62b245668541022509f691989af1366133413e88b914bd09f61c992330dfe1bbc15789ba845b008c38f923d250a384438c889910ca08b41b58ac915962b4c3018578845b26344be8e9d1371023604492330e5e008c0468535045a2264708827d06d6150c567427d931a26d44be8d6d13761644578422d8dde08b41b58a8d13522b3a116c6ef131a26a44da408d845a1c6c04481e124660c6401186150fb2215c39d810f00a203e41ab8397011a384445a8899103220cc1b5825f9592231c566422d811248cc39780230dde029c708889911421ddc116853504be1a1c5be9215159d097e5a78b5311aa2632116c08903c248cc0538e11113220cc37f83190fb2215c39d822f021e482465a422381fa4a120ffc687228107860449170813f44ec2ac4089829a0224293907f0046027c0f0873d0d0e2d345a78b5f1416132c2998b5116821c8c2dc920083c3022404f852720fe008c3778187184e16f439781a10536130436786cd0a662d3c9768c9a83432b242998aca830f008c391889903420a6c0c341a195922f844fc8adb0e5e4b020cbc10b1cf20a9206ec52720fe008c0e381970d0e2d345a98b4f16be132c06e41978e46226401181a114ae061e0cb86ef04662d040c38a0a83432f845c28135915e1f24550409f8112154404f4089811249e450a80230e061c7c06481a081bb16c43b74089813e008c06e81e10ac2016428483e70112449c8c386590269078638f86150cc6027c2b0908b0db60f8418f83e700460c2493c8615049a225406e859f0e3e099c0ef8357006a0ba40a484b1087a10bc1fe8d6f03c2185412690f70e3e49047a785370852204c13e89a2826b02e425e880281bb47a404f40c98c2a258204fc023013e037483f90e702ca08bc0648135032e16f4613872f1076180c32c846118ed04d68738165045e032437781350b7a309c39790511612071429983d118dd071651f8b4d18da474c28c41978782204a09ac165045e185412f881281bb027c38f92790b9a037493a409f8046185437c809f0aba166409a8319109a04c43378295253e0ecc3a8874b0db600144688357075203142e78978826b027c30a8023026a05c4126816482e31664100812b038a17aa09ac09f0046013c0cb8164813f008c04f8319026a149c4268131045e0f0419c875919523d3c06488af241a414204fc0230c2a09340b88023013d05c60b886590f5a0e0c011871f0e560324391889918e61cb20b8c17107061c7c01186150f6607fc0b2919b079a490493c85cd0a6e163c381864683ff008c0cbc615049905c60118615049a027e0b2812b0b42466c4a583ef03fe136404f409b8c2a198a030c391105e08f491a805110e100d60b883b28047018438f80230c2a026c0e18659006903d63b5868d072220bc11e92351152054c2a288290b3209844e789ed032e426c0044035813601841c8882f06321bec12186150e3e008c01a81c30e3608bc91a810f0822153407a8081010602cc1d8845500e20d5c00486930c7220946a0894d0f6210f426484a312a616fc46b836b11fd03d62a68391105e08f41219235020621c420083f502a21704571848306da114c07a41c38e360e44417823d0632198c346876b0986022c1ab81530079026e01a809b01e7007c05d8156813701841c8882f047a090c01a802310e2026c25682f309062b8a04dc0230e3e01841c8882f047a090c438803524661bfc117923d098d022e9318dc30d7501868b88035829a018432c8023006a018491a8131025a41fc261808b017602fc81d84788117008c01a80610ace0e44417907f246a22b404583db08a1022e1178131021e022c82088fb21ce478a045c7ad0f0e022c904873d0122322a030c035072220bc11792350046159c030808108aa1d343aa816f0bfe128c4a285bf1285018601186150e3e159c3318035246a22b420580610d26166c25c83db087a11cc3f485f30919018601a86150e3e0e444179235045e04c4087907f0046031c1cb80f300c21bfc04d9209100229544288ce880c3298c03088370d9e396c66940f3995203cc61340c78632198c38c8391105e08f491a811d03c2159c0988357029205bc21b8269018e403414f842f0be62c52079c7210c2a33fc04d853314aa03cc9778ce881e70f4447d905081374bbc6454035806a285404d865924f200d450a927509961c0c011871f0c2a1c8c40088990b9a21dc349859b0446169479281c30c0a03cc33941c38e3e42943978723113e1e0c93a88010b9a226437786150b4a3c9430281c3241246ac1c0832711a614aa111c71f24f21c0c01a8a15045e06869048f248137008c38f86150cc624f47928be9053619e429540359226008c30a80350cb21c7c04d8223052e059204dc5990aba262c0e98c57157e499c133821d013617ac219919a8137052438c835703c216642ae86312166) (q (ReplayFast.packedGroup 6 0x456264836880d3003c0a6865b15a6198432d806595962b5c56d867f06420ba2007c1150e2a198400780cd246a0e44417823d04860c6403486f50cb6053c2a98ded02061204200874d0e8a1bac2c085a7078a18041df83c910e601946598cbb0c8632da032c391105e08bc30a8cff0c362194440886b0eee0c6413d80650a7e270421189bc80cb48d41c8882f047a1784251843d00ca1b1c058427b991a09e46364115801e033438a8661072220bc11783190cb60c7a007c6150cc22394459800f02d6045c32d8114822f1c1c20b88830d4e0a0413d400f819a01a4551800f0cc21854472816b0cb61cbc1b282351372180c746883a801f114433088b30c2a23941508341159205ac007865b15a5003e4be88f311ea14fc08b800f06560b72007c7070c061cbc37784fd031a18f441d87c70b920f541e784cf001e18d2034c0cd0e2a0a4418c923500d200a42af83dd20de1d3c22e42918e2a1854330855f20de2394459816b0e9e196c09c8291022a1c1c1ce84170502473a211c39d13710a462af871520de1d3c09c816b0e5e196c3a286610c2a23941488e9f1c360f34300807b110d0a4630a88e508a21bbc148832195460cac23c429182d61cbc27f88b9159646fc569416b95b649245db411593720d945d740cd822a198432d816b064241fc2148b8514de282414880cc864305ac08a86610cb6108c19084bb1a3e0a44644858d196512ee564858d159d0c8608a86610cb615ac0b58423064218541268309029a1cf423c84bb05f23ec425e8291196512f62ee85d30bb63e3c7d9903f1f5d12ee65b858f0b2231ec8f48a4c88f32b6c5658acf15a6316c8df4423829a2d4c5ad8b5f16ae2d3c2698a8c864318542ba8585064105ae38a81150ad641bc3a8865b0cc2185425d8479019241fc0a6882f088a41f4117810f1cfe05ac3db8bdb05222f820b5c0c906321a1c184816b063e1a642118ca10a6232ea211d1e30dde1cbc28087631969032626380c90c2a09343438309084612f43978e3509c62b6a25ec68720a220ec3018baf19922b4c07282f909d23ec223cc715022a15ac83787510cc2196c2588319105e08bc23c44bb8e2a04542b5906f0e9e1984184865b0c2a10a412688950976032425e84c79a362f0c1488d14897b12f4263872f1c6a138e17c8cd6898f20ec0ed8603175d12f65518adb0e5e076a25dc6610852196c258447988f22d6a258d16b01922d7c397861516fe21545ab40cd819a2db42ca8a0e88530c642bf81311689108e689816b992205ac644432193462a541198b2e822b10a4190865b0cc20454211442186321214210833b08e70a54230d285110a03040ab411586321c5433083090c2a11cc08a906f0e8a1d445e8907d105e04cc242810f01f22cec1ab84c90a420e5c04f8461096232dc65982f7197512c630a8b7f09623234664853f18ce13ba258c47905f212c46448ccd194e14fc2d68fdc8963318c17b886b19221d8c29f84ee822b1c543308615063214bc2a9848517a20e0c52b861516fe11842588c891932292461f84cb022912c63018c63107621ac39a8763186a30dc6fe8a2e890b0c645bb873b0266048407c928488f32d5c1ce8b5e88c311844de447386320c7e18f8ad68847196c459830908a2185412684730846118422a836505f22e9429f8fb088e7154c22888b30c2a2394377842308c20d948b58ba5174e2ebc5db858d05050c8638a86150abe198483787450e9e1d4432d8321063241f44178137093603e411092e6864322cc09c8461063e11541b28291175d0c7e56d839d15a504e6374831f064225cc2068123027111864be898d052226e2211cd1b151a2b6c4be8aa315921a1c397842288ab442c5954451959e2eac1b289b4885f25d41b28a12885308bc2148b77019110a6117871501920c644178a350ea241bc6f6855f0cb610861bd814f829e4a0c111414f86ae053c3da440f8b5a2c121fec3e107eb179c2e18ec887c30a0413b82851da10d3628a834c87b7223428d4385870a2ed21cfc39d19650b7639f8c6305ee317c431886505ba402444090250d4a1a9c2db92ac870f2dec8d08a1117262d243288b7886c7152c8888d30867b1b043028fe320990cde6eb84ec864f1bbc2c98aa685d31bbc33f8282858700644b986e9250908de34382368567489458383f0855f161c656418d8dde414425a832f0f4e20d40c642a58e5e4a3211bc23710750a6e397892485071c341414297a1f2369a141c5b10ec108b6159854b07a2342c4118c4a81bb08a4163408999d633e45308c4b19e616a41cf405f8b3e017c14140238c2a1c7c01180890042005c00f80dd049e08b492a827d8632217451a422d8c2a008c04480170042093c1168319105e215c3ab8759129e0592116d17101bb022400b80210046185412780dd1226020c03e907f105e05943ab8dfa81bb18540118089002e00841278913109a053406e41e18dde31320edc23703fe061e905808c81cb08dc04640cd8b1a1212046c6ef224102260118089246608b429a80cd06d62a345f08687011a2b242ca833c811b008c11680cd06d62f840448535011a039441483cd159a09f456a40e5804603341b58a8d0d0e08b45f080890a6a48cc37f872f159614ec457858b1599033604481e1045a14d404685d124661bfc39780230dde263446588c912fa) (ReplayFast.packedGroup 6 0x1d643a58757001e008c30a8ae90612022407980e50e320a5411786fb06ae052407c8269000a01341dc8b6722aa2cda072c7190c2a0a544d2806906324a1407c804d00a20154034831906721d643ab800f0046055c98180c3025e42b42298b171fb502261848023001e2ba430a82b7077201a418c86fb0dde20bc51a87570e961d648d0810f01e603ec3c4907b230e0454098811d0426019c0cb836d09fa12d401583ff078e04bc421883508f63f6c0728a2719a211040444115946a0c641a881118e32088a07dc71900d2003c011831906ae0a6443a8c450b8a04bc7e48fd906f23df2079c00f013503965388a25189d0336377883b096a1b2430188351a5a27ec277408d871e18f46964081814605fa034c023001e2ed40078023019a0234040893d19aa19fc852872f01ca03cc64780fb0b9a164c1e8806906560cb4310814d10d62c343b184cb09d903ee1ca85670b3a080404c87270972070408d816913b503ce49e8cd5040247a48388ce30b9a2c340c08cad1e4a16e407d40e5801e008c0668081127a335433f85670e5e18541268b7122fe2d741848ae91f6203cc64782af01ca13a40ff40f3a3d2013e0278170811b02040668023001e293c81990a50e5e03cc647859500d217342cd808d19aa48c40f481110cf23c92088c59502321bbc0c68503079a1dec08b408d8b2a0464397800f004619fc872808c81e703cc011800f149e40cc852872f019a1bbc0888cd5074e1c041e685cd0d0a165c32c905125f208d458e4111819a166404085670046003c52790330e5e1bbc33f81110b9a165c08a808d2416414a08ac00f00464392088c5990ace0f9c40d908b097206ac6568b0d099210fc2c5873081e7008c00780cd010203cc2b38b5d0d0e293c81990a50e5e044434390a50e5e1664380811503b5045e0d980850f7104562cb85cc81e7008c0078b5d22fe293c852872f019a02043778ae90a3217342cd8567001e008c5ae8687149e40cc0798111991e04642ca80e481e71a1c00780230222076a066c00f00462ed40079241004642ac7928ad9046a486c8f140c9a3421bbc5028ac3164e2c0c5918b0b0cf21942041cb3323010206007925480d31a140c34017887e1e7a007c6150e2a003c010801700d2020c18c80810ece41bc0b99259067502060418069001e1c5430a8df5063202f404087150e9a1d441d88205088a0d5a041c661001e01a40418615121636bc30b80cd013e196c06484b0819b15ac03440838c2a003c48580691b5e02f405986ef0ac615fc3a787510ece3b2c0a687eb061a2254481893101063d3c280877309ce08d48f189428107185448588ef23ca06fc0ed4069801e02ec00f861500d2020c2a7863a8107020c00f8017004209f4127923502760e4405d807d01021c5437a8f271db225743a492d920de195c0798dc32442184c1a640838e2a020c3b4855a810702fc05d80f3085a172c3a78d8908364642034c7151bd2033430a800f121602cc00b8071017601f400f807f00d204fc1068b81085e06941428e4e80d3033400780bf017618540348115061e172c041411581e6003a041c90b017a02cc041807d0102185c459830d08aa24341a982f91e3615dc7d940cd91ee003e38a8de9001d019618c8421246a0e440a7823d105d003e032809f001d01960078065019a48d41c8882f00a208f480187d91c2a453a032c00f013e01940078f4f02560164639406588a2003c0328767022a15fc04f4115801e1614034c06915990196007858d00ca04546468c910522196c64441158976003a032c00f00ca16442c2858f022a09d4095865b00b233d4231829119e104562c8858513fe04ac02c8a8a80cb196c032406997520d944d94065916605ac007858d0b22163c39e80cd0e2a01a4837874d0ea2045403285830e7a185409c81bb0246206c2318117158d06ee0dd821b18ae0942091c2c3250a00940914115885e27e2034c00f0b1a1cf42af80659912045c564400f819a1c540078065246a0454034865b072220bc18c8cbb045e0e7c65b41158e2a1d9c0b9906e80d3003c03280cd00d2045432d8ccc822b1bd4066800f00ca22b418c8715022a41bc3a28e2b10ce0e444178429246a41fc3e780690646057c01183410cb605340a48437087a2034644836f19321fe429885b10ef23fdc95c8ff4822b15ac0074069872220bc1179235021e10a418c8715029a01a46488cd714563282034c22f0e0e0e746468c9d19c2132c29885b11bfd0196330865b00ca32ec6598acf052232da032c00f0cb619840348065199a003c330865b00d201945d780cd001e198432d806900ca33240a68114830f0f440c641158cfe1cbc64c84cb0a6216c44e582751a2e1bbc0c688410fce0f347898c7680cb01940c3860300ca09ec11a8291022a053464e41158e0e1cbc30184cb0a6216c408a873f065220fc28941158e0e1cbc301883b064a0782032cad3029a0192034c00f0cb601a408a8baf001e01a408a8661030f2edc1488bb2822b053411a87150ad641bc3a7865b0cc204546668c8919921cbc33f8d17030e414208ac66105ba0454646829119210b766508c9d052319fc08b41158c06198408a827b99ae19fc75086cf1d46311a08ac6610e5e16c4321827b07020cb41928115222909ee30182350cc220ec3428c7b1886016470a8315021e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a48d083b90c2a036404d8b5d04660c645e887590eae28d408781110c5e018c0258053191e33441f89149215a03d619b8c7c8137262404d8a0480c701a451a861506322f443a587190df62d1a024c03b00d20c6430a804920fa20bc088813701f10126001803b0e3201a418c86fb0c2a1d2c1608049066a0a54942800509ed012618c86fb146a077c23b89088077000c034800f0c2a00ec02487d916ee0e4c39d8133021e070c38d80690632003c37d80230c2a198c07c835719a2323c4cc8615101609cc264837518f90126034800300761c6c18c86fb0c2a018c2408bd10ea21d2c3ac8049134a21a4072c6e506321bec0a9851d0911012630a8023001e01a4331831917a21c6c0248ad880c701a4001803b001e008c03180f501c9018e001803b0fc61354034871b06321854031882f167602c607c899906ad018e011800f00d2000c01d8b5d0a8a1f8c49f85990e360c643a8874b066a106470d849b0582089c1ab87892522461c1fe82a71e3a05b44c440498046003c5ae823300d20c6451a837b011a01241ab804525220fd201dc003001e01a437d80230c2a00ec3ec8b7707261cec032822f021e1b5c072827319a231f4647923d0c3d00ee001803b001e008c034810f06321bec0318391105e08f40a786d701ca1a3413982612292334463e8375191d018e007802300d2468418c86fb0c2a0ee406c86630ed6018c4178bd1045e014414a85990b5603e494286d706fe09cc05886b50d561aa2058ca05163a0a2c57540638c2a008c00780690cc62d7419a8ad90466018c024805300961ee407d408d8ed6498c13682e10595018e30a87c10cc5012603480fd04f900ee00180690632003c011861506760ce491a822f0eae1d443a5875916ba0a5434380b119a24bb44328881019a012407d84bf0076086c045403b80c600ec04640fb99a228b40f691e2819b335457486a681632c8c43c8ac281372c0c0ee8afa811b018c86292951efd018e3f081d703ca3dfa024c0490442086c4f992e68093093c02a83a6800701240a680030cb201a40468391105e48d4024822f021e003c01180630a0e334472d886b0ec6218c3158679137e323c65c8cd9199614fc47187071be2187c0f5863280c701a40468391105e08f491a82d10093012432c8002809301a40469235021e003c011804920fe04c465c8c9f149e323c6228c6110621ea4656404980d202341c8882f047a090c91a810f00060c640078023029e1b5c024815500c6073c1c886fb0b461acc1a4406380d248d40878391105e08bc011800f00c618548d08a2d019a478c43f8c8b1aa2365c42c8d7e809301a40468391105e08f418c9235029e1b5c001800f00461f6437791a1145a012439e80b0809308bc1c891e300921a1463e910d047101263778049111e20ea046c0030cb2003c034808d20fe008c04d80fb045e0ee408b40fb845e41fc18c861502620ce43ac811b01132d8c044409b801e01a4046907f0046213403383b90229023600780690632008c30a809b0e3602343ec8b770e7608bc09980f906ae0e5c8d0806301b2058c8f18ddf1076365c45c833c811b003c011808d045e0ee407d411780ce468408b411b877246848ab8117a3c62d74343883b0c063642046c00f00460ee404d8069063220bc51a874b011a045c033811595b22d741198b36811b01a451a810f001e008c8d083b9022a019c56c8b5d0d0e08cc41d86c90c06023208ac00f004601a48d0882f0e960ee404d83190c2a386c30080d915b22d7411991571075026e00780690046185404d87d916ee1cec242822f021e1c645ae868700c646840b180cc8137003c01186ef07722d7434391a1013502c639b804912ed026e4df80499972336464f81ef22ae14e46cc400380d20c640078003029a01245bb873b00a2045418c86fb16ee1c6c2c083ad047a0e4c2838341013618b484f84130e8e260c05882ff060a100c40e909d04c60bf431f8448822b185407c824f04421c6c0a983570136040689b8de08093000c0348049072220bc11e923505a21202024c00300d20c6400780230c2a2ba4184811501360404117829500a20cd46ce80f91cf221846f08bf700920c02080c023001e01a404d8003022a0c6441787570e961d6408b8101001e008c1848e7f07fa2b62080c615056e46841dc86ef00ce12d43d384fd0c560c6437d909f021e1c6c31c81010f621b4c668836300961324598863d215a271208bc12514750456011800f0c2a0adc1dc871b00d20c64377833b0672468411787570e961d64331920700ce28e48f190510a061b943be8ae90c2a0adc38d8411022a0d5c3278153226d04561e68615134a08bc238804d171642b411640898e3211c408a8356800701a418c800f00461854044907f0fb22ddc39d856d02aa045c2c086630e32044410185c5025e000c0bb848d162e3fda08bd07f090a1c64331408980d202240078023145a0e44417822f01f7455c59b40e599b2335456c82911995022600780690df6008c30a8ae9061202244d2829501e61c6407280fb026210dc18090430f0903ee00780230c2a0adc5748309011203cc0728719045e0ee40348319234203ec3c48115008e0d440f183a904160bc40bf8561156a019c4ca41158f121c6414a80f91cf218c40f183a904160bc455a842702fd03ee03483190672) (ReplayFast.packedGroup 6 0x166433583ed22be0b248538bdf083e42ba01ac08700aa159c027800304ca1c7c25c880f006a276c50a85a70f02429202fc5990aba2afc80183e50741013e02a804f0a9e29ca027c05f010201540438daf127a2dc45ae8ae919aa1a0c050804f0b9a3d0464785930caa36bc852872f127a335407985a71a4e095a079c72f09fe22e449340a180aa021c6d78b5d00be020449e8cd50d06327c5b880a11e82323c26584b904ae1dd42d3843f195a161c3cf40a18b3a04ac1f992da810f031c02a405f8102195402a80c7029a015404080c71b5e028432e90a50e5e293c5ae90f706122ba466a868300be128c40785cd1d26021c2cb8ddb170d017e5ae8cd50d062ba418490a52472293c87b880f0b9a021c2cb85670bfa017c2d38ddb0ec102860408055018e36bc32e90a506122ba466a880f16ba1a0c0f4872f149e43dc05085cd010e165c6ed85010a321d0c0d9832f1769031e913925481572e3c54485191a19020602a800310a636bc661405580060204132865d0102015492a814d24822b9406392750b1a02aa063c08100aa490492a800304ca053493c85370e061c8c44d86ed006a1a5c2e690f7120a429a055d12f15ca1a0c92092790a6e42948b587c88103015453980550006330c055865d010102ae920925522ae163434b8c8e810301545ae8cd516e249040408f41191e02ac2e68bb5094e1a0c5868531054a4292055cc8f1e822d7466a8683248202ac5da800319861a3c5b88b0d195a14c42d480c68157323c5ae8cd50d0649045da8a4f16e22c3408c84cb0a62468431e408180aa2d7466a868306122ba40018cc316e2490492a86970ac200d452785cd00be021c2538ddb1bba2e1a02fd12701420202018d1a109fa402401840358ac21a5c1f6868f0156167c32a8c5700be00d423489aa80d301a445740e58226329206ccd49150e31ac2218d688193013489840c7899a1ccc84287e70f3e0f3432640b19b0e1cbc046408f8006330a045c9250d4a1b1435f91b680ab000c04580550cbe47e2045c0030cbe32c202ac65f00aa000c0588c0f011609343508309018e000c2b5808e818f000c56840b180aa000c90f85630006022c12686a106122b44047cce7175a33145aa86f304621cbc17c865b09fe2e1c7d8844b197902363418de5239101d62d8807481171a845bf40758bc231448124069a3ba3652031c2831979015632f800310a5014e3798aae809335e46d88d7480772a5c34186771535008e25583d6801f1bc43798bc68007000c00780231291000e01d814d009219640078069000600ec02480530c2a22b43078319081618c413481490752031a029c0490076000c034800f0046014c32c861523420a544d2822f20fe0ee438c83190df62ba418480550cde41f4222851f086e0c043c284df00ea38a4110871906ae18c43c491870f5612e43a68f6880ab185406c91a1045e41fc18c86fb0eb20cd402a806300eb07b430a80d90dde1304149905123c608b45c54063a342157453c885f076501563ac874b0ea21d5c30a82950e32159c4d687ab09721fec2fa81af041e125c1f58e7a80a7003c034803b20fe008c001804906321bec4178a35109a084c3a58759023a065c085802b07860ef404780c90c2a03641f891a107721bbc5748309070e130411982931f5606e4116404980d200ec83f8003001e008c029822f009248d409880f300aa28b430a8a9d2342023202ac68d0ed608f41c8923520fe0c642cd8847097e03941bf808b21de0d5c02a82f1228901260298069007641fc001800f0df618544d28063066a04b40988663009202dc06080c5230e1054058859b07f6173c2b384c300e902c630a80e507f602c2072c76b097e19ec345844c80931854331876b00921a7c3fa849f092605f42cd83fb0ace01d691d91228093185433180750b3609cc024914480eb1dac30a83fb0ace130c05887550d7601d418340b18986159c3b5808f104e17d2047c567076902360f690511076180c68340638c2a003c03480030076014c14a83190672198c03180c501821d4430a86630eb20a542e792310f424322031c7590ea20124165869f093e124c2fd87a10be9018610d808c80ab0c6494c40538076000c00780690c2a20bc51a87590cc605bc9184049a0d248c201dc00300d20c6437d861500761c6402480530e76086402a8581213e104c0a9806104d20d5c178864e80c31d142ce8e25011d015639d821902662ddc38c831901f20d5c0a9810080a7000c034831900a60e4403084dc80a7012401d800300d20c6400786fb004618540318bd107061d5c3a8874b0eb2427c029822f0162013402a811481631c6437d80e51015014e011800f00d2185418c8003007601240318bd116ba1bec3a5909f0eb21d5c1c18a350162012c0298ad9215a33441198a00816300ec0348615000601240318a3502a204ea031c719063234fc3f1874b016220ba024c03b0e32000c034800f0046185402487d916ee1cec0908133090a08bc11e810f005645246688483191e489407a404980d20c64024839109ba01a40248391105e090c18c803b246a0444133887100050126007802300d2468401d871900060c6437d861516ba0ee406c804917a21d5c3a5809b19a208cc6478063052a4a1400280f9009a072c07d4115991e334485680fb8fa231f2031c023001e)) (q (ReplayFast.packedGroup 6 0xf403080870cba0212050caeb0d12026a042c52f06320ce43ac8751067608bc03183c10c5210d404287bb0126025c91990e706d61f2453d89bc812f2d748d08ae918fa323c3788519149d021611783c1010a03242fd85a7012e1e04919409796ba2ba468480cd0f4a0ad2049c3c11502260400a809a810f00440038319007a0cec124824110e1005629a89e30b2e12b2008c015000e00f40308093012e0c6419d822f00c60f0432e8ca914ae01a40e382d314862c444fd8b5d15d20042034c5c50142149c0344015807a1974003803d00c60c6404386fd00c2024c04b833b048214bc001814506aa21d4811891f086a295c65483c1002a02b43768723115e226c09340ad93c202b200acca9075a116415180690029021e0308007007a024c04b852f06320ce43ac874b06760924120806307821bec0438e2b0cba0c246548a570b8a10d434a875316ca031c57480d9825e3f82063c527115d02b652b830907822ba466c88fd0061025e18c83390eb20cec7d381452045024e003803d00c2018c04980970cba0c240aa856d041212541aa8a57015a1a640da8dd30a6a293a056c3c115b22b5c5468a810d06278a04bc3190676189418c833b08c20ce43a586fb24e1024e18c833b049209041f684e080c70e44122882e80c3197c01ec0070006018c01e8061246a043c661830b198a0394643408f800622c46618cc5192e214464340618006018c5ce803d0ffe330c293830b148e321c2ca8523115d00f6047800700c600d418c884d02620ce491a87570ea21d64049855d00c24a7c92b88d1098600f2049c0030ffe32546618a471962325c2c88523012d023e031866280eb0c2c66140659602280c58d8b1915ea16544284063800e00d438a80631b5e22b437d8319246a05cc837874510ce10dc3eb843d0946000c21488b1198a32f46588c97190e14c403a4063806a10a438a856b20de1d143a8907d105e04b44d29043167500d6001803500af1ebc661403586321bec38a8065006a053c0928461250a20bc11387510e9613d4375403586320cec91a8472805b2a146348d67166a24dc0c58f72800f000c01680771b5e02b432a814d005a01dc6d78003015a015c34b80f30202001c852870903f217342c9893d01b21a047a0820101c2024c01a8a1519da0d743c0405780ee00b40018daf015a19540a6802d00ee36bc04785cd020203843868007000602b485280f701b203d434080571e8203cc2c9806317d2024e14d80930ec1018e01680771b5e001c00180ad00ae173407b80d901c207a407985931e821a043978be9018e0a6c171850308ca293c4c88a6680af018c02b89f681ef00b403b8daf0006197405640f5805a01dc6d7810101c2023c2e690a5079a000c05683ed01b2031e34080f30b26132c7a0872f17d20b8c25a8835132213c2047c02d00ee36bc080802d00ee36bc00180ad0ace001c53f80f309961dd421f90a5018e16e404740c7a14a038481288b9108a1adc04740ad84ca330a03bc0c7005b00b40a6807680ab054448f404f815a10f2016c02d0caa0152016c02d072e015432f8077009e1a5c07980f7020249044e490a4805b001c02a80f500c6045432f924100ee013c34b80f30b1a197406c80f701c204040af839503460a84016824701f60bd415f81450222173459c8681094e06747f88f2f0a1622241e985b30eee1e742f2411190f621cc79284a3022103ee02a800701ea013c03181150cbe490403b869701e6163432e80d91e8203dc070810101f6044c358887312561a64792843f051201ec33840fb9b9a24ac07d40f580aa197c9208077009e1a5c079858d0cba036407b80f4822b015432f924100ee013c34b80f30b1a197406c80f701c20404003839b0227173425380752149044621f86070cd901de92a865f00ab000c02a80768217129c28b4077800601dc132865b198501de0278007000609946588853192e32f466191f9198a46fc2d888b9117a22fc41987830eee09e463a91e9190e163429885e318c1013e027865d00ed040693c8c9e80ef013c32a807681e749d4647408fa14e32b203bc077029a013c32f80f301ee023a07dd24101b21734253826d24c6264c7fc40f7a4820bec7af8c9e811f013c32f80f3214a023c07080d91e4a19dc560808f1e82490464f9033050503d632f80e107d2173434084a7214a33b403a8c9e81e701dc027865f01b24904003856114fe173434084a7214a06b491c906481c32dcc66540d995ca3352040c7c501c101e603c8d5280ef495432f804e807f182c04040158b8a1a5409780771fe63d747c68fd31f8600fc07b805b042e0052050c12f068d023e1b38066805b018c348802c810f0514015408182a200aa031c6910c1a08fc1eb40578dca357c801404f8006013c1329102809f000c0278055829a214a027c00304ca023c0018853028a013c00185c5120e32c40cf80550de62f5c50e82ab173e062c70b405580061ffc32d8c9711d614043b9806301b1013e001889d198100d61c290ab1741001e043814d000e000c027865d04c9001e02792790e06000c132808700aa159c01a90cb00ae167434b820124ea28542c984cb1bd61c8c087889702fe20f48c78007252e144a02bc04f006a021c02a912f15ca1a0c38f90a521ee49e402b8a15130a1f2202bd0f70006099402b85670dda) (q (ReplayFast.packedGroup 6 0x295c3de89411c0e0f0449880bf017602cc05e8e2111da01f403f801f00e601a408780c702f2230c3a088e8803f24c43de807300761ef44b1895f00ce0ee42bd401591f225aa009c0050006250432f89131291001e0028077000e23344a4836b11ed001e0098653000d004e18c8005017e02f405d80b3003e38841d887e0802316847874007800a000c4a04005800e1954002814d0046001e002814d000e001400880130e360c6400a874b105e0144018865d005900c603882030f120d5a016c695089100560038011000a005432e802c802b004c0288014805b001c002801100c60c24009882f16ee07cc3ab8759005a2d745748f0f06f601541eb829d0d2a00fc7da8fcb00960ab4794402d8cbe004200ac241007e122a009c3190df60cec19c824104921d2c01f81988023001400180110e8a05346f68056802300140a680110006198402b4011800a0534001800700ae001438d8ded0ea241f44178051021e153c18c86fb0e520044643801302a20d5c09d80150b0208f426d84090fae100482c8071009d005638d8b3b0992303c3ff83970de2274400a876316fe13bc27e9009009214fc4f28db113d100563ff89d116fe1402009c82f00a2221410d80c1018a040c2e5840080231c6c37d84d5043e0b42002c0050cb20042002c0110caa00540038005023a00440968e79063200b44568013081618c2009c007002a41fc0028131021e004c047811d002200b44568029072220bc38c83190df609a410180310292102c806843d077601e2018d07f0262043c2b3808e805b001c00a80050262043c83f80030612004c032808f0ace00b421b805e805b001c08e8011025a39e4098907f0e320c6437d800304ce111407c8b2d0eae1d2c4d6892911be123414c9187039605940164005800e0c6491a833b002a41fc0018013006200d4002803d0ace0c240238ad100bf01d434c403d802a001c008831906721d2c002871906ae05241d482f10676000c91a83090df649643cc84270d522b42002c007002a41fc0098031006a0c6419c874b246a0cec14a80110e321bec1348203000a05244d68567201a16ba01ac003246a1ffc64a88b11986266c5bf80c68063001c18c83390eb21d2c91a833b052a005400887190df600c42ae92db1316001420d86308063001c00a907f246a0c6419d801106721d6404440238006196c02b40158006015c009c65b0023001c008907f0026197401a40138026001c008907f16ee0c6439d812108c21c543ec923d16ee41fc18c873b0242118437e87d90e4622644199233021e20e412f4013800e004483f80350cba001c008907f16ee0c6439d812108c21c543ec923d000e004483f8b7706321cec09084610e2a00d46c1806304820e4c3ec8627123e2d7466a868315d20c2436c86db002616741bf8695019a3f7c440843b0be2109443b8ee11f2a0f2c0b3843f13d637c44f740138ada04bc2e28fdc802300f432e803d000e00540088063045e004c018802321ce1eb4376810f00be309c39781a10c962c240e28533169e113c520405fa1ce0214391889910660242011c061000e00c43d6803d00c60054009910100220cd41248241026221c425685352466029c3b68597004619d441c805e804704c405392330632053c1bf84f9004500c601e865d000e00f40318061002600548808011049209040188ad900c608bc8d08ae9010d00c6574830913c20ee4087813110e22d741049155020a00c42e2812f1ce502168738d5514ca1f24648405f97c204d2011c5c504121cbc29a8597078224a44f18a5b0d120622009c011000e005401e810f00c6017c00987ad010a203c0e38723113220cc011403b9952295c3d686ed0e46226444d88330076024c46c8c2f09de231c69b8d3b032234e2049cb6f0c31021619a82f28027017c01e8011000e01840318013101e19741848ae90d2a171406c401387d2018c8d0868f021e197418483b916ba2ba466a86830136323c0428775039612e400981b5087a14bc1f88806810b1bc4341856d02aa019c10480b10af6199c7c9405f807a1a3c0088007002a0cd4124824100c20c6409888710b3e053c32e876d06fd00ee5f0803b0969008e1e08ca914ae1b0c0488c8b0cfa2d3200ac011000e018401e882f0eae1d443ac801500be008c096811d11820f5c0b782068047008c0f991a1105e1d643a887570706018c1bd84ab16ba0f5c32e89870142081c184837704da0ff202fc011000e00f40318015014601840f991a1105e1d5c1c1915500462d7456c805f025a047446083d70cba261c215830915d2278447e83fd098231146e68293054e3344142882280bf043c2558155191e31f41eb8689075d008e4178757109a0fb40114015800e20bc3ab803d00220054096811d11823ce200ac82f0eae12ac79c4011800e018401e806306320cec1e0822f04820924008801500be021432e80930dda149c873809716ca23746138b090e5e07142998b4f1482113c63740978a4e2a044c081a1115d024e1178096810f323c37880ab18fa293c2278b5c810b018c40740158022001c18c803d067609241208061010a021c32e831906721d643a887570676018c0649233002a0fa405640158e5e48f425683c1002a024c340868906d6265a064c22f0c52025c056c1cb097203242ff4087a0060eda042c011000e) (ReplayFast.packedGroup 6 0x2640b283dd07da0004071869b01e2079c7658cff19522fa4490804081c7026426a84c520e2206c0008755058e1d541b9829f016e0b6a04cc003001200dc1ee84d5098a1be404c821f028e00aa04cc1470e26000c01b83dd09aa1314015823d00c101f66188d771ace363c03e8c6880832f9c02081e712aa25bc4b382f50131002640d80030e923a7c839800881bb143400d80dc81c30b3c023879a81b31cd426040d58cfe171c20b886f1106219435382811b51034e35187d4819f15cc195872f00e601da066c5830742027a029c6ef00a5001605f8e79000903264de835f1811029626a84ae81231bbc50b406786761dc419c403d807a1a0425385b10e12419201ec067007a029432d8090814b32f4377867f014a329a048d18b007a16c406488b9105a0334377867f014a0242066c003186103261c4918b0b221cbc42280c90886359a033c03d071216448df82e9117221145b4403d8cbe033432a918b0a0e174466591bf117222f445f88450f061ddc22188d5007a277c5128b0b011e29fc0338b7a819b034c06680cf071216443978003248e10c445c80c90cb633f2069c65f019f462c06780cd07b1033e8c586a11a0614f437780a519e503368df88b91176211444d8443019a33cc2c8838905d2197c63a40cd8e1214dc39140cb8c0608da064c6ef1009031e8fd874f085902f68c8874f1bd902ee2c484d10b72391c81288b910ca211422d8da68167000c926406d800601b2058c003069d02b600192b68157000c7f440a995ca2fba053c93f05710296399865081471da42a780a18ad236bc81389690bf1026e0f2815c8133129c4bd4097959e000c85e8c00812b0be456d40718ac601c2049c35b249a0d7c5ca4091800630a2047c55f0ac20152045c2590d4a022c44186bd088d021e30583d6810b40941b8851a80ff1bec37a806080d7000c605405f80ee1ff41be405b9ee247547344039855201fc22f83a50fe63b8c7cc8167007204a44be4039874a01fc22f80390fe63b8a01cc3a5006601fc22f8fc100b600e47eb82d501aa0aa47cc8ab715b623d44fc897d068a04c443a8ac91f0216540e4805f0f161e443c987970ade1fb40fb83030b6a1294954403985520e94019807f08be3f041918f9900d6021401c871f069e21d449140859e5a00b418481430542248c065403980fe117c1d2832300663f047cc806b08be0e947968875124600e406584050542472c408406ba1de45dc7db82a100d6101a03fc0330fe601fc154808480ff00cc1d287f300fe1a640438129024201548518159080a00b2043c699005e021c76a82851f4243bc78f8875034e3dba043c277068609fc5f88ecf22c63b6c1bc88751d8502167c8827f1d8d01fe7e0827f1dc500e61d2834f2366248a019c0330072196c1764039807202947f640398072117a019c039074a117c019898f05de3fb2019c03905ce3e6c1d2845f00aa057c7f491f301260d3c0428ee3006644e4170801b0042009401482251b760e4473091cb20d201fc491403380663f3410a8fd724e6073412940859f3601548f9803905ce0e9422f808524e6021c13580b7151a0e44162828f05b20cfa043d1e5003600a46dd83911519021689c82e101d2006c0108029060e0e446dd403985ce02147cd83a5010e27c489c82e10126006c0108025005208941428dbb072239848e583071d7241a403f80e90071021e04283a50122023c1408093010a0e9410180871dc5024e0438fb6811f0e940474091810a0e94143808f9fae021e03691b2810b023c0428086811f3a6c17087110cae038c83783090e9a1d440734087810e023c14080a51fbd023e10180a51f7102262438cd6810f3b7c14080871d9d02161438285010a3ec4043c65b1d31021632d8e9a810711d40d5912680ff215c0cd40778dde19fc27e400d8e921a440068077047e18a415d92c7031e11f203bc6e30dbe1b5c37083e900ed003636f8f510e9601fc3488083059a2fd4146800d0866061203fc07f08de020e122808480ff020c3938395115603fc5b5904500fd020e0418085025206a2042c65f00c1020e04c85a3072a36f40418087010a00a4013801d07c621ec43985ef078e390c0ea40859b7a021c0418099072a1a4437b8085096617b40549288810f0914322408581321a444a88083010a03146de80231256033c3119254810b1a4444940839b7a492c03f85a31d6202641ca86f70cbe0fdc3b68eb30daa076440a809525aa009c0ea839b1c8501fe1f4887280fb1c2c1cc88a480f3000c25040778dee0f5c3a386ea801f1bbc007407581062ccc51040738e1640242e48db1068618d2038c13100c62312034cfbb04fe3b72033c6832391019600183a480c71ba436d8013067101860018f9a80bf034c8d640578a62274a02ac0031479013e0ad8159016a208201ac03504763522024c67f144500fe14b9024807b132c2d88531245900261d280088077104438b84ae806b08ec3df403180622632016c0c1005900c617c89bc805b02d41864023818a37e200fc6ef0de22bd2009c75120dd001e249869c800b127c0fa4003800e0534003801320fe0014001801f1b5e250470389310782252440788e70306439c30880c6803f0014001801f0caa250200fc005017e02ec00983b1000e41fc18c80bd0166000c710835724ae1c544a08a590cba)))) (q (q (ReplayFast.packedGroup 6 0x2d62010c0030fe5006e0098003001a0b9c7e282811f45002e001800d05ce0e94009805d00d60d7c005898d00623ea47e28285123a06d476e401380de003402e800313e244e400d80210052039c6dd400d80ca01a402e806b06be000c00680c91382197c32d89b7052226e2006c06f004e0e44034800d00ba01ac00183df0ad6196c00982f5005a0ac40ae8b430e9a011c015802f0b4e00dc66b8cc904b2021201bc06b000619dc01b8e1d083a22f43ed8524806f01ac6628ccd0e1e0352015c02b072236ec11e8b60805f136c204901a80570e441218db2802701a42b5806f004e0f7c1c8800d0056004c5f991f302521b7440f906f0e9e0752009c02b051201a432d806f004e0f7c0388037009a004c0ba802e809b00ac14480690cb601bc01383df00e2000c3f9802f87c200dc035809100ba000c0268d350a4a4b242ca80890cfe00bc6d48c4713b21b3c06c404d87c20174035804d1992096476982871f75013601b806b009a30f465e8cc504b21c3c06d404d80d619fc0178c47199a276418b822b18c500be035872f0522322461f85950712017a009c06900de01ac0098875103e00bc0a0403780ba29345288a4705222922015c06f00d201c401383df0122196c2b5800d000600dc03e86dd063648a4837809f0e9e2ee41178333048600ac03181bd0866109c236843f212a084406e805d008e02348f18f0b009902364ec90071c16355a031c06300d101f6001839106721fcc031c65b00ba1a54354402780d2003402e80030612009c3f980630a9e196c0ae80c101860232031c06f004e04a402e830900061fcc034807100fa0f041f08b7f0122027c32d804d80d632a427f84c111721b3c0238e5b187a32f42ef8cc4808f01746638cbf199e0a44669402780ba01f40378069008e1b9c36c83390ea2196c013404780fa01bc034800d008e15ac02e830900262694001803711c2018c0bf87131686153c965874f0ea249a402681d500ba0c243ef8a190cb6023634e86a8808f01f4037806900ba0c2400989a5000600dc00681bd02f210e402380630c9249a443692cb0ea21d6443a91270e26028404d808c80270cec1fe833f0dba05e4009408d80d600bc0a08f97148900be0018343182200ba03ec65f00d301ac1b08069199609643878cd901b63112034c06b06c2017466a806f00fa0174035836100063364647872f0e161bc40478cb9013e1db405580a700d246cc19f83390dc603945ae81630119039637d82451d662b840858c7c8157027c0358361191e1bc402a8129149e1954661867f25e23112047c06b06c201bc66c80ab00d60d8402a8129149e311451680dd0316023a055c055014e228c034c06f014e0cfc0358361188a01f464786f119b2293c2ca8069048a330c33f92f080d301ac1b08a4f10ea000c8d98068814f01ac1b0800300de46cc1c9839110ea293c034c069037a449c0a0407d80aa000c09880a700d60d840748cb880df0174035836101562ed45d98bb70cbe196c5d68291175d0036035836106be02ac083810901fa003419d899d028e01bc5da8bb717322e9c91488c5073201f45d5406f80d602ac0728060804f37d4331400d81fa0424083802700320094035835f01562244037846b133a09440a380eb0c4a1bac006917481d701ac055800301ca195438e40e58dfa1c445d78bb71732096406dc5df062e0e641a5406f852a01bc32f806980ba0c240358361000646cc574806880df042408380fd04960ce43a580250032224414a86250dd6000c06d806f0cbe015206dcdab0cbe1954478407da5ba2e9202ec0e500d60d84330805501d601f402e8c8e80fb000c09880a680bb01ac1b0866101d6015403e80db188a000c8d9893d149e017406e407d80d60d84330805501d624f45168c4501ca000c8d98a4f0ed6159c66c872f0cba330c53e8c8f01ba0acc0c5805d0f86169c3c7875f00fa31f2075c65d00d60d843308cc30dde039466c870b0e5e01540018cb901d2323c0758393025247cc5f981f1045e0c448d9865919962ab412c86031e9203c464f85551f8213a4272906281e3132c2d887d281d719840358361149e3114330806b06c232e466c82bd01b903a6035836119b22f6462280dd057a293a072c06b06c202ac3308bb480d70394036806a81cf0e4418440718ac601c409886db0dba2ec2055c0ab06b203960018c0d0cb6301400186610cbe30241488c0281c716b42dc8c2081bb000c5ff8caf06c232b4330865b1956329c148865f1949023e3858ec0802b36fc2eb808f125e243c474896512aa0054499408f87da023c09b812501ba230426b902307ae1d5c6dd408f87da038c1248241011e38ea071c77f01d503761f6809990120152049c7690ad212743ac80a280fb1bbc4ee407380e6470a020c00302be024a000c04100020152020c0410002151c00184d50e2637b43a78467240d01060008e9f0e9e37b402a40098d722ce2000c0011d3e1d3c21684d510120182000c09907ba1354262804100420004098825c800341c440d80dd008202641f683cd09aa1314004800300021be403e8229058e1d34216806080fb453c5f48ca902ca1c4c38b8a9d17ce332c4e3807c81bb038c49f90711036026426a84c520be166400480010df203743a6820681c71c4c030404187ba000c26a8041006e2a0a020d0711036) (ReplayFast.packedGroup 6 0x3a540608007001a25640058011005e00247f7402780ba006c2b5800d02de075c07788e104160c745f9401d8cb6017200dc00b002200744be401780162b6a008c003006100360018031005e017400d8027087210cc213865f0cc248a436e8bf30e221b6436b86db0ad201c4008822f0a9e1ccc005801f006e00b44ab800d072211ac0bd89470bee13cc2d387250056015c1e584d1002d00364ab8037003e1ccc5f08057098242bc5468293140e2bb400680d0805b01743b488470b360b9404189a52095009e02e801b0cbe198491486dd17e61c4437e86d70ad201c4008876900162b5c013803b007a00bc01b802c807b1c9402e403b8cea02bc54c40378b0e162c4fe402d80ba1ccc56b801f045e1da401685f50b4e1f5458d8049163d00b63998ad7003e128c492402780ba002c00d866115ae01c432f801f245215a4001854f0b0600bc2cd873312ae009c74a8959185a128c3928924804f017436e87590672043c01787330b36160c038801f17e61c440f4872500ae140c857877b140e39f4562401b80060e94001805d0a9e006c00ecf71009e1f740b0401180ba153c2b29079002201743b4856520de1b7419d816f012500460ac8f71063a0cea004c009081e2bfa004c5a90b722c4a002c05d0b3e1d3c2ea865f0cc2004400287b300ba01c40058ad1001202b2002c05d002201c43a7857f0cc2197c2d085990b3e00043ac875520de1b6c00284fb086623840bf888b0101004602e874f20de1c540008f7100ba1d3c83786dd0eb20ce4010400980ba01c42d090f70dde160c01787330e9e15fc30a80010112117c857400587422f7c28783ab1c820014008805d002a0bac3ac874f0eaa0004837871500120b3c3cd80711ee1005632f805c802301741d087590e9e1d545ef850f075639040028001002241bc2e287110e2a197c330801500e209440e9821d003a105405c80231465007621e817b074a00da00ac05d0e2a00047b8401180ba0e842878e410eb20eac3a780010baa005416c887d036e02d405c8010802b017433083a10e9e17543aa850f1c8200143ac82c70756000402682df1d0a00b401180ed002310f420a849d00ba00040e8857f1d29001602e8001003a25cc3aa874f0eb217541f783ab008a0144025804d059a198416f882b0046200a000c0050cba000432c8004800300f400a85471ae6000403e803d0a8e00546b9807f00f202143018033000201bc00880270e5e221c01e84d5007500462a380151ae600f403c80850c0600cc000806f09aa004401dc3cd0131004603f87f70e5e018a002c03d002236dc3318011000a151c01e800309aa00ec53e8060802313540018011000a151c01d8131002b00f40304011807a198c01e8085000a043c2a380010066000c26a801507da004478780cd00ea1d54017805f0de6019402d822f0c12021c30680551202047a02dc33100160c4c02d405f80ea01dc03580a900be022c03440658e6600f4000803300ee1fc2002c03d00aa151c51b8749007a135454883ef0fca24fc001841b0cc6420c38b814b028e00142e5403d807a031a01bc03100c900160628037000900f6216874f1d3e1da43a280910002197c389808f049a1984184803309aa445487b87b30006196c01e841b08660ff4296805305ae2a0422f85a709fa40243b280ac811f1c4c2a48003011d02462a480030e2601c4063808f814a106c05e40659f2e025a013c02700c901ae5d5806b015102363b3805c802b197c00a40498dde0122035c4a700d501fe03f803300261654058408999322a4c58080cb155101b67ea8f790aee3f6202ec00b00b9009e0368026802b01b400a408580da332a03ac06d00e901fe0368a7880fb01b41dc407780da2782037c06d027901ae0368bbe80d301b45cb406580da2e4a031c06d19b1017e0368ab080bb01b456c405b80da2ae202cc3230159015e64c8b0115be0c9c577404d8eaa256a023c00b159500f603f92b2806f01fc716403580162b3a019c0350066000c1f3881b00e2016a01ac0350066385436d8de8806b00cc01a83e7226a008201ac0331c2a132433088170cbe000c40d865b006e00bc399892917d200f415580350326065437980770c0601246c9823501c62aea01ec3a50b8a002c22f8b251f0500de12d8cfb06b206fa019c05500b204c403040318016117a017c00b159900a60058ad6804f2c9c1198d8e8043002c059401b801625f2009c00b1591003666b809516bd002e03583610016009c0108cd90e16000c00682e700de0e941778013045e46cc66c801b19a209149778cc2802701ac1b0800b004e008402a800d05de02dc001806f05ce0e94009833f23e604b43ae801a804f01bc0068003131e4b941354021801a000c037800b0cb62ab2005c003001a0b9c03783a50df601ac1b0874b0722002c37486dd25660084716400b80de0e440068003001609bc035836105ce0e94135802185de196c00dd1b3188a2d7439c8cd0801701bc1c887590ea2000c006806b06c2086c19d800b0262006c8d98d35124224d40b9816f0066028c02b401b801a086c010806f07220e4c00183a50026017403583610036009c48a9187016e09c432d8ae90745009e0378003001a0e9410d801b0722002c1c9875104aa0174035836116ba2d7c5ad8b41141624845a7803d16a648a432092e107b6)) (q (ReplayFast.packedGroup 5 0xc0008017000e006400f8015004e00240058021008e2a3400d80491a362b5c029848f0026001405d802e80271a0c005802d0066169c0099025007e1d84275859511720e2c4fa401f8032004600880030002005c003800b008e006c04b8d1b15ae129c0028033002a027c1748048800b002c563400380060064003801d0016005c56b80150092001404b801f0b0a00ba00fc00b00990016003801d0036002c56b80170002011c00a8049000a160c017859b009602ec5524005800e0084013800b15ae00040028015009219fc029803903fa1414003800b0042009c0008039040200ec01a86db002e1cbc25184b903620034492401b80162b4a006c027000e008400580010b062aac1008038800b001400c8022800b002c22f800700f644240008047002e00740048005093e12640088849005e16e40368e831fca3e0c2b8801901a62b5a002c00b08be030c00b8001003a0024002808d0d1a1aec21c84b7003e3a52002c00b08be442406180c5017e001c0008047002e00148068491012e16c47f740058016117c06180070002011c01b8437037a4694006801b00260014206400d800e009c8a98947006200543ac800d01c1007e00b80070002011c04b85b1018602e401081e90416007c009809f0a62314a01bc0110016117c003910900823b9406b91ad0f2a16ec00380c300023a540058ad708be01ec23f8047002e00f400989a125ba12a434081fb005d003601381b501be010c247809c8003000c01b800d002e001c00e801500162b5c000809f00160124026caa30097002c55b80cf15a501260058ad0808b180c39784ff0536271c43784a3079a115c75f403d800a000431b403b871a2a8a01cc0a100b900de202805c806b48a402e40319bb20172016c2e500b900ae2b5805c804f1da402e4025a0de017200fc05d0ac600040959135222a136421988e0803702b496e80968023017400c800b0006196c0088ad3156e2b5c32f8ad10cfe01ca00cc66100b900460038059156500362a7805c80131c1c3848c98800f000c02e800b000e00244be800d0002027c32f80110252006456d80010016007c55e8ab725e227e200cc05d000e197c005800912fa155c20283f880230174003800b001225f432d865f0aae101456b89210ea2004419f822f15b62b4c17b8ad0801301741d280070002002c008800d02be004c01a853f0012337c10485531f31002602e80070aa601741c9800d02be00d40038001002614fc01c8b430e9e0432003c3a500ba002c008800d003615ac003800903ca075c7cb8ace8013017432f815d1022009400c831d00cd001e21c805d0036198400e856b004e) (q (ReplayFast.packedGroup 1 0x2600c80288007001400a8007000210ac01380250db627dc0078003003212e43d98439003a005c005801b0092346c0224005803200740084001803a) (ReplayFast.packedGroup 0 0x4003802b0041000600080050856009c01286db13ee12e4004800d0005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35642 : (runProg 6 (evenMask 217) (s35642,get4 s35642 0) p35642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h55 h64 h75 h84 h93 h96 h100 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s35642 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z797,(R Z4914 u84 84),Z797,Z797⟩,⟨(R Z1788 u36 36),(R (R Z5436 u32 32) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2507,Z6236,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3827,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z981 28),Z5039,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1981 7),(R (R Z5608 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2786 62),Z6588,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4184 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1206 u32 32),(R Z5159 u84 84),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2186,Z5740,Z2186,Z2186⟩,⟨(R u57 Z3020 57),Z6898,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z599,(R Z4761 u84 84),Z599,Z599⟩,⟨Z1472,Z5300,Z1472,Z1472⟩,⟨Z2320,(R (R Z5849 u117 117) u127 127),Z2320,Z2320⟩,⟨Z3331,Z7366,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),Z4950,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5474,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R Z2586 u52 52),Z6304,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨Z297,Z3863,Z297,Z297⟩,⟨Z1076,(R (R Z5072 u84 84) u127 127),Z1076,Z1076⟩,⟨Z2024,(R (R (R Z5624 u32 32) u96 96) u127 127),Z2024,Z2024⟩,⟨Z2878,Z6680,Z2878,Z2878⟩⟩,⟨⟨Z472,(R (R Z4320 u32 32) u96 96),Z472,Z472⟩,⟨(R u121 Z1277 121),(R (R Z5187 u84 84) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u75 Z2228 75),(R Z5766 u109 109),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u28 Z3081 28),Z6976,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4795 u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1579,(R Z5338 u93 93),Z1579,Z1579⟩,⟨(R u126 Z2393 126),Z5934,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3380,Z7497,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z899,(R (R Z4982 u32 32) u96 96),Z899,Z899⟩,⟨Z1879,(R (R (R (R Z5517 u32 32) u93 93) u96 96) u117 117),Z1879,Z1879⟩,⟨(R u116 Z2648 116),Z6392,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z3918 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1116,(R (R (R Z5107 u84 84) u93 93) u109 109),Z1116,Z1116⟩,⟨Z2072,(R (R Z5640 u32 32) u96 96),Z2072,Z2072⟩,⟨(R u57 Z2939 57),Z6770,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z491,(R (R Z4448 u32 32) u96 96),Z491,Z491⟩,⟨Z1341,(R (R (R Z5222 u32 32) u93 93) u96 96),Z1341,Z1341⟩,⟨Z2258,Z5796,Z2258,Z2258⟩,⟨(R u62 Z3193 62),Z7070,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z702,(R (R (R Z4837 u32 32) u96 96) u127 127),Z702,Z702⟩,⟨(R u65 Z1698 65),Z5373,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2432,Z6020,Z2432,Z2432⟩,⟨Z3473,Z7601,Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z158,Z3764,Z158,Z158⟩,⟨Z942,Z5010,Z942,Z942⟩,⟨Z1931,(R (R Z5564 u93 93) u109 109),Z1931,Z1931⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6476,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4072 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R (R Z5140 u84 84) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R Z5713 u117 117),Z2136,Z2136⟩,⟨(R u121 Z2959 121),(R Z6838 u55 55),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u28 Z558 28),Z4596,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1403 28),Z5261,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u100 Z2283 100),(R Z5820 u109 109),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R (R Z3233 u55 55) u64 64),Z7294,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4887,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1743,(R Z5402 u127 127),Z1743,Z1743⟩,⟨(R Z2475 u64 64),Z6068,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3528,(R Z7731 u55 55),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3609,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z807 u96 96),Z4921,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u100 Z1793 100),(R (R Z5440 u32 32) u96 96),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 Z2535 121),Z6252,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z268,Z3831,Z268,Z268⟩,⟨Z1023,Z5054,Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R (R Z5612 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2792 62),Z6604,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z4204 u32 32) u96 96),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2190,(R Z5747 u117 117),Z2190,Z2190⟩,⟨(R u57 Z3030 57),Z6920,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z606,(R Z4766 u84 84),Z606,Z606⟩,⟨(R u62 Z1510 62),(R Z5307 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2356 62),(R Z5857 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3341,Z7384,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3689,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z4958 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1855 100),(R Z5486 u109 109),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u116 Z2602 116),Z6328,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z311 7),Z3874,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1080,(R Z5079 u84 84),Z1080,Z1080⟩,⟨(R Z2052 u36 36),(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6713,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z478,Z4348,Z478,Z478⟩,⟨(R u28 Z1291 28),(R Z5194 u93 93),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u75 Z2234 75),Z5772,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u116 Z3114 116),(R Z6991 u55 55),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z657,(R Z4816 u93 93),Z657,Z657⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z5344 u32 32) u96 96) u109 109),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2402,Z5960,Z2402,Z2402⟩,⟨Z3386,Z7513,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z910,(R (R Z4986 u32 32) u96 96),Z910,Z910⟩,⟨Z1895,(R (R Z5534 u93 93) u109 109),Z1895,Z1895⟩,⟨Z2656,Z6416,Z2656,Z2656⟩⟩,⟨⟨Z334,(R (R Z3997 u32 32) u96 96),Z334,Z334⟩,⟨Z1125,(R (R (R Z5117 u32 32) u84 84) u96 96),Z1125,Z1125⟩,⟨Z2083,(R (R Z5644 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u57 Z2945 57),Z6793,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u75 Z525 75),(R (R Z4464 u32 32) u96 96),(R u75 Z525 75),(R u75 Z525 75)⟩,⟨Z1359,(R Z5233 u93 93),Z1359,Z1359⟩,⟨Z2271,(R Z5806 u127 127),Z2271,Z2271⟩,⟨(R u126 Z3198 126),Z7098,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4859,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z5379,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6031,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3498,Z7640,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3780,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z961,Z5015,Z961,Z961⟩,⟨Z1951,(R Z5575 u93 93),Z1951,Z1951⟩,⟨Z2729,Z6500,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z366 71),Z4116,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),(R Z5145 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,(R Z5721 u117 117),Z2151,Z2151⟩,⟨(R u121 Z2963 121),Z6885,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z564,(R Z4712 u117 117),Z564,Z564⟩,⟨(R u28 Z1410 28),Z5266,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2287,(R (R Z5827 u109 109) u127 127),Z2287,Z2287⟩,⟨(R u126 Z3302 126),Z7308,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z758,(R Z4893 u127 127),Z758,Z758⟩,⟨(R u100 Z1750 100),(R Z5412 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2487,Z6084,Z2487,Z2487⟩,⟨Z3546,Z7788,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,Z4935,Z811,Z811⟩,⟨(R u100 Z1799 100),(R Z5456 u109 109),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2548 121),Z6272,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z289,Z3839,Z289,Z289⟩,⟨Z1046,(R Z5063 u84 84),Z1046,Z1046⟩,⟨(R u71 Z2012 71),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2816 126),Z6632,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z441,(R Z4260 u93 93),Z441,Z441⟩,⟨Z1235,(R Z5176 u84 84),Z1235,Z1235⟩,⟨Z2210,(R Z5753 u109 109),Z2210,Z2210⟩,⟨(R u121 Z3046 121),Z6933,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z620,Z4774,Z620,Z620⟩,⟨(R u126 Z1544 126),(R Z5311 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u62 Z2364 62),(R Z5864 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3355,Z7419,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z875,(R Z4968 u93 93),Z875,Z875⟩,⟨(R u100 Z1859 100),Z5497,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2633,Z6352,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z317 7),Z3878,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,(R Z5086 u84 84),Z1088,Z1088⟩,⟨(R u100 Z2057 100),(R (R Z5632 u32 32) u96 96),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2914,Z6719,Z2914,Z2914⟩⟩,⟨⟨Z482,(R (R Z4392 u93 93) u109 109),Z482,Z482⟩,⟨Z1313,Z5201,Z1313,Z1313⟩,⟨Z2243,(R Z5784 u117 117),Z2243,Z2243⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7031,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z677,(R (R Z4829 u32 32) u96 96),Z677,Z677⟩,⟨(R u1 Z1666 1),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2407,Z5980,Z2407,Z2407⟩,⟨Z3446,Z7518,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3753,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z914 u84 84),(R (R (R Z4990 u32 32) u96 96) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1920 u117 117),(R (R Z5551 u93 93) u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2693 116),Z6436,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4012,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1129,(R (R (R Z5121 u32 32) u84 84) u96 96),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R (R (R Z5648 u32 32) u96 96) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2949 121),Z6807,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u75 Z535 75),(R Z4540 u117 117),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u75 Z1384 75),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2275,(R Z5812 u117 117),Z2275,Z2275⟩,⟨(R u126 Z3203 126),Z7141,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4866,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,(R Z5386 u117 117),Z1729,Z1729⟩,⟨Z2454,Z6043,Z2454,Z2454⟩,⟨Z3506,Z7674,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z3787,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R (R Z968 u67 67) u84 84),Z5019,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1968,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1968,Z1968⟩,⟨(R Z2743 u55 55),Z6516,(R Z2743 u55 55),(R Z2743 u55 55)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4136 u84 84) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),(R (R Z5149 u84 84) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2161,(R Z5729 u109 109),Z2161,Z2161⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6889,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u75 Z574 75),Z4734,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1449,Z5274,Z1449,Z1449⟩,⟨Z2304,(R (R Z5836 u109 109) u127 127),Z2304,Z2304⟩,⟨Z3318,Z7334,Z3318,Z3318⟩⟩,⟨⟨Z773,(R (R Z4900 u117 117) u127 127),Z773,Z773⟩,⟨(R u100 Z1754 100),(R (R (R Z5418 u32 32) u93 93) u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2499,Z6112,Z2499,Z2499⟩,⟨Z3566,Z7808,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z828 1),(R Z4944 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1846 100),(R Z5465 u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2581 u52 52),Z6284,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z293,Z3859,Z293,Z293⟩,⟨(R Z1072 u117 117),(R Z5067 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2019 71),(R (R Z5620 u32 32) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2874 u117 117),Z6656,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z459,(R Z4284 u109 109),Z459,Z459⟩,⟨(R u121 Z1265 121),(R Z5181 u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u75 Z2222 75),Z5759,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R u121 Z3059 121),Z6950,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z625,(R Z4783 u127 127),Z625,Z625⟩,⟨Z1566,(R (R (R Z5327 u32 32) u93 93) u96 96),Z1566,Z1566⟩,⟨(R u126 Z2386 126),Z5910,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3373,Z7457,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z885,(R (R Z4975 u93 93) u117 117),Z885,Z885⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R (R (R Z5513 u32 32) u93 93) u96 96) u109 109),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2643 116),Z6372,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3882,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,(R Z5100 u84 84),Z1105,Z1105⟩,⟨(R u100 Z2067 100),(R (R Z5636 u32 32) u96 96),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u116 Z2923 116),Z6733,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z487,(R (R Z4432 u32 32) u96 96),Z487,Z487⟩,⟨(R Z1337 u92 92),Z5212,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2249,(R (R Z5792 u109 109) u117 117),Z2249,Z2249⟩,⟨(R u62 Z3183 62),Z7059,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z692,(R (R Z4833 u32 32) u96 96),Z692,Z692⟩,⟨(R u65 Z1689 65),Z5363,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2413,Z6004,Z2413,Z2413⟩,⟨Z3458,(R Z7563 u55 55),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3759,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z5006,Z926,Z926⟩,⟨Z1924,(R (R Z5560 u93 93) u109 109),Z1924,Z1924⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6460,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4052 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5125 u32 32) u84 84) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),Z6818,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R Z4560 u109 109),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R u28 Z1396 28),(R (R (R Z5243 u32 32) u96 96) u117 117),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u100 Z2279 100),(R Z5816 u127 127),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3209 126),Z7159,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4874,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1735 u36 36),(R (R Z5393 u109 109) u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2463,Z6056,Z2463,Z2463⟩,⟨Z3522,Z7702,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3805,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,(R Z5034 u109 109),Z973,Z973⟩,⟨Z1974,(R (R (R Z5604 u32 32) u96 96) u117 117),Z1974,Z1974⟩,⟨(R u62 Z2777 62),Z6572,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4148 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1195,(R Z5154 u84 84),Z1195,Z1195⟩,⟨Z2175,Z5736,Z2175,Z2175⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6894,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u75 Z581 75),(R Z4751 u84 84),(R u75 Z581 75),(R u75 Z581 75)⟩,⟨Z1461,Z5283,Z1461,Z1461⟩,⟨Z2313,(R Z5842 u127 127),Z2313,Z2313⟩,⟨Z3324,Z7344,Z3324,Z3324⟩⟩,⟨⟨Z785,(R (R (R Z4908 u32 32) u84 84) u96 96),Z785,Z785⟩,⟨Z1758,(R (R Z5432 u32 32) u96 96),Z1758,Z1758⟩,⟨Z2503,Z6140,Z2503,Z2503⟩,⟨Z3581,(R Z7845 u55 55),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z799,(R Z4915 u84 84),Z799,Z799⟩,⟨(R Z1789 u36 36),(R (R Z5437 u32 32) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u57 Z2509 57),Z6240,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3828,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z982,Z5040,Z982,Z982⟩,⟨(R u7 Z1984 7),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2787 62),Z6589,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4192,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1207 u32 32),(R Z5163 u84 84),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2187,Z5741,Z2187,Z2187⟩,⟨(R u57 Z3021 57),(R Z6900 u55 55),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z602,(R Z4763 u84 84),Z602,Z602⟩,⟨Z1500,Z5301,Z1500,Z1500⟩,⟨Z2348,Z5850,Z2348,Z2348⟩,⟨Z3333,Z7367,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3666,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R (R Z4953 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1851 100),(R Z5481 u109 109),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 Z2589 116),Z6308,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z298,Z3866,Z298,Z298⟩,⟨Z1077,(R (R (R Z5075 u32 32) u84 84) u96 96),Z1077,Z1077⟩,⟨Z2030,(R (R (R Z5625 u32 32) u96 96) u109 109),Z2030,Z2030⟩,⟨Z2894,(R Z6688 u55 55),Z2894,Z2894⟩⟩,⟨⟨Z473,Z4328,Z473,Z473⟩,⟨Z1288,(R (R Z5188 u84 84) u117 117),Z1288,Z1288⟩,⟨(R u75 Z2230 75),Z5768,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6978,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z652,Z4797,Z652,Z652⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5341 u32 32) u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u126 Z2394 126),Z5942,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3382,Z7503,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,(R (R (R Z4983 u32 32) u96 96) u109 109),Z907,Z907⟩,⟨Z1885,(R (R (R Z5518 u32 32) u93 93) u96 96),Z1885,Z1885⟩,⟨(R u116 Z2649 116),(R Z6400 u55 55),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z3922 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1119,(R (R Z5113 u84 84) u93 93),Z1119,Z1119⟩,⟨(R u100 Z2073 100),(R (R Z5641 u32 32) u96 96),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z2940 57),Z6775,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z492,(R (R (R Z4456 u32 32) u96 96) u117 117),Z492,Z492⟩,⟨(R u28 Z1346 28),(R Z5224 u93 93),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2261,Z5797,Z2261,Z2261⟩,⟨(R (R u62 Z3194 62) u64 64),Z7073,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z703,(R Z4855 u117 117),Z703,Z703⟩,⟨(R u65 Z1700 65),(R Z5374 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2434,(R Z6028 u55 55),Z2434,Z2434⟩,⟨Z3489,(R Z7631 u55 55),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z162,Z3775,Z162,Z162⟩,⟨Z943,(R Z5011 u127 127),Z943,Z943⟩,⟨Z1934,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1934,Z1934⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6480,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4084,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R Z5141 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2138,Z5714,Z2138,Z2138⟩,⟨(R u121 Z2960 121),Z6852,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u28 Z560 28),Z4616,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1404 28),Z5262,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2284,(R Z5821 u109 109),Z2284,Z2284⟩,⟨(R Z3234 u64 64),Z7295,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z4888 u127 127),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1744,(R Z5404 u117 117),Z1744,Z1744⟩,⟨(R Z2477 u64 64),Z6072,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3531,Z7783,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3610,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z808 u96 96),(R (R Z4924 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1794 100),(R (R Z5441 u32 32) u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2541 121),Z6260,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z269,Z3833,Z269,Z269⟩,⟨Z1032,(R Z5056 u127 127),Z1032,Z1032⟩,⟨(R u7 Z1995 7),(R (R (R Z5613 u32 32) u96 96) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2812 126),Z6612,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4240 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1231 u84 84),(R (R Z5170 u84 84) u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2194,(R Z5748 u117 117),Z2194,Z2194⟩,⟨(R u57 Z3031 57),Z6923,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z609,Z4768,Z609,Z609⟩,⟨(R u62 Z1518 62),(R Z5308 u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u62 Z2358 62),(R Z5858 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3351,Z7392,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3690,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u65 Z856 65),Z4959,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5488,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2611,Z6332,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z314 7),Z3875,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1081,(R (R Z5080 u84 84) u109 109),Z1081,Z1081⟩,⟨(R Z2053 u36 36),(R (R (R Z5629 u32 32) u96 96) u109 109),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u116 Z2905 116),Z6715,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z479,Z4364,Z479,Z479⟩,⟨(R u28 Z1299 28),(R (R Z5195 u32 32) u96 96),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u75 Z2235 75),(R Z5779 u117 117),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3120 u92 92),Z7003,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z661,(R (R Z4818 u93 93) u109 109),Z661,Z661⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5345 u32 32) u96 96),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2403,Z5968,Z2403,Z2403⟩,⟨Z3388,Z7514,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z911 u84 84),(R (R (R Z4987 u32 32) u96 96) u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1897,(R Z5540 u93 93),Z1897,Z1897⟩,⟨Z2657,Z6424,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z3999 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1126,(R (R (R Z5118 u32 32) u84 84) u96 96),Z1126,Z1126⟩,⟨(R u57 Z2086 57),(R (R Z5645 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2946 57),Z6794,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u75 Z526 75),(R (R (R Z4468 u32 32) u96 96) u127 127),(R u75 Z526 75),(R u75 Z526 75)⟩,⟨(R Z1367 u11 11),(R (R Z5236 u32 32) u96 96),(R Z1367 u11 11),(R Z1367 u11 11)⟩,⟨Z2272,(R Z5807 u117 117),Z2272,Z2272⟩,⟨(R u126 Z3199 126),Z7114,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4860 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,Z5380,Z1706,Z1706⟩,⟨(R (R Z2451 u109 109) u127 127),Z6032,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3500,(R Z7642 u55 55),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3782,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z964 u67 67) u84 84),Z5016,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1954,(R (R Z5576 u93 93) u127 127),Z1954,Z1954⟩,⟨Z2738,Z6508,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z367 71),(R Z4120 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),(R Z5146 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2154,Z5723,Z2154,Z2154⟩,⟨(R u121 Z2964 121),Z6886,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4716 u117 117),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1414 28),(R Z5269 u109 109),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u100 Z2288 100),(R (R Z5831 u109 109) u127 127),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u126 Z3304 126),Z7309,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z759,Z4896,Z759,Z759⟩,⟨(R u100 Z1751 100),(R Z5413 u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2489,Z6092,Z2489,Z2489⟩,⟨Z3547,Z7791,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3632,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R Z4939 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,Z5457,Z1805,Z1805⟩,⟨(R Z2556 u117 117),Z6276,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z290,Z3841,Z290,Z290⟩,⟨Z1047,(R Z5064 u84 84),Z1047,Z1047⟩,⟨(R u71 Z2013 71),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2818 126),Z6636,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z452,(R (R Z4264 u32 32) u96 96),Z452,Z452⟩,⟨(R u57 Z1239 57),(R (R Z5177 u84 84) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u11 11),Z5754,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u121 Z3047 121),Z6934,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z621,(R Z4776 u109 109),Z621,Z621⟩,⟨(R u126 Z1545 126),(R Z5312 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u62 Z2365 62),(R Z5868 u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3357,Z7440,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z877,(R Z4969 u93 93),Z877,Z877⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R (R Z5510 u32 32) u93 93) u96 96),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R (R Z2634 u52 52) u55 55),Z6356,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩⟩,⟨⟨(R u71 Z318 71),Z3879,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1098,(R (R Z5087 u84 84) u127 127),Z1098,Z1098⟩,⟨Z2058,(R (R Z5633 u32 32) u96 96),Z2058,Z2058⟩,⟨(R u116 Z2916 116),Z6720,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z483,(R (R Z4408 u93 93) u117 117),Z483,Z483⟩,⟨Z1322,Z5206,Z1322,Z1322⟩,⟨Z2245,Z5786,Z2245,Z2245⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7054,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z678,(R (R (R Z4830 u32 32) u96 96) u109 109),Z678,Z678⟩,⟨(R u1 Z1668 1),(R (R Z5349 u32 32) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2408,Z5984,Z2408,Z2408⟩,⟨Z3452,Z7519,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3754,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z916 u84 84),Z5002,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5552 u93 93),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u116 Z2694 116),Z6440,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4024,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5122 u32 32) u84 84) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2102 57),(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2950 121),Z6809,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u75 Z538 75),Z4544,(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u75 Z1386 75),(R (R Z5240 u32 32) u96 96),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u100 Z2276 100),(R (R Z5813 u117 117) u127 127),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 Z3206 126),Z7148,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4867 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1730,(R Z5389 u127 127),Z1730,Z1730⟩,⟨Z2455,Z6044,Z2455,Z2455⟩,⟨Z3517,(R Z7686 u55 55),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z194,Z3789,Z194,Z194⟩,⟨(R Z969 u67 67),(R Z5020 u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1971,(R (R Z5601 u32 32) u96 96),Z1971,Z1971⟩,⟨Z2744,Z6521,Z2744,Z2744⟩⟩,⟨⟨Z386,(R (R (R Z4137 u32 32) u84 84) u96 96),Z386,Z386⟩,⟨Z1177,(R Z5150 u84 84),Z1177,Z1177⟩,⟨Z2162,(R Z5730 u109 109),Z2162,Z2162⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6890,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u75 Z576 75),(R Z4737 u93 93),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨Z1452,Z5275,Z1452,Z1452⟩,⟨Z2306,(R (R Z5837 u109 109) u127 127),Z2306,Z2306⟩,⟨Z3319,Z7337,Z3319,Z3319⟩⟩,⟨⟨(R Z779 u32 32),(R Z4903 u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1755,(R Z5420 u93 93),Z1755,Z1755⟩,⟨Z2500,Z6116,Z2500,Z2500⟩,⟨Z3568,(R Z7816 u55 55),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z4945,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5466,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R Z2582 u52 52),(R Z6292 u55 55),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z294,Z3860,Z294,Z294⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5069 u84 84) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2021 71),(R (R (R Z5621 u32 32) u96 96) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6660,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z467,Z4288,Z467,Z467⟩,⟨(R u121 Z1270 121),(R (R Z5182 u84 84) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u75 Z2224 75),(R Z5761 u109 109),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u121 Z3060 121),Z6953,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4785 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1568,(R Z5330 u93 93),Z1568,Z1568⟩,⟨(R u126 Z2388 126),Z5918,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3375,Z7458,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z887,(R Z4977 u93 93),Z887,Z887⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R (R Z5514 u32 32) u93 93) u96 96),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2644 116),Z6376,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3883,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1108,(R (R Z5101 u84 84) u127 127),Z1108,Z1108⟩,⟨(R u100 Z2068 100),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2928,Z6739,Z2928,Z2928⟩⟩,⟨⟨Z488,(R (R Z4436 u32 32) u96 96),Z488,Z488⟩,⟨(R Z1338 u92 92),Z5216,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2252,(R Z5793 u109 109),Z2252,Z2252⟩,⟨(R u62 Z3190 62),Z7064,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z699,(R (R (R Z4834 u32 32) u96 96) u117 117),Z699,Z699⟩,⟨(R u65 Z1692 65),Z5367,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2415,Z6008,Z2415,Z2415⟩,⟨Z3469,Z7579,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,Z5007,Z938,Z938⟩,⟨Z1925,(R (R Z5561 u93 93) u109 109),Z1925,Z1925⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6464,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4060,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2123 121),(R Z5709 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2956 121),Z6825,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u75 (R Z544 u67 67) 75),Z4564,(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨(R u28 Z1397 28),(R (R Z5244 u32 32) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2280,(R Z5817 u109 109),Z2280,Z2280⟩,⟨(R u126 Z3210 126),Z7163,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4876 u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1739 100),(R (R Z5396 u109 109) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2465,Z6057,Z2465,Z2465⟩,⟨Z3524,Z7720,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3806,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z975 28),Z5036,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1975,(R (R Z5605 u32 32) u96 96),Z1975,Z1975⟩,⟨(R u62 Z2780 62),Z6576,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4152 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1203 u32 32),(R Z5155 u84 84),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2180,(R Z5737 u127 127),Z2180,Z2180⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6895,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z583,(R (R Z4754 u84 84) u93 93),Z583,Z583⟩,⟨Z1464,(R Z5290 u109 109),Z1464,Z1464⟩,⟨Z2316,Z5845,Z2316,Z2316⟩,⟨Z3325,Z7349,Z3325,Z3325⟩⟩,⟨⟨Z788,(R Z4910 u84 84),Z788,Z788⟩,⟨Z1763,(R (R Z5433 u32 32) u96 96),Z1763,Z1763⟩,⟨Z2504,Z6152,Z2504,Z2504⟩,⟨Z3585,(R Z7850 u55 55),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z802,(R Z4919 u84 84),Z802,Z802⟩,⟨(R Z1790 u36 36),(R (R Z5438 u32 32) u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2512 57),Z6244,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨(R u28 Z984 28),Z5045,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1986 7),(R (R Z5610 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2789 62),Z6592,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4196,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1224,(R (R Z5164 u84 84) u127 127),Z1224,Z1224⟩,⟨Z2188,(R Z5743 u117 117),Z2188,Z2188⟩,⟨(R u57 Z3022 57),Z6918,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z603,(R (R Z4764 u84 84) u117 117),Z603,Z603⟩,⟨(R u62 Z1507 62),Z5305,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u62 Z2351 62),(R Z5851 u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3335,(R Z7369 u55 55),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z4955,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5482 u109 109),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 Z2590 116),Z6316,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3868,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1078,(R Z5077 u84 84),Z1078,Z1078⟩,⟨Z2038,(R (R (R Z5626 u32 32) u96 96) u109 109),Z2038,Z2038⟩,⟨(R (R (R Z2899 u52 52) u55 55) u64 64),(R Z6700 u55 55),(R (R (R Z2899 u52 52) u55 55) u64 64),(R (R (R Z2899 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z476,(R Z4340 u109 109),Z476,Z476⟩,⟨(R u28 Z1289 28),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2232,Z5769,Z2232,Z2232⟩,⟨(R u116 Z3102 116),Z6983,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z653,(R (R Z4800 u32 32) u96 96),Z653,Z653⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R Z5342 u32 32) u96 96),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R Z2396 u109 109),(R Z5950 u55 55),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3384,Z7506,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,(R (R Z4984 u32 32) u96 96),Z908,Z908⟩,⟨Z1888,(R (R (R Z5519 u32 32) u93 93) u96 96),Z1888,Z1888⟩,⟨Z2651,Z6404,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z332 71),Z3976,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1123,(R (R (R Z5114 u84 84) u93 93) u127 127),Z1123,Z1123⟩,⟨(R u100 Z2074 100),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z2942 57),Z6784,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u75 Z522 75),(R (R Z4460 u32 32) u96 96),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u28 Z1350 28),(R (R Z5227 u93 93) u109 109),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2269,Z5799,Z2269,Z2269⟩,⟨(R u126 Z3195 126),Z7078,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z704,Z4857,Z704,Z704⟩,⟨(R u65 Z1701 65),Z5375,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6029,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3491,Z7634,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3776,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z954,(R Z5013 u109 109),Z954,Z954⟩,⟨Z1937,(R Z5570 u93 93),Z1937,Z1937⟩,⟨Z2725,Z6484,Z2725,Z2725⟩⟩,⟨⟨(R u71 Z364 71),(R Z4092 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),(R Z5142 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2140,Z5715,Z2140,Z2140⟩,⟨(R u121 Z2961 121),(R Z6855 u55 55),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4644 u109 109),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1408 28),(R Z5264 u117 117),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u100 Z2285 100),(R (R Z5822 u109 109) u127 127),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R Z3235 u55 55) u64 64),Z7298,(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z4889,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1746,Z5405,Z1746,Z1746⟩,⟨(R Z2480 u64 64),Z6076,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3534,Z7784,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3611,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z809 u96 96),Z4927,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z1796 100),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u121 Z2542 121),Z6264,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z270,Z3835,Z270,Z270⟩,⟨Z1038,(R (R (R Z5060 u32 32) u84 84) u96 96),Z1038,Z1038⟩,⟨(R u71 Z2007 71),(R (R Z5614 u32 32) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2813 126),Z6620,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4244,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5172 u84 84),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2200,Z5750,Z2200,Z2200⟩,⟨(R u57 Z3032 57),Z6928,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z615,(R (R Z4771 u32 32) u96 96),Z615,Z615⟩,⟨(R u62 Z1519 62),(R (R Z5309 u117 117) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u62 Z2360 62),Z5860,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3352,(R Z7396 u55 55),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3691,Z35,Z35⟩,⟨Z859,Z4960,Z859,Z859⟩,⟨(R u100 Z1857 100),(R Z5495 u117 117),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2613,Z6340,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z315 7),Z3876,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,(R Z5081 u84 84),Z1082,Z1082⟩,⟨Z2054,(R (R (R Z5630 u32 32) u96 96) u109 109),Z2054,Z2054⟩,⟨(R u116 Z2910 116),Z6716,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z480,(R (R (R Z4369 u32 32) u93 93) u96 96),Z480,Z480⟩,⟨(R u28 Z1300 28),Z5198,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2236,Z5781,Z2236,Z2236⟩,⟨Z3124,Z7005,Z3124,Z3124⟩⟩,⟨⟨Z663,(R (R Z4827 u32 32) u96 96),Z663,Z663⟩,⟨Z1659,(R (R Z5346 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2404,Z5972,Z2404,Z2404⟩,⟨Z3390,Z7516,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z912 u84 84),(R (R Z4988 u32 32) u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1898,(R (R Z5541 u93 93) u127 127),Z1898,Z1898⟩,⟨Z2658,Z6428,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4000 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1127,(R (R (R (R Z5119 u32 32) u84 84) u96 96) u109 109),Z1127,Z1127⟩,⟨(R u57 Z2089 57),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),Z6795,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u75 Z529 75),Z4516,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R u75 Z1379 75),(R (R Z5237 u32 32) u96 96),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u100 Z2273 100),Z5809,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 Z3201 126),Z7124,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4861,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R Z5382 u109 109),Z1712,Z1712⟩,⟨(R Z2452 u127 127),Z6040,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3501,Z7656,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3784,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5017 u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1957,(R (R Z5598 u32 32) u96 96),Z1957,Z1957⟩,⟨(R Z2740 u55 55),Z6512,(R Z2740 u55 55),(R Z2740 u55 55)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4124 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R (R Z5147 u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2157,(R Z5725 u109 109),Z2157,Z2157⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6887,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4720 u117 117) u127 127),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R u28 Z1415 28) u32 32),Z5270,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2291,(R (R Z5833 u109 109) u117 117),Z2291,Z2291⟩,⟨(R (R Z3315 u96 96) u127 127),Z7316,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z769,(R Z4898 u117 117),Z769,Z769⟩,⟨(R u100 Z1752 100),(R (R Z5414 u117 117) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2495,(R Z6100 u55 55),Z2495,Z2495⟩,⟨Z3550,(R Z7793 u55 55),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z4941,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1817 u67 67),Z5458,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2560,Z6280,Z2560,Z2560⟩⟩,⟨⟨Z291,Z3854,Z291,Z291⟩,⟨Z1049,(R (R Z5065 u84 84) u109 109),Z1049,Z1049⟩,⟨(R u71 Z2016 71),(R (R Z5618 u32 32) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6644,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z453,Z4276,Z453,Z453⟩,⟨(R u57 Z1242 57),(R (R Z5179 u84 84) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u75 Z2219 75),Z5755,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u121 Z3048 121),Z6937,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z623,(R Z4780 u117 117),Z623,Z623⟩,⟨(R u126 Z1546 126),(R (R Z5314 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2367 62),(R Z5869 u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3359,(R Z7443 u55 55),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z879,(R (R Z4971 u93 93) u109 109),Z879,Z879⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R (R Z5511 u32 32) u93 93) u96 96),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R (R Z2635 u52 52) u55 55),Z6359,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩⟩,⟨⟨(R u71 Z320 71),Z3880,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1102,(R (R Z5088 u84 84) u93 93),Z1102,Z1102⟩,⟨(R u100 Z2061 100),(R (R (R Z5634 u32 32) u96 96) u117 117),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u116 Z2917 116),Z6727,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z485,(R Z4416 u93 93),Z485,Z485⟩,⟨Z1331,(R (R Z5209 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2246,(R Z5790 u109 109),Z2246,Z2246⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7055,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z680,(R (R Z4831 u32 32) u96 96),Z680,Z680⟩,⟨(R u1 Z1672 1),(R (R Z5350 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2409,Z5988,Z2409,Z2409⟩,⟨Z3454,(R Z7521 u55 55),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3755,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,(R Z5004 u109 109),Z917,Z917⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5557 u93 93),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u116 (R u100 Z2695 100) 116),(R Z6448 u55 55),(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4028,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z5123 u32 32) u84 84) u96 96) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),(R (R Z5650 u32 32) u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2952 121),Z6814,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z4548,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u75 Z1387 75),(R (R Z5241 u32 32) u96 96),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R u100 Z2277 100),Z5814,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u126 Z3207 126),Z7154,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4868 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1732,(R Z5390 u109 109),Z1732,Z1732⟩,⟨Z2459,Z6048,Z2459,Z2459⟩,⟨Z3519,Z7699,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3801,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z971,(R Z5030 u109 109),Z971,Z971⟩,⟨Z1972,(R (R Z5602 u32 32) u96 96),Z1972,Z1972⟩,⟨Z2772,Z6524,Z2772,Z2772⟩⟩,⟨⟨Z387,(R (R (R Z4139 u32 32) u84 84) u96 96),Z387,Z387⟩,⟨Z1182,(R Z5151 u84 84),Z1182,Z1182⟩,⟨Z2166,(R (R Z5731 u109 109) u127 127),Z2166,Z2166⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6892,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u75 Z577 75),(R (R Z4738 u32 32) u96 96),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1455,(R Z5276 u127 127),Z1455,Z1455⟩,⟨Z2308,Z5838,Z2308,Z2308⟩,⟨Z3320,Z7339,Z3320,Z3320⟩⟩,⟨⟨(R Z782 u32 32),(R Z4905 u84 84),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1756,(R (R Z5423 u93 93) u109 109),Z1756,Z1756⟩,⟨Z2501,Z6124,Z2501,Z2501⟩,⟨Z3570,Z7827,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z4946,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1848 100),Z5470,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2584 u52 52),Z6296,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨Z295,Z3861,Z295,Z295⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5070 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2022 71),(R (R Z5622 u32 32) u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2876 u127 127),Z6664,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z469,Z4292,Z469,Z469⟩,⟨(R u121 Z1271 121),(R Z5185 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u75 Z2225 75),(R Z5762 u109 109),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3069 u127 127),Z6955,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4786 u32 32) u96 96),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1574 u32 32),(R (R Z5332 u93 93) u109 109),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2390 126),Z5926,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3376,Z7483,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z895,(R (R Z4980 u32 32) u96 96),Z895,Z895⟩,⟨(R u100 Z1866 100),(R (R (R Z5515 u32 32) u93 93) u96 96),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 Z2645 116),Z6380,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3884,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1110,(R (R (R (R Z5102 u32 32) u84 84) u93 93) u96 96),Z1110,Z1110⟩,⟨(R u100 Z2069 100),(R (R Z5638 u32 32) u96 96),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z2935 57),Z6744,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z489,(R (R (R Z4440 u32 32) u96 96) u109 109),Z489,Z489⟩,⟨Z1339,(R Z5218 u117 117),Z1339,Z1339⟩,⟨Z2254,(R Z5794 u109 109),Z2254,Z2254⟩,⟨(R u62 Z3191 62),Z7068,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z700,(R (R Z4835 u32 32) u96 96),Z700,Z700⟩,⟨(R u65 Z1694 65),Z5370,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2417,Z6012,Z2417,Z2417⟩,⟨Z3471,Z7584,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,(R Z5008 u117 117),Z940,Z940⟩,⟨Z1926,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1926,Z1926⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6468,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4064,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R Z5138 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),Z5710,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2957 121),Z6830,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z4580,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u28 Z1398 28),(R (R Z5245 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2281,(R Z5818 u109 109),Z2281,Z2281⟩,⟨Z3230,(R Z7171 u55 55),Z3230,Z3230⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z4879 u109 109) u117 117),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u100 Z1740 100),Z5397,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2467,Z6059,Z2467,Z2467⟩,⟨Z3525,Z7727,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3823,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z976,Z5037,Z976,Z976⟩,⟨Z1976,(R (R Z5606 u32 32) u96 96),Z1976,Z1976⟩,⟨(R u62 Z2781 62),Z6580,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4168 u84 84),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R Z1204 u32 32),(R (R Z5156 u84 84) u127 127),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2183,Z5738,Z2183,Z2183⟩,⟨Z3018,Z6896,Z3018,Z3018⟩⟩,⟨⟨Z585,(R (R (R Z4755 u32 32) u84 84) u96 96),Z585,Z585⟩,⟨Z1469,Z5292,Z1469,Z1469⟩,⟨Z2318,(R Z5846 u127 127),Z2318,Z2318⟩,⟨Z3326,Z7350,Z3326,Z3326⟩⟩,⟨⟨Z791,(R Z4911 u84 84),Z791,Z791⟩,⟨Z1765,(R (R Z5434 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2505,Z6160,Z2505,Z2505⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3608,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z805 u96 96),(R (R Z4920 u84 84) u127 127),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1791,(R (R (R Z5439 u32 32) u96 96) u117 117),Z1791,Z1791⟩,⟨(R u57 Z2518 57),Z6248,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z267,Z3830,Z267,Z267⟩,⟨(R u28 Z987 28),(R Z5046 u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1990 7),(R (R Z5611 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2790 62),(R Z6600 u55 55),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4200 u93 93),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5165 u84 84) u109 109),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2189,Z5745,Z2189,Z2189⟩,⟨(R u57 Z3029 57),Z6919,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z605,(R Z4765 u84 84),Z605,Z605⟩,⟨(R u62 Z1509 62),(R Z5306 u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2354 62),(R Z5852 u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3337,Z7379,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z4956,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5484 u109 109) u117 117),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 Z2599 116),Z6324,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3873,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,(R Z5078 u84 84),Z1079,Z1079⟩,⟨Z2044,(R (R (R Z5627 u32 32) u96 96) u109 109),Z2044,Z2044⟩,⟨(R (R (R Z2900 u52 52) u55 55) u64 64),(R Z6708 u55 55),(R (R (R Z2900 u52 52) u55 55) u64 64),(R (R (R Z2900 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z477,Z4344,Z477,Z477⟩,⟨(R u28 Z1290 28),(R (R Z5192 u84 84) u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u75 Z2233 75),Z5771,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3103,Z6988,Z3103,Z3103⟩⟩,⟨⟨Z654,(R (R (R Z4813 u32 32) u93 93) u96 96),Z654,Z654⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R Z5343 u32 32) u96 96),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2401,Z5956,Z2401,Z2401⟩,⟨Z3385,Z7508,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z909,(R (R Z4985 u32 32) u96 96),Z909,Z909⟩,⟨Z1893,(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),Z1893,Z1893⟩,⟨Z2652,Z6408,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3988,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1124,(R (R (R Z5116 u32 32) u84 84) u96 96),Z1124,Z1124⟩,⟨Z2080,(R (R (R Z5643 u32 32) u96 96) u117 117),Z2080,Z2080⟩,⟨(R u57 Z2943 57),Z6789,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u75 Z523 75),(R (R Z4461 u32 32) u96 96),(R u75 Z523 75),(R u75 Z523 75)⟩,⟨Z1352,(R (R Z5231 u93 93) u117 117),Z1352,Z1352⟩,⟨(R u100 Z2270 100),Z5800,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3197 126),Z7091,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z705,(R Z4858 u127 127),Z705,Z705⟩,⟨(R u65 Z1703 65),Z5376,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2449 u109 109),Z6030,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3495,Z7639,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3778,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z958,Z5014,Z958,Z958⟩,⟨Z1948,(R (R Z5571 u93 93) u127 127),Z1948,Z1948⟩,⟨Z2726,(R Z6492 u55 55),Z2726,Z2726⟩⟩,⟨⟨(R u71 Z365 71),Z4096,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),(R (R Z5144 u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2145,(R Z5716 u127 127),Z2145,Z2145⟩,⟨(R u121 Z2962 121),Z6874,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z563 28),Z4668,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1409 28),Z5265,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u100 Z2286 100),(R Z5826 u109 109),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u126 Z3301 126),Z7303,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4890 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1749 100),Z5406,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2485,Z6080,Z2485,Z2485⟩,⟨Z3545,Z7787,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z810 u96 96),Z4930,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u100 Z1797 100),Z5454,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2547 121),Z6268,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z287,Z3837,Z287,Z287⟩,⟨Z1044,(R Z5062 u84 84),Z1044,Z1044⟩,⟨(R u71 Z2010 71),(R (R Z5615 u32 32) u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2815 126),(R Z6628 u55 55),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z440,Z4248,Z440,Z440⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5174 u84 84) u117 117),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2206,(R Z5752 u127 127),Z2206,Z2206⟩,⟨(R u57 Z3033 57),Z6932,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z618,Z4773,Z618,Z618⟩,⟨(R u62 Z1520 62),Z5310,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2362 62),(R Z5862 u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3353,Z7400,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,(R (R (R Z4966 u32 32) u93 93) u96 96),Z864,Z864⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5496,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2629,(R Z6348 u55 55),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z316 7),Z3877,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1087,(R Z5082 u84 84),Z1087,Z1087⟩,⟨(R Z2055 u36 36),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u116 Z2911 116),Z6717,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z481,(R (R (R Z4372 u32 32) u93 93) u96 96),Z481,Z481⟩,⟨(R u28 Z1302 28),(R Z5200 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2242,(R Z5783 u117 117),Z2242,Z2242⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7027,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z675,(R (R Z4828 u32 32) u96 96),Z675,Z675⟩,⟨(R u1 Z1663 1),(R (R Z5347 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2405,Z5976,Z2405,Z2405⟩,⟨Z3443,Z7517,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3752,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z913 u84 84),(R (R Z4989 u32 32) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1919 u109 109),(R Z5549 u93 93),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2665,Z6432,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z337 7),Z4008,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1128,(R (R (R Z5120 u32 32) u84 84) u96 96),Z1128,Z1128⟩,⟨(R u57 Z2093 57),(R (R (R Z5647 u32 32) u96 96) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2948 57),Z6802,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u75 Z531 75),(R Z4524 u109 109),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u75 Z1381 75),(R (R Z5238 u32 32) u96 96),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2274,(R Z5810 u127 127),Z2274,Z2274⟩,⟨(R u126 Z3202 126),Z7139,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4864 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1720,Z5383,Z1720,Z1720⟩,⟨(R (R Z2453 u109 109) u127 127),Z6041,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3505,(R Z7659 u55 55),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3786,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z967 u67 67) u84 84),Z5018,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1963,(R (R Z5599 u32 32) u96 96),Z1963,Z1963⟩,⟨(R Z2741 u55 55),Z6513,(R Z2741 u55 55),(R Z2741 u55 55)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4128 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R Z5148 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2159,(R Z5727 u109 109),Z2159,Z2159⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6888,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u75 Z573 75),Z4724,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R (R u28 Z1417 28) u32 32),(R Z5273 u117 117),(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨Z2299,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2299,Z2299⟩,⟨Z3317,Z7328,Z3317,Z3317⟩⟩,⟨⟨Z771,(R Z4899 u117 117),Z771,Z771⟩,⟨(R u100 Z1753 100),Z5415,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2498,Z6108,Z2498,Z2498⟩,⟨Z3564,(R Z7795 u55 55),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),Z4942,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1845 100),Z5461,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2567,Z6281,Z2567,Z2567⟩⟩,⟨⟨Z292,Z3858,Z292,Z292⟩,⟨Z1050,(R Z5066 u84 84),Z1050,Z1050⟩,⟨(R u71 Z2018 71),(R (R Z5619 u32 32) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6652 u55 55),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z456,Z4280,Z456,Z456⟩,⟨(R u57 Z1248 57),(R Z5180 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2220,Z5758,Z2220,Z2220⟩,⟨(R u121 Z3058 121),Z6942,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z624,Z4781,Z624,Z624⟩,⟨Z1553,Z5325,Z1553,Z1553⟩,⟨(R u62 Z2368 62),(R (R Z5871 u117 117) u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3372,Z7456,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z882,(R Z4972 u93 93),Z882,Z882⟩,⟨(R u100 Z1862 100),(R (R (R Z5512 u32 32) u93 93) u96 96),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 Z2640 116),Z6368,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3881,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,(R (R (R Z5089 u32 32) u84 84) u96 96),Z1103,Z1103⟩,⟨Z2064,(R (R Z5635 u32 32) u96 96),Z2064,Z2064⟩,⟨(R u116 Z2921 116),Z6732,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z486,(R (R Z4428 u32 32) u96 96),Z486,Z486⟩,⟨(R Z1336 u92 92),Z5211,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2248,(R Z5791 u109 109),Z2248,Z2248⟩,⟨(R u62 Z3182 62),Z7056,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z689,(R (R Z4832 u32 32) u96 96),Z689,Z689⟩,⟨(R u1 Z1677 1),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2411,Z5996,Z2411,Z2411⟩,⟨Z3456,Z7535,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z87,Z3756,Z87,Z87⟩,⟨Z921,Z5005,Z921,Z921⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5559 u93 93) u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u116 Z2697 116),Z6452,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4036 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5124 u32 32) u84 84) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2954 121),(R Z6817 u55 55),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z4556,(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R Z1389 u92 92),(R (R Z5242 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2278,(R Z5815 u127 127),Z2278,Z2278⟩,⟨(R u126 Z3208 126),Z7158,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z4869,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R Z1734 u36 36),(R Z5391 u109 109),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2461,Z6052,Z2461,Z2461⟩,⟨Z3521,Z7701,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3803,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z972 28),(R (R Z5032 u109 109) u117 117),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1973,(R (R Z5603 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u62 Z2774 62),(R Z6532 u55 55),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4140 u32 32) u84 84) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1189,(R (R Z5153 u84 84) u117 117),Z1189,Z1189⟩,⟨Z2171,Z5733,Z2171,Z2171⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6893,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u75 Z579 75),Z4749,(R u75 Z579 75),(R u75 Z579 75)⟩,⟨Z1458,(R Z5277 u109 109),Z1458,Z1458⟩,⟨Z2310,Z5841,Z2310,Z2310⟩,⟨Z3322,(R Z7342 u55 55),Z3322,Z3322⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4907 u84 84) u93 93),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1757,(R (R Z5427 u93 93) u117 117),Z1757,Z1757⟩,⟨Z2502,Z6128,Z2502,Z2502⟩,⟨Z3575,Z7837,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),Z4949,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1849 100),(R Z5472 u127 127),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2585,Z6300,Z2585,Z2585⟩⟩,⟨⟨Z296,Z3862,Z296,Z296⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5071 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),(R (R Z5623 u32 32) u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6672 u55 55),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z470,Z4308,Z470,Z470⟩,⟨(R u121 Z1276 121),(R (R Z5186 u84 84) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,(R Z5765 u109 109),Z2226,Z2226⟩,⟨Z3071,Z6967,Z3071,Z3071⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4791 u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1577 u32 32),(R Z5334 u93 93),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u126 Z2391 126),Z5930,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3378,Z7490,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z897,(R (R Z4981 u32 32) u96 96),Z897,Z897⟩,⟨Z1871,(R (R (R Z5516 u32 32) u93 93) u96 96),Z1871,Z1871⟩,⟨(R u116 Z2646 116),Z6384,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3885,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1114,(R (R Z5106 u84 84) u93 93),Z1114,Z1114⟩,⟨Z2070,(R (R (R Z5639 u32 32) u96 96) u117 117),Z2070,Z2070⟩,⟨(R u57 Z2938 57),Z6764,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z490,(R (R Z4444 u32 32) u96 96),Z490,Z490⟩,⟨(R Z1340 u92 92),Z5219,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2255,(R (R Z5795 u109 109) u127 127),Z2255,Z2255⟩,⟨(R u62 Z3192 62),Z7069,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z701,(R (R Z4836 u32 32) u96 96),Z701,Z701⟩,⟨(R u65 Z1695 65),Z5371,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2423,Z6016,Z2423,Z2423⟩,⟨Z3472,(R Z7587 u55 55),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨Z941,Z5009,Z941,Z941⟩,⟨Z1928,(R (R Z5563 u93 93) u109 109),Z1928,Z1928⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6472,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4069 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R Z5139 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2131 u109 109),Z5712,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2958 121),Z6835,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z546,Z4584,Z546,Z546⟩,⟨(R u28 Z1402 28),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u100 Z2282 100),(R (R Z5819 u109 109) u117 117),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R (R Z3232 u55 55) u64 64),Z7293,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4881 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1741 100),(R Z5399 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2472,Z6060,Z2472,Z2472⟩,⟨Z3527,(R Z7729 u55 55),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3826,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z978 28),(R Z5038 u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1977,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1977,Z1977⟩,⟨(R u62 Z2783 62),Z6584,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4176 u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1205,(R Z5158 u84 84),Z1205,Z1205⟩,⟨Z2185,(R Z5739 u117 117),Z2185,Z2185⟩,⟨(R u57 Z3019 57),Z6897,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z598 u92 92),(R Z4759 u84 84),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1470,(R Z5299 u117 117),Z1470,Z1470⟩,⟨Z2319,(R Z5848 u117 117),Z2319,Z2319⟩,⟨Z3328,Z7364,Z3328,Z3328⟩⟩,⟨⟨Z795,(R (R Z4913 u84 84) u109 109),Z795,Z795⟩,⟨(R Z1787 u36 36),(R (R (R Z5435 u32 32) u96 96) u109 109),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2506,(R Z6168 u55 55),Z2506,Z2506⟩,Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35642 ok35642)
