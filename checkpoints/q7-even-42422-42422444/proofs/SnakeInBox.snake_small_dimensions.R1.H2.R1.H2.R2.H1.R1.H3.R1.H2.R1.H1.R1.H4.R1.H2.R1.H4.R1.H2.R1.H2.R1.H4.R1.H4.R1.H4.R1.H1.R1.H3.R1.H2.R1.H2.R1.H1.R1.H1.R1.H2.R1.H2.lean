import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s21567 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150548916650155622428) (lf 57349) (lf 57349)) (node (lf 837764100167843978) (lf 134704670638100) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449862223) (lf 1071971067906097172) (lf 7449862223) (lf 7449862223)) (lf 925793)) (node (node (lf 221195) (lf 8456585256) (lf 221195) (lf 221195)) (node (lf 1466515) (lf 1103512763743715396) (lf 1466515) (lf 1466515)) (node (lf 9076798001593970114710) (lf 6789194542823244169252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277119)) (node (node (lf 5704425491) (lf 98964503085108) (lf 5704425491) (lf 5704425491)) (node (lf 12953575583) (lf 7231871349203642138632) (lf 12953575583) (lf 12953575583)) (node (lf 123710025179345) (lf 7969930297422576746566) (lf 123710025179345) (lf 123710025179345)) (lf 954848888546885643)) (node (node (lf 14966579355) (lf 9150593984532266614870) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 7674737324360576057356) (lf 44535120453641) (lf 44535120453641)) (lf 110620845065368920025317422) (lf 116555346771979))) (node (node (node (lf 1204359) (lf 94565516541992) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 134703462531104) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159329734856) (lf 7969741119849947774998) (lf 123159329734856) (lf 123159329734856)) (lf 3244301)) (node (node (lf 112711552966797) (lf 954857686519414828) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819308711) (lf 738665108095533064) (lf 12819308711) (lf 12819308711)) (node (lf 6510288969) (lf 7010591501604692099110) (lf 6510288969) (lf 6510288969)) (lf 3375437)) (node (node (lf 3825475607) (lf 900825487046672448) (lf 3825475607) (lf 3825475607)) (node (lf 5033746499) (lf 7969885227341442498568) (lf 5033746499) (lf 5033746499)) (lf 195719848542244) (lf 125353654517800)) (node (node (lf 15235063971) (lf 125352782151780) (lf 15235063971) (lf 15235063971)) (node (lf 119311039013061) (lf 972862187813158932) (lf 119311039013061) (lf 119311039013061)) (lf 811059) (lf 125351842578443))) (node (node (node (lf 2483134469) (lf 102263037575208) (lf 2483134469) (lf 2483134469)) (node (lf 7449600047) (lf 1103475378334548006) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522515988) (lf 7969930271034297679894) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3440925)) (node (node (lf 1302663) (lf 8412580087702768582708) (lf 1302663) (lf 1302663)) (node (lf 1107989973884518550) (lf 6272568599774962565128) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1117015867454554312) (lf 7231952435987167510576) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3318163)) (node (node (lf 1269787) (lf 954873079682203720) (lf 1269787) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 891789696731086860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15504007335) (lf 954862082686615563)) (node (node (lf 1026919682631049378) (lf 1103472077786349576) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 112163810721930) (lf 855774093314916372) (lf 112163810721930) (lf 112163810721930)) (lf 2007253) (lf 774704900767809564))) (node (node (node (lf 581639) (lf 1026937269984591912) (lf 581639) (lf 581639)) (node (lf 91880723694654925561987088) (lf 1103496269726875696) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641372183) (lf 855780690384781344) (lf 52232641372183) (lf 52232641372183)) (lf 3440941)) (node (node (lf 11879456909) (lf 954862084565925940) (lf 11879456909) (lf 11879456909)) (node (lf 1414164371814629402) (lf 7674539163777948139528) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832738461) (lf 8781532985775163473976) (lf 14832738461) (lf 14832738461)) (lf 3309935)) (node (node (lf 120956816408716) (lf 1117004866230616140) (lf 120956816408716) (lf 120956816408716)) (node (lf 98531217785703672605851654) (lf 7969732107153134878732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15436906696) (lf 963880277192015879)) (node (node (lf 31339370061863) (lf 1103478675124649996) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306155323533) (lf 882806686598234132) (lf 130306155323533) (lf 130306155323533)) (lf 16712130777) (lf 837755300114546716)))) (node (node (node (node (lf 155659) (lf 1008892086894460956) (lf 155659) (lf 155659)) (node (lf 26941055131661) (lf 1103478675795738646) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418185) (lf 855766396733489174) (lf 62127843418185) (lf 62127843418185)) (lf 3195139)) (node (node (lf 1269899) (lf 7084360466799689891884) (lf 1269899) (lf 1269899)) (node (lf 1387139475112869924) (lf 1103496271471706186) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 5973401685) (lf 7674674287159932289060) (lf 5973401685) (lf 5973401685)) (lf 3178821)) (node (node (lf 46732801187861) (lf 900822187572265018) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356228129) (lf 8191102041038283653128) (lf 35738356228129) (lf 35738356228129)) (lf 123709958062288) (lf 94567328481320)) (node (node (lf 4362346525) (lf 1117010363386036310) (lf 4362346525) (lf 4362346525)) (node (lf 48933166948361) (lf 792716001010696212) (lf 48933166948361) (lf 48933166948361)) (lf 16040902830) (lf 1008923973335646294))) (node (node (node (lf 1335435) (lf 900818886352863272) (lf 1335435) (lf 1335435)) (node (lf 1062944631225090188) (lf 134706147213344) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 7010591492808599076886) (lf 5839167571) (lf 5839167571)) (lf 3162383)) (node (node (lf 7527046286980976582794) (lf 963864885774172204) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16577405079) (lf 855758700151996424) (lf 16577405079) (lf 16577405079)) (node (lf 136903762043093) (lf 7674674288259443916838) (lf 136903762043093) (lf 136903762043093)) (lf 3211601)) (node (node (lf 5973155863) (lf 1008911876761583680) (lf 5973155863) (lf 5973155863)) (node (lf 15235326147) (lf 8191327221019652587528) (lf 15235326147) (lf 15235326147)) (lf 15906676963) (lf 136348502523944)) (node (node (lf 12013887651) (lf 1117019159479009382) (lf 12013887651) (lf 12013887651)) (node (lf 119310502109321) (lf 96760244731924) (lf 119310502109321) (lf 119310502109321)) (lf 2007267) (lf 126452293746699))) (node (node (node (lf 4630814725) (lf 1035933474257109032) (lf 4630814725) (lf 4630814725)) (node (lf 16040468655) (lf 1103490771497566246) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530437) (lf 747682203089240090) (lf 119311307530437) (lf 119311307530437)) (lf 3277089)) (node (node (lf 1187857) (lf 7527172400960118521908) (lf 1187857) (lf 1187857)) (node (lf 66524279119913) (lf 7231799291609604079624) (lf 66524279119913) (lf 66524279119913)) (node (lf 122060556353738) (lf 7305766433879904206896) (lf 122060556353738) (lf 122060556353738)) (lf 3391845)) (node (node (lf 10671595675) (lf 963880279876485192) (lf 10671595675) (lf 10671595675)) (node (lf 125908377215173) (lf 999876089398591500) (lf 125908377215173) (lf 125908377215173)) (lf 16577781959) (lf 98963563118603)) (node (node (lf 56627600613411) (lf 1103483072902791176) (lf 56627600613411) (lf 56627600613411)) (node (lf 42336231399437) (lf 972867685371379732) (lf 42336231399437) (lf 42336231399437)) (lf 8121147479) (lf 1026906483658653724))) (node (node (node (lf 1630343) (lf 117655261069352) (lf 1630343) (lf 1630343)) (node (lf 106114751783085) (lf 1103490772705525816) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610110881991) (lf 891813885987192864) (lf 122610110881991) (lf 122610110881991)) (lf 3178801)) (node (node (lf 14027202705) (lf 9150548929844295155764) (lf 14027202705) (lf 14027202705)) (node (lf 105015911211163) (lf 828737101985218568) (lf 105015911211163) (lf 105015911211163)) (node (lf 105785658228184424395685918) (lf 7969930289725995352120) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3252619)) (node (node (lf 2214846491) (lf 963886876946251860) (lf 2214846491) (lf 2214846491)) (node (lf 127008023060679) (lf 7969759128750899150860) (lf 127008023060679) (lf 127008023060679)) (lf 1630363545429098538) (lf 109958276907019)) (node (node (lf 26940786647049) (lf 1103496267310956556) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898132620) (lf 882809985133166612) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007277) (lf 864776897878818844)))) (node (node (node (node (lf 548883) (lf 1116978477951549468) (lf 548883) (lf 548883)) (node (lf 1351104630041640972) (lf 1103496267982045206) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553310987325458780586000) (lf 972859988789952534) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3350935)) (node (node (lf 42334217805837) (lf 9150395803058917769260) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387139475112755220) (lf 630578715964833800) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 8120901719) (lf 7969849213937586257956) (lf 8120901719) (lf 8120901719)) (lf 3211591)) (node (node (lf 14429642899) (lf 1008908579568877626) (lf 14429642899) (lf 14429642899)) (node (lf 106115624272048) (lf 7969786148149640167432) (lf 106115624272048) (lf 106115624272048)) (lf 7181492323) (lf 109955994943499)) (node (node (lf 1335331) (lf 1026943868799320160) (lf 1335331) (lf 1335331)) (node (lf 119310502125765) (lf 891795194289242132) (lf 119310502125765) (lf 119310502125765)) (lf 7584211025) (lf 1026943869403299936))) (node (node (node (lf 1597603) (lf 1008905279020367912) (lf 1597603) (lf 1597603)) (node (lf 3288719399) (lf 1103486373316771876) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 8191183113528157863958) (lf 14295916691) (lf 14295916691)) (lf 3293455)) (node (node (lf 647215) (lf 1026915281496997932) (lf 647215) (lf 647215)) (node (lf 12819161239) (lf 936823494652624904) (lf 12819161239) (lf 12819161239)) (node (lf 123709622493385) (lf 7231979452087373643814) (lf 123709622493385) (lf 123709622493385)) (lf 3391829)) (node (node (lf 3825377289) (lf 1026926276613275712) (lf 3825377289) (lf 3825377289)) (node (lf 15235375299) (lf 76967961591820) (lf 15235375299) (lf 15235375299)) (lf 15906676933) (lf 918828891043889196)) (node (node (lf 29140078370853) (lf 136347495825514) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027399305) (lf 108856349032468) (lf 14027399305) (lf 14027399305)) (lf 2023635) (lf 136348502524016))) (node (node (node (lf 11074117765) (lf 918844280247222312) (lf 11074117765) (lf 11074117765)) (node (lf 12819226791) (lf 1103503965637296166) (lf 12819226791) (lf 12819226791)) (node (lf 1098997070630109380) (lf 747687700647411744) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3227943)) (node (node (lf 5435957261) (lf 7822338320538517733428) (lf 5435957261) (lf 5435957261)) (node (lf 8120639529) (lf 7969669054559328321544) (lf 8120639529) (lf 8120639529)) (node (lf 1810645) (lf 7231979461982978293816) (lf 1810645) (lf 1810645)) (lf 3539301)) (node (node (lf 1286173) (lf 1035937872572366920) (lf 1286173) (lf 1286173)) (node (lf 7822338331541218279556) (lf 6125012663782550487052) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 127008828350631) (lf 900825487650652224)) (node (node (lf 10847144907794660253702) (lf 1103492968507588616) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 114912724082885) (lf 936839987327189012) (lf 114912724082885) (lf 114912724082885)) (lf 16712130791) (lf 7379508363183486566428))) (node (node (node (lf 79791760605864921497911300) (lf 1117015860944044072) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105564995960976) (lf 1103489673596534846) (lf 105564995960976) (lf 105564995960976)) (node (lf 122609976631495) (lf 936857579513495584) (lf 122609976631495) (lf 122609976631495)) (lf 3391797)) (node (node (lf 3422724115) (lf 9150593965840568942644) (lf 3422724115) (lf 3422724115)) (node (lf 102816283967642) (lf 972852292208558088) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967038111) (lf 7305793463174249873470) (lf 14967038111) (lf 14967038111)) (lf 3506553)) (node (node (lf 2080595991) (lf 1008922873220038740) (lf 2080595991) (lf 2080595991)) (node (lf 8486466154191170060422) (lf 7305739392490930634764) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906676909) (lf 1026932871938015243)) (node (node (lf 10920724719606218129416) (lf 134701180551188) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 5436465223) (lf 891820483057057812) (lf 5436465223) (lf 5436465223)) (lf 69826438225983) (lf 900805695837372444)))) (node (node (node (node (lf 1138821) (lf 1008900880973791272) (lf 1138821) (lf 1138821)) (node (lf 130304007577771) (lf 134701985955872) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085556937) (lf 7969732112650693017622) (lf 123709085556937) (lf 123709085556937)) (lf 3293449)) (node (node (lf 81000834017453136398098442) (lf 8412580083304722071596) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 134152768102564) (lf 6789032397843495747592) (lf 134152768102564) (lf 134152768102564)) (node (lf 66526426865737) (lf 6789167522324991524902) (lf 66526426865737) (lf 66526426865737)) (lf 3342663)) (node (node (lf 1543675913) (lf 1116994970625966138) (lf 1543675913) (lf 1543675913)) (node (lf 12953518256) (lf 7305739390291907379208) (lf 12953518256) (lf 12953518256)) (lf 15504007331) (lf 117656804573224)) (node (node (lf 6644097059) (lf 1035953265735155812) (lf 6644097059) (lf 6644097059)) (node (lf 14027399367) (lf 738675003700232212) (lf 14027399367) (lf 14027399367)) (lf 974947) (lf 1117015860944044043))) (node (node (node (lf 1409359877) (lf 1116991671687872552) (lf 1409359877) (lf 1409359877)) (node (lf 4228243499) (lf 1103496268921569316) (lf 4228243499) (lf 4228243499)) (node (lf 1728659) (lf 7969849206241004863510) (lf 1728659) (lf 1728659)) (lf 3522841)) (node (node (lf 1302673) (lf 94566456623148) (lf 1302673) (lf 1302673)) (node (lf 1107989974287270054) (lf 5682272789415183171592) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1008925627905638600) (lf 7305739408983605051434) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3539285)) (node (node (lf 5972959241) (lf 1116998268758130752) (lf 5972959241) (lf 5972959241)) (node (lf 55530505183301) (lf 792710503452540940) (lf 55530505183301) (lf 55530505183301)) (lf 1892455) (lf 94565113888779)) (node (node (lf 88255274378863047984037892) (lf 1103458883646619656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175202411205714526218) (lf 130849265942548) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1728691) (lf 8456634379))) (node (node (node (lf 1105927) (lf 109959619084328) (lf 1105927) (lf 1105927)) (node (lf 35737416605737) (lf 1103486374122078256) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775721031) (lf 828753594659684384) (lf 52232775721031) (lf 52232775721031)) (lf 3408169)) (node (node (lf 3288604689) (lf 8265096207105371308084) (lf 3288604689) (lf 3288604689)) (node (lf 136902151184565) (lf 6125012661583527231496) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305037) (lf 8781505964177399201848) (lf 15101305037) (lf 15101305037)) (lf 3506539)) (node (node (lf 18143888187405) (lf 109959619412040) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172896167501956) (lf 747674506507845644) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 15504023753) (lf 105560632983563)) (node (node (lf 1035923583015338118) (lf 1103512759717183496) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713566560397) (lf 855780690384781332) (lf 112713566560397) (lf 112713566560397)) (lf 2023655) (lf 810733701947621404))) (node (node (node (lf 900799099506311300) (lf 125352782102568) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1482931) (lf 1103490773510832196) (lf 1482931) (lf 1482931)) (node (lf 8191327264458147414166) (lf 6494001601647080685604) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3522869)) (node (node (lf 14161207443) (lf 1026919679543509044) (lf 14161207443) (lf 14161207443)) (node (lf 12953575611) (lf 6789140484234552836104) (lf 12953575611) (lf 12953575611)) (node (lf 53332690018337) (lf 7969885257028256448574) (lf 53332690018337) (lf 53332690018337)) (lf 3383707)) (node (node (lf 6375596055) (lf 1117009263874408532) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453701) (lf 7305766414088694906892) (lf 44535120453701) (lf 44535120453701)) (lf 62129856929895) (lf 1117004867103031372)) (node (node (lf 102816082665643) (lf 134702925594644) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 972886377069330452) (lf 6375989323) (lf 6375989323)) (lf 1040449) (lf 954848890023739420))))) (node (node (node (node (node (lf 90117) (lf 8412724189696705167388) (lf 90117) (lf 90117)) (node (lf 837765199679471754) (lf 134706147213332) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1712209) (lf 1071975465952673812) (lf 1712209) (lf 1712209)) (lf 925761)) (node (node (lf 352267) (lf 136347495825448) (lf 352267) (lf 352267)) (node (lf 12550824099) (lf 1103496271203270726) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 7969786163542802956324) (lf 1777753) (lf 1777753)) (lf 3309887)) (node (node (lf 3557007381) (lf 1116991671688364084) (lf 3557007381) (lf 3557007381)) (node (lf 864796144299262110) (lf 7305658325498614562824) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123709890961617) (lf 8191327255104513048646) (lf 123709890961617) (lf 123709890961617)) (lf 1008892087498440732)) (node (node (lf 12819095703) (lf 1026938370301657174) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964745) (lf 82465519747092) (lf 48933166964745) (lf 48933166964745)) (lf 110621361578709332299202606) (lf 116555749425163))) (node (node (node (lf 1335431) (lf 1116987273641295912) (lf 1335431) (lf 1335431)) (node (lf 792728653582860428) (lf 134704133701664) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008921229187940496) (lf 8781415873493153955862) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3260685)) (node (node (lf 6346382602072256233604) (lf 9150539918246993887276) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819308695) (lf 747672307484491784) (lf 12819308695) (lf 12819308695)) (node (lf 8120967257) (lf 7231952430489609371686) (lf 8120967257) (lf 8120967257)) (lf 3457357)) (node (node (lf 5972959255) (lf 954868681635692608) (lf 5972959255) (lf 5972959255)) (node (lf 13356277955) (lf 8191246156226359771144) (lf 13356277955) (lf 13356277955)) (lf 1603336999258325028) (lf 126453166161960)) (node (node (lf 11476983971) (lf 1117018059967430756) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 1071941381091704852) (lf 14027399365) (lf 14027399365)) (lf 679987) (lf 1117018060974129252))) (node (node (node (lf 4630618117) (lf 963875879145439272) (lf 4630618117) (lf 4630618117)) (node (lf 11879702699) (lf 1103478676869480486) (lf 11879702699) (lf 11879702699)) (node (lf 1531270608053633044) (lf 8191291199919214952470) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3490077)) (node (node (lf 1433735) (lf 864790092018352180) (lf 1433735) (lf 1433735)) (node (lf 1515577) (lf 6493929528659879837704) (lf 1515577) (lf 1515577)) (node (lf 14967005387) (lf 7305739412282139934768) (lf 14967005387) (lf 14967005387)) (lf 3342687)) (node (node (lf 10404098780955983101962) (lf 9150539933640156676168) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 97926681079912863791333380) (lf 909804095509004300) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577847527) (lf 963869285364187188)) (node (node (lf 1026915284114751620) (lf 1103473177297993736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 882795691481792532) (lf 1679437) (lf 1679437)) (lf 2007221) (lf 810733698323644444))) (node (node (node (lf 1122439) (lf 116555749425192) (lf 1122439) (lf 1122439)) (node (lf 91882494582086001678942224) (lf 1103500667773452336) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 65426780905495) (lf 972874282441244704) (lf 65426780905495) (lf 65426780905495)) (lf 3457325)) (node (node (lf 14026940557) (lf 9150539922645040398388) (lf 14026940557) (lf 14026940557)) (node (lf 1414162721943142426) (lf 738665108095631368) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 7453376419664914595896) (lf 1826911) (lf 1826911)) (lf 3482023)) (node (node (lf 120956816408716) (lf 8265105231896812109908) (lf 120956816408716) (lf 120956816408716)) (node (lf 98531217821732469624815622) (lf 6789149493632830849036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16644882632) (lf 963880280480464968)) (node (node (lf 26940786663433) (lf 1103483073171226636) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793800333) (lf 891813885987192852) (lf 121509793800333) (lf 121509793800333)) (lf 16712130745) (lf 837755301054070812)))) (node (node (node (node (lf 286731) (lf 1026906485403975708) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 1103483073842315286) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 882787994900365334) (lf 62128917192781) (lf 62128917192781)) (lf 3227907)) (node (node (lf 1400971) (lf 7379508371979579588652) (lf 1400971) (lf 1400971)) (node (lf 1387139475112869908) (lf 1103512764146368586) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 6510288983) (lf 7231979450987862016036) (lf 6510288983) (lf 6510288983)) (lf 3195205)) (node (node (lf 1237015) (lf 900822188511789114) (lf 1237015) (lf 1237015)) (node (lf 35738356162593) (lf 6789167505832317108232) (lf 35738356162593) (lf 35738356162593)) (lf 123709823844560) (lf 98965375057960)) (node (node (lf 6509830173) (lf 117656200806486) (lf 6509830173) (lf 6509830173)) (node (lf 48933703852041) (lf 828744798566531092) (lf 48933703852041) (lf 48933703852041)) (lf 1958062) (lf 117656804786262))) (node (node (node (lf 1597579) (lf 918833285130780712) (lf 1597579) (lf 1597579)) (node (lf 1062946280693858444) (lf 1103473179177041956) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 7231952421693516349462) (lf 14430150867) (lf 14430150867)) (lf 3211535)) (node (node (lf 647185) (lf 8412724198492798189612) (lf 647185) (lf 647185)) (node (lf 12819259559) (lf 882780298318872584) (lf 12819259559) (lf 12819259559)) (node (lf 123709622509769) (lf 7969822193439333613606) (lf 123709622509769) (lf 123709622509769)) (lf 3244369)) (node (node (lf 2214764553) (lf 1008911877164236864) (lf 2214764553) (lf 2214764553)) (node (lf 13624729795) (lf 8781623031379431981064) (lf 13624729795) (lf 13624729795)) (lf 15369789637) (lf 136348770959400)) (node (node (lf 15235113123) (lf 1117019159479058534) (lf 15235113123) (lf 15235113123)) (node (lf 13490495625) (lf 101158828113940) (lf 13490495625) (lf 13490495625)) (lf 2007251) (lf 7517061131))) (node (node (node (lf 9463472261) (lf 105560632983592) (lf 9463472261) (lf 9463472261)) (node (lf 11745452199) (lf 1103492970520854566) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237829) (lf 828746997589868570) (lf 121510599237829) (lf 121510599237829)) (lf 3178789)) (node (node (lf 1140957193) (lf 7822320306140008218676) (lf 1140957193) (lf 1140957193)) (node (lf 8120639541) (lf 7305586267904576503816) (lf 8120639541) (lf 8120639541)) (node (lf 122060556353690) (lf 7674701315354766327856) (lf 122060556353690) (lf 122060556353690)) (lf 3424613)) (node (node (lf 12550643867) (lf 1008916275210747976) (lf 12550643867) (lf 12550643867)) (node (lf 125908377247941) (lf 1071933684510261260) (lf 125908377247941) (lf 125908377247941)) (lf 16577781927) (lf 1116991672963498036)) (node (node (lf 10846892702916925472774) (lf 1103486371437723656) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 44535388872717) (lf 1071946878649925652) (lf 44535388872717) (lf 44535388872717)) (lf 8523800679) (lf 6641602571436743295004))) (node (node (node (lf 1122313) (lf 117656200593448) (lf 1122313) (lf 1122313)) (node (lf 106114751766673) (lf 1103496270263746616) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610110881943) (lf 936849882931986464) (lf 122610110881943) (lf 122610110881943)) (lf 3244337)) (node (node (lf 936845489248239752) (lf 963869284760207412) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 102816351084699) (lf 882780298318970888) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321431) (lf 8191291218610912624696) (lf 15101321431) (lf 15101321431)) (lf 3375481)) (node (node (lf 2214846487) (lf 8412724220483030745172) (lf 2214846487) (lf 2214846487)) (node (lf 127008023044291) (lf 7010555458514021908492) (lf 127008023044291) (lf 127008023044291)) (lf 1630363545428901930) (lf 109958679560203)) (node (node (lf 31338833158153) (lf 1103512759985618956) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854107422429315212) (lf 891817184522125332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007261) (lf 864776898818342940)))) (node (node (node (node (lf 548899) (lf 864785690750451752) (lf 548899) (lf 548899)) (node (lf 1351106279510409228) (lf 1103500666028621846) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 101553901283135817486237712) (lf 999881586956828694) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3178761)) (node (node (lf 80999653353768227677749252) (lf 810742499382820908) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716973740197) (lf 5534653800828964536328) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287332425) (lf 7969876235535350530084) (lf 53332287332425) (lf 53332287332425)) (lf 3227975)) (node (node (lf 14429708439) (lf 9150611983537613340730) (lf 14429708439) (lf 14429708439)) (node (lf 12953567416) (lf 8191147077034557440008) (lf 12953567416) (lf 12953567416)) (lf 15504023779) (lf 109960491499560)) (node (node (lf 2617548835) (lf 1117015860944175200) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 936831191234035732) (lf 13490512069) (lf 13490512069)) (lf 7584210993) (lf 123152416636939))) (node (node (node (lf 7158066364012550996100) (lf 1026919677798285352) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228259887) (lf 1103489671851704356) (lf 4228259887) (lf 4228259887)) (node (lf 1761491) (lf 7231979443291280621590) (lf 1761491) (lf 1761491)) (lf 3326223)) (node (node (lf 81605370723245044590002182) (lf 1035922479812231212) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16577454231) (lf 972852292208459784) (lf 16577454231) (lf 16577454231)) (node (lf 136904298930389) (lf 7305766428382346068006) (lf 136904298930389) (lf 136904298930389)) (lf 3424597)) (node (node (lf 5972860937) (lf 1035933474928508992) (lf 5972860937) (lf 5972860937)) (node (lf 1613893) (lf 738667307118788620) (lf 1613893) (lf 1613893)) (lf 15906676901) (lf 918828887084204043)) (node (node (lf 55528357437477) (lf 8456634474) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564270217) (lf 114354578259988) (lf 14564270217) (lf 14564270217)) (lf 2023603) (lf 136347495825419))) (node (node (node (lf 13221601413) (lf 954873077803057192) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 1103512761730449446) (lf 16040452263) (lf 16040452263)) (node (lf 1098999269653364932) (lf 792723697592205344) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3260711)) (node (node (lf 2214731785) (lf 9150503893848021368884) (lf 2214731785) (lf 2214731785)) (node (lf 12953526453) (lf 8191029983444245594120) (lf 12953526453) (lf 12953526453)) (node (lf 1810637) (lf 7305766438277950718008) (lf 1810637) (lf 1810637)) (lf 3359083)) (node (node (lf 18143888236565) (lf 1035937873914544200) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412634141899923931268) (lf 6789095450437302304780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 135805726941351) (lf 918839882200645639)) (node (node (lf 10847144907794593103878) (lf 1103496267042521096) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306155323595) (lf 972868784883023892) (lf 130306155323595) (lf 130306155323595)) (lf 16712130775) (lf 7896017197248293535772))) (node (node (node (lf 110510650499205) (lf 123153758814248) (lf 110510650499205) (lf 110510650499205)) (node (lf 105564995944592) (lf 1103490773108179006) (lf 105564995944592) (lf 105564995944592)) (node (lf 118211661586583) (lf 972886377069330464) (lf 118211661586583) (lf 118211661586583)) (lf 3424565)) (node (node (lf 1812127763) (lf 1008905281033994292) (lf 1812127763) (lf 1812127763)) (node (lf 855786745484361882) (lf 999873890375434248) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123160269340830) (lf 7674728344649111994430) (lf 123160269340830) (lf 123160269340830)) (lf 3187075)) (node (node (lf 4228112411) (lf 9150611997831264501844) (lf 4228112411) (lf 4228112411)) (node (lf 1035945575462789254) (lf 7453313345080875483148) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 15906480301) (lf 112157300195339)) (node (node (lf 1400875) (lf 134701314785300) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 936856480001851412) (lf 6376005711) (lf 6376005711)) (lf 1040505) (lf 7822338307344378200092)))) (node (node (node (node (lf 1204357) (lf 1026915279751708712) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 134702522892320) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724066449) (lf 6789149499130388987926) (lf 114912724066449) (lf 114912724066449)) (lf 3326217)) (node (node (lf 95118293082253) (lf 8486367059599694495788) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819308723) (lf 675614712372822024) (lf 12819308723) (lf 12819308723)) (node (lf 5973385289) (lf 6789194543922755797030) (lf 5973385289) (lf 5973385289)) (lf 3457353)) (node (node (lf 3825393685) (lf 7527172407557188288576) (lf 3825393685) (lf 3825393685)) (node (lf 1597507) (lf 7674674271766769500168) (lf 1597507) (lf 1597507)) (lf 1035953273856082082) (lf 123154362794024)) (node (node (lf 11208532131) (lf 1035953266137808996) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 747682203089190932) (lf 14564270279) (lf 14564270279)) (lf 974931) (lf 123153758814219))) (node (node (node (lf 2483101701) (lf 98964502642728) (lf 2483101701) (lf 2483101701)) (node (lf 7449468971) (lf 1103500666968145956) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 7674728322658879438870) (lf 46734814781461) (lf 46734814781461)) (lf 3162395)) (node (node (lf 1433745) (lf 1116987274044571692) (lf 1433745) (lf 1433745)) (node (lf 1107989974287270038) (lf 675614713043927048) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1117015867454570708) (lf 7969849217236121141290) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3359063)) (node (node (lf 5973155873) (lf 105561572900928) (lf 5973155873) (lf 5973155873)) (node (lf 55531042054213) (lf 828739301008375820) (lf 55531042054213) (lf 55531042054213)) (lf 61029808136231) (lf 94565516541963)) (node (node (lf 125905692565667) (lf 134699301371912) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291179273090748661770) (lf 747687700647411732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1108019663920054450) (lf 9329164400))) (node (node (node (lf 73735) (lf 954875276826345512) (lf 73735) (lf 73735)) (node (lf 62125695672361) (lf 1103489672657010736) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775720983) (lf 891803990382395424) (lf 52232775720983) (lf 52232775720983)) (lf 3457321)) (node (node (lf 5436088337) (lf 8412670159695316156468) (lf 5436088337) (lf 5436088337)) (node (lf 136352328261812) (lf 6789095448238279049224) (lf 136352328261812) (lf 136352328261812)) (node (lf 15101304989) (lf 7305793459875714990136) (lf 15101304989) (lf 15101304989)) (lf 3539307)) (node (node (lf 1279038238836817932) (lf 1117002667207360584) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 56630151028807) (lf 828739301008474124) (lf 56630151028807) (lf 56630151028807)) (lf 16711999689) (lf 105562176995392)) (node (node (lf 26940786663461) (lf 134699569807372) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510062301381) (lf 936845484885409812) (lf 121510062301381) (lf 121510062301381)) (lf 2023639) (lf 810733702350274588))) (node (node (node (lf 109960357789828) (lf 126450951569448) (lf 109960357789828) (lf 109960357789828)) (node (lf 12550840499) (lf 1103492972534120516) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571222) (lf 6789149506826970382372) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3359035)) (node (node (lf 12013756563) (lf 1035926877858742324) (lf 12013756563) (lf 12013756563)) (node (lf 106115691405487) (lf 7969732104954111623176) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332689952801) (lf 7969903271426765963326) (lf 53332689952801) (lf 53332689952801)) (lf 9060024331)) (node (node (lf 6375858207) (lf 116556689178708) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964805) (lf 7674701295563557027852) (lf 48933166964805) (lf 48933166964805)) (lf 69826572574827) (lf 112158642372619)) (node (node (lf 6862972516324592599178) (lf 134703328296980) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 936859778536783892) (lf 7449731147) (lf 7449731147)) (lf 991345) (lf 954848890426392604))))) (node (node (node (node (node (lf 286725) (lf 1008892085552283676) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 134700240994326) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 792716001010778134) (lf 62128917192783) (lf 62128917192783)) (lf 794689)) (node (node (lf 614411) (lf 8456634408) (lf 614411) (lf 614411)) (node (lf 12550824083) (lf 1103500669249847366) (lf 12550824083) (lf 12550824083)) (node (lf 48934106603593) (lf 7010591500505180471332) (lf 48934106603593) (lf 48934106603593)) (lf 3350935)) (node (node (lf 5704491029) (lf 98964503134260) (lf 5704491029) (lf 5704491029)) (node (lf 1581121) (lf 7674593206973476683784) (lf 1581121) (lf 1581121)) (lf 123709958095064) (lf 85770362912779)) (node (node (lf 14966579351) (lf 9150611998930776129622) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852101) (lf 738672804676943892) (lf 48933703852101) (lf 48933703852101)) (lf 1958118) (lf 1117009264881107028))) (node (node (node (lf 1597575) (lf 94566456066088) (lf 1597575) (lf 1597575)) (node (lf 1062946280693907620) (lf 134704670638112) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912656949392) (lf 7010555464011580047382) (lf 114912656949392) (lf 114912656949392)) (lf 3293453)) (node (node (lf 7526974222789667537028) (lf 954857687458938924) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16577454265) (lf 792708304429285384) (lf 16577454265) (lf 16577454265)) (node (lf 8120901705) (lf 7305739406784581795878) (lf 8120901705) (lf 8120901705)) (lf 3490125)) (node (node (lf 3825393673) (lf 954868682575216704) (lf 3825393673) (lf 3825393673)) (node (lf 13624713411) (lf 7969930263337716285448) (lf 13624713411) (lf 13624713411)) (lf 1603336999258325028) (lf 9329000488)) (node (node (lf 12013854883) (lf 125352782200932) (lf 12013854883) (lf 12013854883)) (node (lf 114912455598217) (lf 90162369658900) (lf 114912455598217) (lf 114912455598217)) (lf 1666396739890462770) (lf 125352782102539))) (node (node (node (lf 2483200005) (lf 1008911876090232872) (lf 2483200005) (lf 2483200005)) (node (lf 11879702695) (lf 1103483074916057126) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522401300) (lf 8191327228716233981974) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3178785)) (node (node (lf 1433759) (lf 9150449850652492824628) (lf 1433759) (lf 1433759)) (node (lf 4362543157) (lf 6789077433839769534472) (lf 4362543157) (lf 4362543157)) (node (lf 14967005339) (lf 7674674293757002055728) (lf 14967005339) (lf 14967005339)) (lf 3514795)) (node (node (lf 10404224882845061103626) (lf 954873080621727816) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 125908377182403) (lf 936825693675880460) (lf 125908377182403) (lf 125908377182403)) (lf 16040911047) (lf 963869282075574283)) (node (node (lf 1026919682161262724) (lf 1103475376321282056) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388921925) (lf 891802890870751252) (lf 44535388921925) (lf 44535388921925)) (lf 8523817079) (lf 918820090991149084))) (node (node (node (lf 1237127) (lf 116556688949288) (lf 1237127) (lf 1237127)) (node (lf 91882494649641645491191824) (lf 1103512762401538096) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 103367511432038939215151174) (lf 855785088431357984) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3506477)) (node (node (lf 11879456905) (lf 954862085505450036) (lf 11879456905) (lf 11879456905)) (node (lf 105015911276715) (lf 747672307484590088) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913153249393488019486) (lf 7674737348549831868472) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3359091)) (node (node (lf 14765236364) (lf 963886876006727764) (lf 14765236364) (lf 14765236364)) (node (lf 98531217821735768226848774) (lf 7010510422517748121612) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16644866248) (lf 1008916274136809479)) (node (node (lf 31338833174537) (lf 1103486371706159116) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886822541) (lf 936849882931986452) (lf 130305886822541) (lf 130305886822541)) (lf 16711884985) (lf 7822284264148849655836)))) (node (node (node (node (lf 548875) (lf 1116978477548830748) (lf 548875) (lf 548875)) (node (lf 1351106279510458404) (lf 1103489670912180246) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62128917192777) (lf 891795194289324054) (lf 62128917192777) (lf 62128917192777)) (lf 3252619)) (node (node (lf 1663115) (lf 8264952087519248678956) (lf 1663115) (lf 1663115)) (node (lf 11363446580124630417428) (lf 1103512764549021776) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 66526426882121) (lf 7305766427282834440228) (lf 66526426882121) (lf 66526426882121)) (lf 3227973)) (node (node (lf 5838725143) (lf 9150539925943575281722) (lf 5838725143) (lf 5838725143)) (node (lf 35737953509409) (lf 8781415865796572561416) (lf 35737953509409) (lf 35737953509409)) (lf 6913040483) (lf 102263909990440)) (node (node (lf 6510092321) (lf 1117010363788755030) (lf 6510092321) (lf 6510092321)) (node (lf 12101460473106039095304) (lf 855766396733407252) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 16040902830) (lf 1117010364392734806))) (node (node (node (lf 1335443) (lf 954862082686615592) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 1103478676735262756) (lf 1433647) (lf 1433647)) (node (lf 1745107) (lf 7305739397988488773654) (lf 1745107) (lf 1745107)) (lf 3244303)) (node (node (lf 385035) (lf 1026915280557473836) (lf 385035) (lf 385035)) (node (lf 12819259543) (lf 891787497707831304) (lf 12819259543) (lf 12819259543)) (node (lf 136904298930391) (lf 8191183122324250886182) (lf 136904298930391) (lf 136904298930391)) (lf 3342673)) (node (node (lf 3825475605) (lf 1008911878103760960) (lf 3825475605) (lf 3825475605)) (node (lf 14161600707) (lf 675616911396077580) (lf 14161600707) (lf 14161600707)) (lf 15369789605) (lf 8456044555)) (node (node (lf 8338730055520019054755) (lf 126452293828710) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335817) (lf 104457765650452) (lf 14564335817) (lf 14564335817)) (lf 2007219) (lf 136347495776267))) (node (node (node (lf 11074084997) (lf 1116998268757737512) (lf 11074084997) (lf 11074084997)) (node (lf 12819226795) (lf 1103496269055787046) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834406084) (lf 891797393312579610) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162407)) (node (node (lf 2214731789) (lf 900818889037381684) (lf 2214731789) (lf 2214731789)) (node (lf 4362543145) (lf 7453160220494521352200) (lf 4362543145) (lf 4362543145)) (node (lf 120960373571738) (lf 7969849220534656024624) (lf 120960373571738) (lf 120960373571738)) (lf 3457381)) (node (node (lf 12550660251) (lf 9150593976835685220424) (lf 12550660251) (lf 12550660251)) (node (lf 125908377182341) (lf 7010438364923710062604) (lf 125908377182341) (lf 125908377182341)) (lf 15503777959) (lf 98964502642699)) (node (node (lf 88859811084653856798556166) (lf 1103489669972656136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495239061920104460) (lf 828753594659684372) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 8523800663) (lf 8412490002516081475612))) (node (node (node (lf 2751602697) (lf 1026943867054456872) (lf 2751602697) (lf 2751602697)) (node (lf 105564995961004) (lf 1103500668310323256) (lf 105564995961004) (lf 105564995961004)) (node (lf 119311441649815) (lf 882809985133166624) (lf 119311441649815) (lf 119311441649815)) (lf 3309873)) (node (node (lf 1204243) (lf 8412724202890844700724) (lf 1204243) (lf 1204243)) (node (lf 104466155454634) (lf 891787497707929608) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101321375) (lf 8781587028970692018232) (lf 15101321375) (lf 15101321375)) (lf 3408249)) (node (node (lf 4228128799) (lf 1008922872280514644) (lf 4228128799) (lf 4228128799)) (node (lf 963880284776317062) (lf 7010591487311040937996) (lf 963880284776317062) (lf 963880284776317062)) (lf 1630361895557480490) (lf 963882479503720524)) (node (node (lf 31339370061833) (lf 134700240912404) (lf 31339370061833) (lf 31339370061833)) (node (lf 8707854109071898083468) (lf 936853181466918932) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941725) (lf 7896107269240841109532)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857684640038952) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 134701180551200) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298487312) (lf 6493992586751244533782) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3211529)) (node (node (lf 81000833945388945089052676) (lf 7822284272944942678060) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134152768102578) (lf 5682227753418909384712) (lf 134152768102578) (lf 134152768102578)) (node (lf 66526963769429) (lf 7969885242734605287460) (lf 66526963769429) (lf 66526963769429)) (lf 3260743)) (node (node (lf 963857191810515078) (lf 1116994970223247418) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953567408) (lf 7010591485112017682440) (lf 12953567408) (lf 12953567408)) (lf 15369789635) (lf 112155286634507)) (node (node (lf 2886000675) (lf 123153758945376) (lf 2886000675) (lf 2886000675)) (node (lf 110514274869385) (lf 972859988789870612) (lf 110514274869385) (lf 110514274869385)) (lf 62129856716849) (lf 123152819290123))) (node (node (node (lf 1089541) (lf 1035926877187244072) (lf 1089541) (lf 1089541)) (node (lf 7449485359) (lf 1103490771363348516) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 7305766419586253045782) (lf 14430134467) (lf 14430134467)) (lf 3227927)) (node (node (lf 1187979) (lf 1116987273641803820) (lf 1187979) (lf 1187979)) (node (lf 16577257623) (lf 999873890375335944) (lf 16577257623) (lf 16577257623)) (node (lf 136903762026697) (lf 7674701309857208188966) (lf 136903762026697) (lf 136903762026697)) (lf 3473749)) (node (node (lf 5973155861) (lf 1035933475868033088) (lf 5973155861) (lf 5973155861)) (node (lf 55531042021443) (lf 747674506507747340) (lf 55531042021443) (lf 55531042021443)) (lf 15369543845) (lf 1008900883591462956)) (node (node (lf 55528894308389) (lf 136347898544234) (lf 55528894308389) (lf 55528894308389)) (node (lf 7969930299079227113608) (lf 118753161642004) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1859795) (lf 136348770959472))) (node (node (node (lf 13221798021) (lf 1026930672914726952) (lf 13221798021) (lf 13221798021)) (node (lf 16040583343) (lf 1103478677137915946) (lf 16040583343) (lf 16040583343)) (node (lf 1098999269854716100) (lf 972867685371379744) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3309863)) (node (node (lf 3288473609) (lf 918833288486420532) (lf 3288473609) (lf 3288473609)) (node (lf 16711622837) (lf 8781325793804024987656) (lf 16711622837) (lf 16711622837)) (node (lf 1810589) (lf 7674701319752812838968) (lf 1810589) (lf 1810589)) (lf 3441003)) (node (node (lf 18143888236557) (lf 109959619362888) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670170696942895236) (lf 7305604284502109274124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9076870067985174806694) (lf 1026926277485690944)) (node (node (lf 15503515811) (lf 1103500665089097736) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082829) (lf 936842186350477332) (lf 114912724082829) (lf 114912724082829)) (lf 2040055) (lf 8412526031313100505116))) (node (node (node (lf 79174032212100) (lf 125351842578472) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466419) (lf 1103496270666399806) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 972891874627551264) (lf 122609976533143) (lf 122609976533143)) (lf 3473717)) (node (node (lf 10403111059) (lf 1026919678603984948) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 6125057697579801018376) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 7969876249829001691198) (lf 1843297) (lf 1843297)) (lf 3219847)) (node (node (lf 6375596059) (lf 1026937271729553492) (lf 6375596059) (lf 6375596059)) (node (lf 1035945575395639430) (lf 7674674273965792755724) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 130307430383788) (lf 112159246647372)) (node (node (lf 58827831877675) (lf 134701985955860) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 972885277557686292) (lf 7449747535) (lf 7449747535)) (lf 1040497) (lf 8412670146501176623132)))) (node (node (node (node (lf 1335429) (lf 1035922479140667432) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 134702925594656) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556881) (lf 7010510428015306260502) (lf 123709085556881) (lf 123709085556881)) (lf 3178765)) (node (node (lf 112710479126669) (lf 864785694911365164) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416606375) (lf 693629111150739464) (lf 12416606375) (lf 12416606375)) (node (lf 8120901717) (lf 7969786164642314584102) (lf 8120901717) (lf 8120901717)) (lf 3195211)) (node (node (lf 5972877333) (lf 8265042170506912530496) (lf 5972877333) (lf 5972877333)) (node (lf 4765294659) (lf 8191183105831576469512) (lf 4765294659) (lf 4765294659)) (lf 1876069) (lf 123154631229480)) (node (node (lf 11476967587) (lf 1035953267077333092) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125705) (lf 828746997589819412) (lf 119310502125705) (lf 119310502125705)) (lf 974899) (lf 125351439925259))) (node (node (node (lf 4630585349) (lf 864793387331960872) (lf 4630585349) (lf 4630585349)) (node (lf 4228243495) (lf 1103503965503078436) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 7674737329858134196246) (lf 48933972254741) (lf 48933972254741)) (lf 3195163)) (node (node (lf 1302667) (lf 7379535397975390371892) (lf 1302667) (lf 1302667)) (node (lf 1107986675349635222) (lf 6051207670890045292552) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1117012018962530504) (lf 8781587021274110623786) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3162463)) (node (node (lf 5973155849) (lf 1116998269160849472) (lf 5973155849) (lf 5973155849)) (node (lf 55531042086981) (lf 855760899175251980) (lf 55531042086981) (lf 55531042086981)) (lf 16040911075) (lf 94566456066059)) (node (node (lf 125905692565637) (lf 1103464381204840456) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175328513094859710474) (lf 792723697592205332) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 2040053) (lf 136348502573176))) (node (node (node (lf 188423) (lf 1026932871938015272) (lf 188423) (lf 188423)) (node (lf 62126769446957) (lf 1103490772168654896) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106488855) (lf 972868784883023904) (lf 48934106488855) (lf 48934106488855)) (lf 3260715)) (node (node (lf 5436219409) (lf 8486457135990288580660) (lf 5436219409) (lf 5436219409)) (node (lf 1531963) (lf 7010456377123196321800) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 7453367412465659838520) (lf 14832804045) (lf 14832804045)) (lf 3260783)) (node (node (lf 10537353356) (lf 1117004865827897420) (lf 10537353356) (lf 10537353356)) (node (lf 56630687899719) (lf 891789696731185164) (lf 56630687899719) (lf 56630687899719)) (lf 16711983305) (lf 105561572507659)) (node (node (lf 31338833174565) (lf 1103464381473275916) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323589) (lf 972874282441244692) (lf 130306155323589) (lf 130306155323589)) (lf 2039929) (lf 9150395794262824747036))) (node (node (node (lf 109960827576454) (lf 126451354222632) (lf 109960827576454) (lf 109960827576454)) (node (lf 1532083) (lf 1103496271069052996) (lf 1532083) (lf 1532083)) (node (lf 9076770979996205891734) (lf 7969741127546529169444) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3473723)) (node (node (lf 14161240211) (lf 1035926878798266420) (lf 14161240211) (lf 14161240211)) (node (lf 106115691405471) (lf 6494001586253917896712) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332287299617) (lf 7969930293024530235454) (lf 53332287299617) (lf 53332287299617)) (lf 123154362793995)) (node (node (lf 10671579287) (lf 1117009264277127252) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 7969849200743446724620) (lf 40136939708425) (lf 40136939708425)) (lf 69826572574823) (lf 1008922873824018516)) (node (node (lf 783720904639398026) (lf 134703462531092) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 972891874627551252) (lf 6375989319) (lf 6375989319)) (lf 991329) (lf 9150539909450900865052))))) (node (node (node (node (node (lf 548869) (lf 1008892085954936860) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 1103472078725873686) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 828744798566613014) (lf 53331750395977) (lf 53331750395977)) (lf 3187075)) (node (node (lf 1155211) (lf 136347898544168) (lf 1155211) (lf 1155211)) (node (lf 1482805) (lf 1103512763877933126) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 7231952429390097743908) (lf 66526426882133) (lf 66526426882133)) (lf 3547567)) (node (node (lf 5704687637) (lf 1116991672091082804) (lf 5704687637) (lf 5704687637)) (node (lf 35738356228145) (lf 7969741112153366380552) (lf 35738356228145) (lf 35738356228145)) (lf 123709958095056) (lf 94560953106443)) (node (node (lf 14966841503) (lf 1035945570495938646) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 747680004065902612) (lf 44535120437257) (lf 44535120437257)) (lf 16040902830) (lf 116556688949259))) (node (node (node (lf 1204363) (lf 864790088797028392) (lf 1204363) (lf 1204363)) (node (lf 1062946280693907596) (lf 134705073340448) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123159329702032) (lf 7969786155846221561878) (lf 123159329702032) (lf 123159329702032)) (lf 3326221)) (node (node (lf 7527046280383705464964) (lf 8412679162496524402732) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416508055) (lf 828737101985120264) (lf 12416508055) (lf 12416508055)) (node (lf 123709622509781) (lf 7453313359374526644262) (lf 123709622509781) (lf 123709622509781)) (lf 3178833)) (node (node (lf 5972877321) (lf 963875880890449984) (lf 5972877321) (lf 5972877321)) (node (lf 14161584323) (lf 8191291192222633558024) (lf 14161584323) (lf 14161584323)) (lf 195719848296484) (lf 9329049640)) (node (node (lf 15235080355) (lf 1117018060370149476) (lf 15235080355) (lf 15235080355)) (node (lf 14564270277) (lf 91262015504404) (lf 14564270277) (lf 14564270277)) (lf 2023669) (lf 126451354222603))) (node (node (node (lf 4630683653) (lf 1026926274868150312) (lf 4630683653) (lf 4630683653)) (node (lf 12819243183) (lf 1103489671985922086) (lf 12819243183) (lf 12819243183)) (node (lf 121510599237843) (lf 738675003700281370) (lf 121510599237843) (lf 121510599237843)) (lf 3211553)) (node (node (lf 783713206245867654) (lf 864790092957876276) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 3825639465) (lf 7010438362724686807048) (lf 3825639465) (lf 3825639465)) (node (lf 14966939803) (lf 7231979457584931782704) (lf 14966939803) (lf 14966939803)) (lf 3375461)) (node (node (lf 102815008792731) (lf 963880278936961096) (lf 102815008792731) (lf 102815008792731)) (node (lf 117111747322053) (lf 972854491231715340) (lf 117111747322053) (lf 117111747322053)) (lf 16040911015) (lf 1008905281637974068)) (node (node (lf 1026919682631049348) (lf 1103478674856214536) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535388921869) (lf 936838887815544852) (lf 44535388921869) (lf 44535388921869)) (lf 8121147495) (lf 1008892084880736284))) (node (node (node (lf 1368199) (lf 1008923970718318632) (lf 1368199) (lf 1368199)) (node (lf 91882494649641645491159056) (lf 1103489673193881656) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311441748119) (lf 882806686598234144) (lf 119311441748119) (lf 119311441748119)) (lf 3522861)) (node (node (lf 14026940553) (lf 963869283820683316) (lf 14026940553) (lf 14026940553)) (node (lf 105015911276699) (lf 792708304429383688) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913288357932668928030) (lf 8781541992974418231352) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3506547)) (node (node (lf 1302559) (lf 9150548947436481200212) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 7453232280287582666764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 61030076604459) (lf 1008916276754251848)) (node (node (lf 31339370061861) (lf 1103490769752735756) (lf 31339370061861) (lf 31339370061861)) (node (lf 8707854109071898132676) (lf 999900278654697492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1121531563521802424) (lf 864776897476165660)))) (node (node (node (node (lf 286739) (lf 85770363600924) (lf 286739) (lf 286739)) (node (lf 1351106279510458380) (lf 1103490770423824406) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62127843385361) (lf 936831191234117654) (lf 62127843385361) (lf 62127843385361)) (lf 3318163)) (node (node (lf 1155085) (lf 810742498443296812) (lf 1155085) (lf 1155085)) (node (lf 1387137825643986964) (lf 1103512765085892696) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973401673) (lf 7674701308757696561188) (lf 5973401673) (lf 5973401673)) (lf 3162439)) (node (node (lf 10256777031044682629126) (lf 1008908578629353530) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691389105) (lf 6789194527430081380360) (lf 106115691389105) (lf 106115691389105)) (lf 7181475939) (lf 105562176487464)) (node (node (lf 87046201075363972919820304) (lf 1026943867859796064) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 114912455614661) (lf 882787994900283412) (lf 114912455614661) (lf 114912455614661)) (lf 16040902830) (lf 117656804900950))) (node (node (node (lf 1597587) (lf 963869282075574312) (lf 1597587) (lf 1597587)) (node (lf 3288719403) (lf 1103483074781839396) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 7674674279463350894614) (lf 14295916739) (lf 14295916739)) (lf 3260687)) (node (node (lf 647199) (lf 9150611975841031946284) (lf 647199) (lf 647199)) (node (lf 12013854871) (lf 909801896485748744) (lf 12013854871) (lf 12013854871)) (node (lf 136903762043081) (lf 8781478932684030279718) (lf 136903762043081) (lf 136903762043081)) (lf 3375445)) (node (node (lf 5972959253) (lf 1026926275673751616) (lf 5972959253) (lf 5972959253)) (node (lf 15235342531) (lf 693631310173995020) (lf 15235342531) (lf 15235342531)) (lf 130307497681061) (lf 9329164328)) (node (node (lf 1351717) (lf 1117019159881777254) (lf 1351717) (lf 1351717)) (node (lf 119311039013001) (lf 107756703186964) (lf 119311039013001) (lf 119311039013001)) (lf 2023651) (lf 8456585227))) (node (node (node (lf 13221568645) (lf 105561572507688) (lf 13221568645) (lf 13221568645)) (node (lf 16040452267) (lf 1103500667102363686) (lf 16040452267) (lf 16040452267)) (node (lf 1098999269854716114) (lf 6789149501329412243482) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3211559)) (node (node (lf 3288473613) (lf 900818889976905780) (lf 3288473613) (lf 3288473613)) (node (lf 8120705081) (lf 7674521149379438624776) (lf 8120705081) (lf 8120705081)) (node (lf 1843421) (lf 8781623053369664536624) (lf 1843421) (lf 1843421)) (lf 3506533)) (node (node (lf 6862900449933387776138) (lf 1008916276150272072) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8412670172896167502018) (lf 6051225687487578062860) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 131407143526567) (lf 954865381221548043)) (node (node (lf 10847144904496058220550) (lf 1103490769484300296) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1495237412451287052) (lf 855775192826560532) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 7986798679) (lf 7084360458003596869660))) (node (node (node (lf 4899282953) (lf 123152819290152) (lf 4899282953) (lf 4899282953)) (node (lf 97318457409680) (lf 1103503966845255736) (lf 97318457409680) (lf 97318457409680)) (node (lf 135804250415255) (lf 972881979022753824) (lf 135804250415255) (lf 135804250415255)) (lf 3375413)) (node (node (lf 1812111379) (lf 1008905280094470196) (lf 1812111379) (lf 1812111379)) (node (lf 104466155454618) (lf 936823494652723208) (lf 104466155454618) (lf 104466155454618)) (node (lf 123710025162911) (lf 8191327247407931654200) (lf 123710025162911) (lf 123710025162911)) (lf 3449251)) (node (node (lf 6375612447) (lf 9150593983432754987092) (lf 6375612447) (lf 6375612447)) (node (lf 1035937878814244998) (lf 7231952416195958210572) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15906676941) (lf 1026932874287022156)) (node (node (lf 10920724715757726105608) (lf 16441933844) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5436465227) (lf 972881979022753812) (lf 5436465227) (lf 5436465227)) (lf 16376496348) (lf 9150485866255372320796)))) (node (node (node (node (lf 1106053) (lf 963864884028997672) (lf 1106053) (lf 1106053)) (node (lf 97318390292621) (lf 134701314785312) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298454544) (lf 7010501420816051503126) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3227913)) (node (node (lf 81000834017446539126980612) (lf 7896071249239915102252) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134152566751396) (lf 630578716770140168) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510288981) (lf 7969930278730879074340) (lf 6510288981) (lf 6510288981)) (lf 3293511)) (node (node (lf 2214780949) (lf 102263038017594) (lf 2214780949) (lf 2214780949)) (node (lf 106115624272048) (lf 7231952413996934955016) (lf 106115624272048) (lf 106115624272048)) (lf 15369789603) (lf 116557292929064)) (node (node (lf 3422871587) (lf 1117015861346893920) (lf 3422871587) (lf 3422871587)) (node (lf 119311039013063) (lf 999881586956746772) (lf 119311039013063) (lf 119311039013063)) (lf 7583965233) (lf 1117015861950873696))) (node (node (node (lf 872488965) (lf 98963563118632) (lf 872488965) (lf 872488965)) (node (lf 3154468903) (lf 1103492970386636836) (lf 3154468903) (lf 3154468903)) (node (lf 1728707) (lf 7674701301061115166742) (lf 1728707) (lf 1728707)) (lf 3277079)) (node (node (lf 1187975) (lf 1116987273641852972) (lf 1187975) (lf 1187975)) (node (lf 855785096216887446) (lf 1071931485487005704) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 136904298930377) (lf 7969849215037097885734) (lf 136904298930377) (lf 136904298930377)) (lf 3490133)) (node (node (lf 3825475593) (lf 105560633327680) (lf 3825475593) (lf 3825475593)) (node (lf 46734412161093) (lf 765688905285664780) (lf 46734412161093) (lf 46734412161093)) (lf 9003074083391570215076) (lf 1026915279751708683)) (node (node (lf 55528894341157) (lf 136347898544240) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 122052099178516) (lf 1663051) (lf 1663051)) (lf 1859763) (lf 9060728944))) (node (node (node (lf 882795696314450053) (lf 109958679560232) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1450033) (lf 1103483075587145776) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 792724797103849504) (lf 1761367) (lf 1761367)) (lf 3326247)) (node (node (lf 5435957257) (lf 7896161325630509187124) (lf 5435957257) (lf 5435957257)) (node (lf 16711688377) (lf 693629111553441800) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 7969849224932702535736) (lf 15101305045) (lf 15101305045)) (lf 3457387)) (node (node (lf 15944730714125) (lf 1117002666804641864) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172895966150788) (lf 738667307118886924) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16711999717) (lf 105562176880704)) (node (node (lf 15503581351) (lf 1103503963624030216) (lf 15503581351) (lf 15503581351)) (node (lf 130305886871749) (lf 828759092217905172) (lf 130305886871749) (lf 130305886871749)) (lf 16577781975) (lf 8486313007608072929308))) (node (node (node (lf 900799099506311300) (lf 1117018059967332392) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3959857203) (lf 1103500668712976446) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 999917870841004064) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3506485)) (node (node (lf 12013723795) (lf 9150611980239078457396) (lf 12013723795) (lf 12013723795)) (node (lf 11732417495893935505438) (lf 6493992579054663139336) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690018385) (lf 7674737351848366751806) (lf 53332690018385) (lf 53332690018385)) (lf 3416479)) (node (node (lf 4228112407) (lf 1117009263874359380) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 7231979437793722482700) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 112157702848523)) (node (node (lf 90068884532267569981440010) (lf 134702522892308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 936857579513495572) (lf 5302214727) (lf 5302214727)) (lf 1040481) (lf 8486457122796149047324)))) (node (node (node (node (lf 1597573) (lf 94565113888808) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 134703328296992) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085524113) (lf 7305658333195195957270) (lf 123709085524113) (lf 123709085524113)) (lf 3195149)) (node (node (lf 112711552868493) (lf 8412670155297269645356) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416606359) (lf 74768938336264) (lf 12416606359) (lf 12416606359)) (node (lf 66526963769417) (lf 8191147093527231856678) (lf 66526963769417) (lf 66526963769417)) (lf 3244363)) (node (node (lf 2214780937) (lf 900825486107148352) (lf 2214780937) (lf 2214780937)) (node (lf 5033730115) (lf 8781478916191355863048) (lf 5033730115) (lf 5033730115)) (lf 195719848542276) (lf 125351036780555)) (node (node (lf 12013838499) (lf 125351842627684) (lf 12013838499) (lf 12013838499)) (node (lf 13490512009) (lf 891797393312530452) (lf 13490512009) (lf 13490512009)) (lf 811091) (lf 125353386180708))) (node (node (node (lf 1409392645) (lf 102262098051112) (lf 1409392645) (lf 1409392645)) (node (lf 7449468967) (lf 1103512761596231716) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522516036) (lf 7969885235038023893014) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3277083)) (node (node (lf 1433739) (lf 8265006135112823734324) (lf 1433739) (lf 1433739)) (node (lf 1107989974287171734) (lf 6124994647185017716744) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1117015867454570696) (lf 7010591507102250238000) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3277151)) (node (node (lf 10330573028833030750228) (lf 8265096218100487585864) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 55531042021381) (lf 882782497342128140) (lf 55531042021381) (lf 55531042021381)) (lf 15504007367) (lf 954862086109429812)) (node (node (lf 810742502000967812) (lf 134699301470216) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12175328513094792527882) (lf 828752495148040212) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2007269) (lf 136347898544139))) (node (node (node (lf 319495) (lf 1008922871206674472) (lf 319495) (lf 319495)) (node (lf 62126769446953) (lf 1103492971191943216) (lf 62126769446953) (lf 62126769446953)) (node (lf 47834326425623) (lf 1071950177184858144) (lf 47834326425623) (lf 47834326425623)) (lf 3375405)) (node (node (lf 9731940489) (lf 954862084163272756) (lf 9731940489) (lf 9731940489)) (node (lf 34638576050203) (lf 7305604282303086018568) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803997) (lf 7674728341350577111096) (lf 14832803997) (lf 14832803997)) (lf 3285391)) (node (node (lf 14765236378) (lf 112158642667596) (lf 14765236378) (lf 14765236378)) (node (lf 98530627489893313900199942) (lf 7010501415318493364236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16644882660) (lf 954873081225707592)) (node (node (lf 22542605918217) (lf 1103473177566429196) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 855785088431357972) (lf 114912724033677) (lf 114912724033677)) (lf 1693419988264353848) (lf 810733703289798684))) (node (node (node (lf 106507) (lf 7517061160) (lf 106507) (lf 106507)) (node (lf 1466531) (lf 1103500669115629636) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061472918) (lf 7969759141945038684196) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3506491)) (node (node (lf 945853788618670227) (lf 98963563561012) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12953575599) (lf 6789149491433807593480) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212121) (lf 8781623061066245931070) (lf 123710025212121) (lf 123710025212121)) (lf 837755296490422283)) (node (node (lf 12819095707) (lf 8412724221582542372950) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 8191210129628363997196) (lf 48933703852103) (lf 48933703852103)) (lf 69826438324327) (lf 1026937272333533268)) (node (node (lf 837765199746654346) (lf 134704133701652) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449731143) (lf 999913472794427412) (lf 7449731143) (lf 7449731143)) (lf 991297) (lf 954848891365916700))))))
set_option maxRecDepth 524288 in
private def p21567 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c6c5419f833e06fa6dec2550b1936be30b80709b5b0c741b04da187c2029a6cec6a70821364e29a83549b23038c1ef80a69b1f098c194c60304c10c9e19483270b75361e0ba86869b0b0f942f74221844217ba6c0c39f0c5d35fe236839b06e535763288d48857f17942b142b7856e16cc15f46f983a21bd66af83608de701fc6d746ef80be3612306c05f0c191956066865486df01a41b7460787ee368223dc0610c0d11e623c847a8dd3035c6c946e787e635fa372c2331b010efe04283be8dc701846ae46e180d236b236fc0691b391b5e1f88d8e8d9701fc6c8407180b601c20e5c05f0395025e03f8096828702040a14145810205121b1c06106c50d860308360812701fc04943bb810a0eea1afc06106bd0d9e030836686cb01841b241cf80be073a0e9c05f03a5073602f81cc83a3017c0e8410f80ba043a1dcc08507710ef604283bc812b01fc04a409980fe02620fbc08303ed1b1637786ca802b1ba400a46878de6361a33cc6870cf1199e34386668c731a1c31c46b78d8a1ada352c6c50d49190e36286428da71b8c36b46a38dc61a8a34dc6e30d351b3637186cc8c171be430546c38df21b4a342c6850d851ab634286ac8d831b0437046bf8dbe1afa324c6df0c91182637a86088d171bd434545a58dce1692305c6e50b49005630580148c13182400a4dbb85be05cc11c82f69a93017c6a44d29811634a2695c08b1a55029e04380a6852f170c14b43c1811a0f020ecc06703b1080e045820283f7022c0fd41fd811607f2100c08b0401113e2e0844e80fb018c03e40a5810e0292054c0870151045603281148a6f16fc29b44558b821152228c5c108a111362e0844c88a71704229407980c601e214ac5c305290a662e182988bcf16f42f3414f8112053a1b8c06906e10dce03483729b730cac1b64d1581ce34526dbc6750cc71b8c331437580d20dd2341c6c10d0518ee379863a9b6b07fc0e94db380fe033c10580410125369e0338da69b630da423e4d078116341a2c7c24f0b1d18be031804d00f102ce31780b280eb012c03180749a4701346914daf8c9a025a6d6c39f00f136ae12482709b5316542094da78a8e07626d2c0e102c9368e34786129b43016c04286111b19367e1e18424877f0c841df4d9d81d2031a6a4c2371a91366e348869d8dea1a726ccc08b0486031a314c05b016618a4379861300e200146c24d9781c2365243ec87d10fe15fc4424d9580ce09140634d93870e10426c8c037012d36361f7805b064236326c7c05b1b1b0e041b0462d8c5a02ca6c5c6a7082518b6316861700e118ce31980b29b1302e4062826e877f159c1df4d0d89f634326c3c629016536160ff81cc9b0714e42c74d818616099a6bfc4fb082d1a0636f86809afb02e406282709aa300540598d510c1135ee032818508d60452346c6e90d1935e60ce82268d331a1434c4d77861e09c23f8c5f30fe1193632680b29aeb014410d8d73833a06fa315c62b0165343605984171a1a18a26b8c5f3134935be30b86209adb0a9c18948df8d5a1a1431340a3810e038410e80a28c1f183c35647f985420c523ecc7f911be04143ec47f98206041c3fc49b38cea196e371865a8ca7194c0c748ff8bea23fa37bc9b3136918c631880b28d631bdc3584d6b84ee0a2a170c27705c126ce2fd89b29ad309dc14445878a8e161a6b3c04d1a41359603180e7076201f26aec1950a76074a328c6e90ca1185e37486168c6b01740598635021d19ee37c867a8c3f1bd430f4d538a4216946a986c681470144051460d816618b4306865103a1356e02f8d5c8cab05a40aa80b3012a193631486f30c39184634c860f8166184431946078c9a1954303860f0c261a5c6ad4d638c5a02ca6adcd5b00e1358605983610c5a1a4e37486929abf195436086969abb06540e64d15809a345231ac6350dd218b2336c60f0cd9356e00383608c7f1b7c31f497f836a25fa6acc05f1a8f351c0594d559aaa19326abc6f30c9918f637a863c8d1f1bcc3474d518dea18aa6a3cd510c61194e0598d470c8901d606f80748c6f18dc36f86529aab1bcc3094d538df21b920e3c08b038d35460e58d4f8c1e19526a6c0e104dd07fe32a80b30c1e18c20e3c24d03fd07060e0801d038d352e1d4807a9a9306540e54d478de618a203dc06300f535160338251033607626a1c01f006206fa6a0cd3f1a8101de02780769a8322ec2fa88b69a7f17cc2fd88b89a5f34bc33d41a7834a069c2dd4d3d813a0fb269dc6ed0ce31bdc3384d398b8609e414a4d378baa16f416b85e69a6b06840194d3384be22b2698c5bd085612a42274d2f8df219ba359c6ef0d6534b626d81608d771be435d46738dde19ca28dc02d005e146a695c24d03f534a612581fc87cf13742b7834b07cd349e2428429087d349600d802f06a1067e0cf819d05e103fe23a847101fd348e03180e500e9348603183b300f50dbe1b78d1f8a7e15242dd41a1833e06842dd44798bae11e468ec06906dd0db6034836c9a37179426043e989b20fa268cc06300e91af637986bc9a2f13641f64d1580c60ec403c4d138ae617ba688c063075601e2687c4110d1e343637986a69a1709242c6447f88fe16c423c43a580d20e3c191836e80ef018c07383a500ed342627085ee9a0f093c0ff46c98dee1b2220fc41f018d341621784310065) (ReplayFast.packedGroup 6 0x7b41388c9e8817030c05b806303ca07841388b12868f34dc5918017004617543af840b068e15740e28c15170d102e3a3848b092e1d0c593873e868f100c0348063076a15743c8879f08161dbc1a384970efd30560da80b7018609c4032806318ba2bdc0938c1498bb019403181e3157a048c5714c4583b6077c588475f891e2c9c3af4c1380ca018c60c8afb023e315238bc71b0e2e122c5938718970f1d8c3b3c06700ca018c5838c21023e31723b1c06700ca018c3b18abf02662e1a3b1c06700c6049c08e8aa2891f123c3c484a10ec5123e245848f0ecd2c9e0348065085611f23afc75f0936125c3b3475f8efa12843af47178e36125c38b4b2396462c9c060c0c109e6019403485d3086611f2591cb27182601946228cef1646047c63b4c13964e33bc7408b2300ca04e46094e81964e33bc0938b2380d201940318b2915a611745914cef80ca2c9c034847f1dd1310e2ea85e6986303046214129818201940948e8119de049c6218c3099df3a040608c4319dd3a0609480c100ca049409e8c4518873a042794129818201940318e8109e62ca458e812915a52c9e5938c42980f04c46038eed1ddf2a9c0908a9a9ddb0194031812d1dd7045c5624c0780ca04c40318abb153e046c5744131826204dc08f812b171504c60988bab024a2e0a098c1190262301a087c1d30c6e043a76ccacf022e2ac2621c5e5016e109c76c4bb78232047c5db4b27818212bc2798b268e1f1c6c0c6870e964f019403185e5075a33ac6218125164d3ba63c785f70f113b9e26a814b02bd1d463b3818d0ea13b9608f812b17253b8e26a85ee9dc3041c6b586770d6e3a5276fce8f1ad53b762b981c29903078c0ef8c809db7019c032827905793b6603280631db230bc58d811f18d53b6603280631db22b3c0908aee9db304dc0928c0e9daf02dc2134ed5876601f217bc16d05ed3b4e11886ee88f711ec0e64ed182fa3b3e23681149d9b13540b24ecb863a0dec1af4ec983263b1e11f81cc81630d8405881cc9b5f10446d786aa9d7b012c75e4d4b809e352a762c68d0d3d3b0e077815702853b060b880f3021d3afe11b81d29d7b037c03c4ebb859a0b1441c4eb986620f0275bc11505811fd675b8103020e1fd275bc7d5020a236a75ac065022a009c0634eb380ce076401480c69d63176c2dd4eaf86763ab6287851e9d27166c2ce8e929d57136c2834ea98bb611da3d4c50f0a421ea43684df59bea01c2753c1051d293a960d985269d4714a42ba4ea1895a3a0274fc4190a153a7635b843e8b4b1adc2d24b9d97562e740aa8b3a8f7717ec2f987ba9d371484366c6cd0ce934b604380891a5936c62eb8db09ccb135c7324e99974a055459946f188821adc37885de9d2f0e6468e4e95885212242204e9388823a461458e8f8cf21ae2746c53d0b753a2e70b82289d131b4c33e4e878a1e1482742c0bf016a09ba741c5ed02c13a062e985e69cff092c0d181d89cf7091473d485390c2216c19c8852835706a40d585ba9cfb020c11786309cf7066c0ec4deb864637aa73cc3fb064214ec1b34e778a760d9273ac08507f21a1a27cc4f909fa2c9a739c4f709d139c60bf82e9029d39be26c83d70bdd39b6265844b0a061302735cbe5070e2f82734c24304dd24f62fd85f312b124e6733893d0bea17e449c493d936e180c49e4e678bf617cc2ff893a9cbf019472f4e65894e38f2292c50f0a49398e1e383c5167d39865a381271659397e034847e9c330fc41c08e1906c9397631f86230129396e045824d018d396602a80329caf17642dd42678b2a099a72ac46906e509ce2ea82d50bcd09b613980bb04d9394e17c827d05d9394627080a102c9393e28685209aa714346a94e4d89ae1132725c433099539262598e4686b30cac68e434f869e007c1ac47a98cf20a223d3c7a90bea1e9a723c4d1085a113a722c6b10d92147c2cf843e9c8710b42294e418696114a240c5db090138fe1a484549c7b10ac2274e3b869614da71ccd2f1ad538de2bd856a9c6b09341814e338d161aa228ac5170a2a00ca718c42d099138be20185069c5b04240ad4e2b8cce0842171c27705c538a60ce81fc9c4f021403f8e269c4b02140418e249c4f102c1e64e258a1e15b2711c05f0d2e1a4c6a78d6300160732710c01b037d0e46191839106d9387e02980a49c3b187c3484e1b86c238666d1807085ef08cc18582f69c2f170c2df81c49c2b033c1e48043012d384e26d81649c2305f407a814e9c1f15cc1f54e0d8176162a705c0e51a23013c6884e098866133c27584c89c0f0c8c23a836c9c0b034402183cb012d03f60a780fd0991380e0728df2875f0ebc03e4e01875a0afa6ffc03b00e137f626e85c10bdd37ee26f85ee9bf30cbc19685ba9bef1a641af4df59aaa07326f9c3b100f937c61cb83729b43087c6d04def9aaa072a6e8cdd1039d37b607482709bd70e4c68e4de987e61a1a6f3c24704dd379600d8d189ab308dc0ca80831ab1378e124826e9bc303a42124ddf848e35da178c27d05e10bf617e80c69bbb0a540e24ddb830e374a6ecc4fd0821375e18e835e9bab115c08a42b385660ab42dd4dd384aa031a6e8cd5f06c9373e1e580949b9b039c68c4dcb806207126e4c2930389371e29a8dc58bca15926e1c5390ac5370634386330c261a64038800706bd36fe2de85ee9b17)) (q (ReplayFast.packedGroup 6 0x28842f7445f964e0d6e1ad838707b6117a011c48106b600f41c383db032e00441bb80c3016e01a4032805900462b5c616846302f210946718c69078615cc1f083f901a607f45b88cb9046e1bcc104826f1985120616c835b070e0f6c1bb85e508be066605b8198881f082c04b43db86fa0d6e0cb8065171e047c5d7419785b2102c2f2837706b600440cb80b700ca0f6c2078381084a2e4c230878e881f0f6c1ad8063032e00440328a9b08c21db41bb80b700c610943c5840915610f6e00b8377004a0d6c16c835108920044271806900ca12021adc011032e0b64205840f0dd61bf423084f507fa0ddc03185e506b62ac455783df15222a7c06683db0f621e345518e650f3e2a821adc2d9081617940088197081e1bac37e846102f213641fe83770e1e019c591835b0eea0f7c1ec8bd117b62fec0428ab68eeb047c598435b86ee1c3c1e184d90dfa179459180cb006e05e41bb806700b2159429a877500de047c5d3835b17491dd608f8ba88dfb13641bb870f00ca1bf45c946eb881e00440cb83fd08160ddc38782d900ca1bac76b8b9302f21dd45a283e31b092ade11881e301aa2c4c00786348eeb0ddc3878ed70bca0f0c3ba8bdb163a17bc2258d1a8eeb032c01b806717a2016400b802303c608c41ad86f3178e081429a81c28dd7018c76b8ab0881f00440cb83fd08160b641bb806500c60e0454d846116420d2c20784f51a35103e0318aaf0a6a2a843758065153605e41e18059081e183c0688a9107c61dd2307c60f0829103e2078aa2955f01fc0428a9107b22aba551c06300ce2a8c0c986eb00ca2a6c0bc80591ac618cc328868509d2074c06180630a7215f42c68ab69643102c16c8aab8bca1e461bb856489f3064c0e5448f8cf20a421edc5f30bf61eda16cc2d906ee009400b83db09b2135c1a8879100d2018c2478aad07122fc2247c38306f62aaa1edc4f905b200442718e5f06ee02dc21183db091e1e46034806315662fe41be8bf48f130ddc24744f980d213e43c48bf907162fda3c4c38307022ff227cc06900c62ca455642d98022138c28283771dae138c72f82d909f2123c2718e5f00ca018c5788b2515a213ec230878889f301941c083830f210b661bb8ed709c6397c03484f9091e0b6468044f989c6397c034806500c62bb459084f91596116c3c44b87832a1bba5aec1b705221b342934b55846e356a27fc0b709fd2c26689826e955313641a8435b8462064c10586f3012e0d6c310865103991e8e0ed8ed28e1f009400b85c10b7e0d5237ec0b70bde13fe1ee842488c702dc1e9842488bf01a40328c3d023e31c20ccc4250ade1592008c011032f01a40318aad00ca2e4408f8bb0802300443878377032e3b5c1bb837d16120e0c1c08bf317fa009400b802303322f1c3cf85350386112c68983528333019c5e881df0e35065e0088383070201940cb8bb7172d065e03281971dca2eca0cbc0650a022e5408f8bb48023018c55a8197002213ac0604011832e018c55a870f002213ac25287968023115c03189bb06ee2acc0088e6509fe140455885d3068e17ba008c06306ee2c9c55883f10332117c6e186fd0021117e03180db153d06660328063153605ac54f401180c62a9c375806515360164008419780c62ad41bb81970182123c25f8ab2832f018c0338aa300ca2a6c5538059153e048c55985011562174c1f8837901b617943c7835d08be118c0cb86eb033202140408aaf098e2a72375c06300ce2a8c06180b7047a08c45548d77154906660b58db4832f018c5598aa70bca019c55181930332065c55086c70dd614d429185df0f45065e0cc81970c151e3e3c7878c8023358c3498367002218d2594cab306fe2ac23c7c5f30f1d1c3e03184f50e861c3c5588b2786ee3b5a591c5ef163b030c05b85650ae209ba589c23100b2351a32ac0810ca91e46620811f18e91c3e3a18377016e01a4387842717ed1ca626e8e3c8e1f1d0c1bb8025002e008c1be838316123b5c5f98bfd1626112c39483530f221c3c5e3479180ce2f440ef87908e53019c5e880c10a6a1ca2589c37706fa3b5c5f9806717a203043cf8729978e077c3944b09804a005c2e085bf06aa27ea56bcce5152b0df466f479f804a005c6c9479181821ca62fe87288eff1dfc626815716b91dfe0ac815316a91dd62df85ef0ade1dd23b7c5310bdd1d9e0348065181a04645d8476388561d7e26e8e408e87103406087428ea30c841dc47478e8e2a7c548815515391d1e3a38a9702ae2b5a3a3c15902a62a523a1c5fd0f611cfe38b8b188e33004c0028e1a8e2f0e041c38cda8e1f3b742f740c18182179420545d380d2174c1c0838717e1174e0348063155a0de4555440b80ca018c6034347804a005c2988354825315c42f740c19a6e0d1c06081290e86102c05b80c3002e008c3b381df03c6304c0e2855d0ea209c4631440b80ca1c3c608811917690d1e0608129018602dc0338063002e008c5948b07186234dc57887510aba09c458882d5038a2bec0ed870e818304a459180c100d2018c59483811a050b660348065070230fc08f8c72825304a438d848b0e2e174c38c4129868e102c16c812888171d8c20581e30272049c39f47438baa0b5476d473f816e030c03282711809102e205834705aa018c6188b1c8817030c05b806700c60b0c618840b1612) (q (ReplayFast.packedGroup 6 0x1e94287876d0e59083e042807f010614342b586db0db2199c3528597041d143603f80830a1a164c107450d810a01fc33286a50b220f32108c085010608442b8856f0ee61ddc399850d1c6e1dea286c07f01061b6c333820f04b61c52108c21100fe020c3b885730e6e1e843ce850d041e096c38f450d810a020c32f86c31c6e1e92108c07f0106084428687ab0e7638940db8e2b0db514362b9877684231c1c39c807f010606dc108865f0d863894330850d0f4e17ec3d6855b0ed11986041807f036e08443b386608edf041c74a476d836a148239cc76d0e0f1c1c2b987731c4a143c36a86c50a4206d438a47078e72389428786d50d8a14840da87068edb01fc04181b70422198432f86c50d86149c712833b0bf618043d687811c921e4a3a4c5b10bcd196632c87488ecf1b1429045978b2e0f323b1c6010e911d3616183188cb317d43a641ef83de393c36486588e8700b400d81c48e6b1a1c006835e8e63035423d47298b720af213dc27b05dd1c6618e83628153038c054447b8e3211ea38dc1951d7d1c3e26b844e8e07173c2e485cd135d1bf637e89530af2255237ec57d0af62542375c0e504e11a2e19e833b10a1192e03180df1ba5184629a819d0385174e26784ff885a132a24fc32306d9122e18f83c5077112062a28d1c88c7068c69443318662118c3e581b50f99118e0d881b30fa90cc63e087c9036e1f0a157c08d00ca0ad415781a70b760cc401943e38b5e16a42da81a7048a07621ebc3850796010c06883f1063a0f5c76586910d261a2c3558341092e10421ebc3850796010c068848909160d04719841086b7020407981711aa10d1e244848b092225ba0cbc08100c211640ba86111d95030e18e83f10796010c70286f30c420434349835e8183039476a405980f6011600f836c802f14ec763401180ca005c0228197002201641c180678256304202cc06500c60ddc4de8ad106fe0dec5678ac909fe174c0604025825e2aea00bc06500c601140cb80c3002e2aec1bb80b7084e0e040328c0e802f004409580c3008a065c0088377016e01940318025002e019c5498159068e108c02c8acf06a2127c2258164868f0044022806500c6019c549815901860ddc16c849f1dae2b3a16cc4e102c9019e031804500ca26f4061840b032e0ddc5938059159e0f8c23185e516462b0c6c2806300ca019c55f8377004a005c1a98535157a076c38d419982b21baa061c045032e00441bb80c303320df416c850300ca17bc27f812b18150b66032870f14190666061806500c601142058197137a12641bb84ff06b5030e022840b032e0ddc02c85e507ce065c022805906ee0664394405980ca12041be8381187501160088119008a0b64008840b06ee018c08b85e5068e0164280850315e626fc06140598022011408b8058868f17941bb84bf06ee02dc2f284c10856114c26e842300b1011602281170021011616c804500220ddc38780b700c6046457784ff0932109a022c011022e01120dcc1930f4501160cb838106ee1c3c16c80110816018c1a383d7152e17941f18b23097e130457380450ec60b64555840a808b018c0338ae5046202dc012801706a6029c28e8535040a2b8c022819303b606e432583e99aae072a1ebc34707ae065a1f3c5310ac90f5e1bb81990e1e009400b86fd0702018c54b837703321c3c6c24347832e100c1bb82d908160d1c22583d707d212cc38183e70ac91c0e1bb870f0e050fa6225838106ee009400b85e50e620d4c29883e88e63100c1f3879087af0ddc1eb82d908160d1c22587298e1e17ba1f4c01706ee00941a9808f0e1e018c29a8b2315c608ac573820b0e6a101c39843d7804a0f5c1e04347811e0ddc3878025002e0d441a38e6f06ee346a1a3c377068e009400b835108060fa468d44998a0617ba249c07f010a2d9a16cc01102320b62060c78906ee009400b80c11c8e0d4216cc011023a1d0a060c06900ca11fc39484e301820b6424984990f2d1d0e0318011022e2bc2381c025002e1bf63b783528ba706642f743e3804a005c1f185d28dd7082c04941978dd61d9c0cb46eb802204ac0cb446389ea118a2e9c44b06a1127e381846389f61d0a1edc15907b5117e04181950c110f6e066809485b31df424f87848333009400b84d71551065e008806300d20194565811715d9008e2da84528023004405b8377084e065c011846280b301a40318aeb15de0de457640118046065c16c801100b21794375845f06ee030e2f784e30331016602c802300c62ba202cc3db0046065c16c801106ee01a4031816f0ba6272458c8b1707fa0de418e8b1b0a06030c02c86fd1531016631380b700c60164010807f019a010c319823d046e109458a8b0b078602540a881551ce22b6a061c06300d22c640328ac508c20ff4061869906ce14e429d858d163d1bf62f780b707c210922e9c2d90022138c0cb80230dd6174c1bb85e503311bae28184628ba7008c22f85ee890301940318ac906f22b3a231c0630ba62ac222fc063137506662f681990a0d0d6e1bb806500c626f45648379159e140c2f2835a87b7008c0cb82d906ee01a4033806316062bfc5808379160a140c2f2806300ce270c1ad402380d2019c03283db0046307c08f8c5a86b706642f7402387b60b64011835b08be140c231806900ca047c5c8446380d2) (ReplayFast.packedGroup 6 0x142c2e08c5d8962316e2598c4d87ce17ba61dc01b187531066cc8e52987f06040a74c3d825a30f25c4cb890bb62a9261ec1311ddd0ea626b804f0752039c28584b100f52e061fa83ff170130ee01783529863045c0908b3a8753135c027807700f20ea428543af81ce0eba5b8c0bb1a3124b607a8b7090130cac1ba46ef801a004c37747eb901224b40c587ea901306340c48808983f0dfc6ec4c1987de104a60ac2d31a710a6616982988e6308c43984c1381ba36a2316c05b0c591c26045808704461c22608c3fd1d9511761f8845d1d95301e1fb832106bd3016077816902852fd618e837b087a0d025c4c12b023e2e2227fc4d109fd2fc608f8c18977303540384525836a1492232c42908c9066601f819884cf08d41334bb78ade38ea207c187081d01060678040976b0e646f04ba989a21152061c05d01850e861d08e6c974714ec73c8d5f03a12e5e0268d3496d309ac13480c695f312c4282484d845608a413482028e07021c04683ea8bb704ac08b8ac28aa7154c2dd44358bb610d217ec70305f90b3e42682cf15f108360fa820c905704c45748eeb154d20a64168829066e20aa217c345085e114a5b0cb61040e082c5b44b6196c2082463f4b9188663ac25c7c04f00f52dc60be811496cf32fc5b6820b1909165e0218596964f17cc5934b29805a3882593c2cb05a220ea033c067176a2acc568c11f1729019e578806715a12bc608b811915e12c96126820285730af415c818302292c8e12881d895f30b2c16888268293052426548c58bb224fc2dd4661918a2be43308c7a964306c46b44b1d857a2c5607c85ba962702ec05c8302927f09fc49f4b0b80a63642582c29f0b7525be23385ba918b2c14462493f850200ca2cdc49d094624fa21fc59b087d253613c8296928725344a1896e960b07a40ed8afe96070b1441d4b01820e2ed2462cc9b0cc22c3a426c8c5059e0b1c4264af38baa171a4c3c4db1b7d171e14082b885fb171c4c342fb85f60bf256bc4db0bdd12264bc8489131125264a385f512912b162e285c9131517fe2fd85fe956f06dc0da8822955f136c282477186460dc2142c27d0ee20be41428e1295571bb42ef4aa989563a7a551c1071d2524060da881491ff23fc4804a998bea239254bc9590bf2247a4cbc8df0829264645b81b71205256e4ad85f512ad263e26d850a92fb136c0af441d883a031a292c5250511231616788c48dcb1b942fb860113491ebe0db87ae8a4b1b3429245a58b4a110a4b8c0b30d7e13924b6c14102bd1ebe3d788928ad3143c2b449559b6e0a4239ec4430e7a3ab24a9c73d0a4d250e2508942886b10d42dd476f820e1dba482c19d12090d4600e803106a125462df85131cad253624b849b1299249608a82b6850b0bb418a82431a990a0e14182850065241612181fc8f5b0c941e047718dc624143d68770920b17d42fb85f30f5a264a479c2f904fa3ada477c1b105111e8e0db87a290c3176428c85ba90a316d42d881d50aa9206674d829090271344216805508a5200e0db81b110c11f3619d8eaf1d3a1b3a3e5c1b7036a204a3e4c4e11a791f0e02a83548f7b0cf472247b183722cd23cbc7970d9d1ebe0da88248f5b09f472982f90baa0b5c23182b88f57175416b82b88a3f0cf428f47a788663aa23b7ce910edd11de2eb836908ed1e8e0da88188f4317dc401479f84fa0be417747978d6e11123cacba3177205545a5478f836a393a3c6c32b07811e2e67e8cf906f233d23c4c5d70aa91e163c185f50be625e23c1c97b0bf625f23bbc7770efb17d42fb896c8eef25ec30089708edb1db43b885f50be6264a3b8c76d132a17ec4cb476d8bee18042fe89b68ed71dac47785f511e51dae2fb860112091da612182028ecf007c0e245ff8bfe24da20dc41b018d1d7626c8dbe8e7b1adc36746b18dda19c4358828b0b46110239dce6b154d1ce606e8d8a8e6f0b8c6978d688e671ccc49285f512451cce2fc860312f51b8e39986030c0a1b8a399c7330bee17d4495473392761804496472d8676349a0dec1bd0a6d1bde37b85f50be626c238fc71f0bea17ec3de471f8f6e17cc3d847158e2a17d430188c68e2b24142fc88c28e0f17cc2fd89048dcf1b2c2fa85fb120d1b964c885f5131d1b8e4ca85f912551b6e0d1824b04051b661cc86d58aaa157a365c9050be6240a362c0d71b5d065e1fe8196833303640cc46a58bd23a2a133c0dd04cd1a861f98e728c97035c70c460781ae181a207c0870c950106020840e8cc30794640445f80be117a167c2cf1d75197e1ff8e768b2f03446e7459381b61b9a2c8c0d90dc90efe1fb83be8aeb08ec371448b87de122a1edc03f07b515b607a8ed08ad7038c6d0451181961b2a1f1c54107c5101e29d847a879b1e542fb87b88423020404182e2841f083c3d58659041e08442b583c30bda15d404280830b221ecc1e686a10d8615b428885570f4d0f3e2348390879b16443d9808500fe0f3c1e684030b26101c2858794880f101c2cb45938b261e0c19b85978aba1daa2c9c4b509661dac20387948b2317cc3dc456b8bda021403f85710f42389436c86a5079e0ccc19e83390f061dac216844d096212d43ca85fd0f65083e32c820f0bea1eba286c5f50c061d72107c211041e0214041850d1c4a38dc39e85710f491436108820f0daa1b142fa873d0ae2)))) (q (q (ReplayFast.packedGroup 6 0xc9c72c445d97f211725adc16702d605a45968b2f08d603d408a445d81b601841f7808500c6117459c81a3188e1aac6b1816d02de05ac0b48b3d16922cb459780f518b62d6c6bd8b4698b702242ca8b4b1c1a376a22ecc5b1692382c7318b3f01ca036c1f780c11a322d1c00d8c1f0d561a4c603845d08ae2cb462ec1850229316e7058e6301b60fbc27d84110d561a4c603845901822d1a626c58d1695311e3498c0708ae311c0b58169165a24b45974c478346018404283ef01b618ac34e86870d4e311c06d83ef168e307c7318c4b87562e3a623cd4b09162cfa3d8ce550a7215343d841a3845a08bc1188235166e2cd40d18b4a97f30de459f804f17f130fe0318d951b322cd436e8b36987b0c7459f4c2781ae01c260cc20703b6098a5c3c083170d30160ed81e316662a445cfc6f51a2a2d1237ac53b07fe03742ca8bf51522359c5a38b3116b60dfc355869306c20d9419086f508b22d0c5cf8b4897f30ddc03d4bf581ba08fc0f18bf18702101a5dbc3d1167d2ec61e183c0974f000c0058df4973f05a42638b2e973b2cbc5c0c16916611bd600682350b2a03741f880611b160f0c1908b4306360f0236ecb5106ee382c59f839f07622d045c0853b063a1bd42ba46a184820fd41b68d1d08ae11d4236853916922d1c2f8817b0b061a8435f86dc973738e41704b998a863a325cac3930901250e04d81648b37250c252859a8b9317245ce4b83824e04cc09c8b82829313540a443c9972a2fec1e48b44972b0f2c1e28b42898317ac2de85c10a0e13024e8c9cd15aa27425c4c5bf0b86066c0e24b5b87e213f41bf841696b3007c68e4ad580a616fc2e08ad496a70f145a9856716af1aa434e83ba95ab0c9456a4b53878a306248ec5bd0b860b6c16789f68827237c20947f78b7a170c16d82cf13911f5e3fb81070fad1f7e08381050fbd03ee07d814e9057209c3e58846826304c44158c3d153e046c55d4605923a2484302894e923b17e42fb891c96a3039403e4b2189ae12c471f497f803200a40e2470f89621c3a4b5ce991731055e5ab8c4702ae2e923bfcb211b6e0832178c08b01120bc2386c15716b1194e3bf86528e1313cc26784cc89bb1a4c1b0434b8e4a1c240fa870c804713741a58023176d23b661f84c8837b15c41a681bc814b038405248d98b7e04a240ac5bf0b862052455c5bf0b7a159244fc0d701aa29820e7c19303be073a446c83111da06cc446486780aa372c1aa47a38f4622ac0d8886c90bf25fc4334815843a0702401c5a105111f7640185bf0b821f7440a48038b7e170440147dd836a227a09ac4830bd616f42e18135023a04bc09987dd093a128c50d8a05137e0b6c15183151a46039450a807d10be0ec4285485f8b7e17042e1896b10be06d446c47fd82961e7a3eec133025e1f742f58b5102c91f763ee87fc96a301d44df4ae196d20c521eac3d501c610923eec5bd0b86127408381050fb92b7e0c98add8462073256cc01303991a26347868895ab0f641ab4ad387be387a3fec5bd0b82170c47181030ff92b463fe81070fb92b3e08487c6808f011c5fa4acd8bb20b02563c3690ac92b0e2e08dfa958311a46dc494d929a0b6a55ec4fb031d2ae62e084d10bdd2ad62f6822695370c7c1dd8ec50685172654d85c902ae312a54ec20b019e19443358d8e953705642e4482382b2054c5a8440787fe101a3f8c16d01b618ca3f7c24f0405194e3298b408bb7176c59a47ed803e01e2329cbb102aa2e7a2edcb9b02aa2e9a2e4cb5b02a62d4a20ac877107206dc41143a9836206cc47b43a1874204e408f8c2687430e8456141fb83f604e45f843a182462c420fdcafb02462af207ec5f30bf6203a049c3a30a1500fe0d581fa80230ea426b87ed025e00442858c5b0a0900463f6812d019a0ea454e84f5060a045c2e48e6500fe024c28083cf002224b43f78adf15b62b8403083f105460a9c56e8ad902da08f43294011825a0334047830509ea2b3c565882b07e200fc0b68169158e2ae4187808901d6176c2638acd078e0f6c31386ad0822105400885951bb62b5201fc03f019a063c323863d0c3e02541e38acd098e3b0c55c409389621fb409680cd07522a740478e13007e13d418281170b92399403f84d70b82141c24f83a115a62b2c415816f00c20ff40c786470c8a18f430f8687012a024c1e18c0515721eb43f88ac101fa2b1c1198c73171103f60bf82e901f91fc611c8209158e0c3c5c443a19cca135c283844918e224b41d047ef82d2063c323863d1809172609587ec891b12342e482c90bbe34ec47747ed8b82135c3f68c5d0a151fb61d48a9d011e384c56887ed09ae2a6c28284b109661fc43f74a9b823e140463b813917291fb663f8e6509ae141455a84b1093e1fb45568461153624b42e94ad189ae17045688c7509660ddc6264ad19cca0ddc24f83a915a22ab42e9850102722fe263fc50118ee321262dcc7700cd2b461d4837718fe316c2808c8507062b42642cab31903048c54d4c7f86ee316c63bce6509ae14040c2844f0862045262dc4d70b82316c28241a38346369a63ac4d70a0a13142274c738bde0f746f0438f871e127a631c32107ee0d8254ec4d70b8217bc6318a9d0e1e140426b83dd0f5a13225d0c0b908492a761d4815902aa135c2248505098a2a7409c8ba098e312cc69b4c6389ae) (q (ReplayFast.packedGroup 6 0xfc40308361026e047c34c8b3b165a11ac0d2892d166a0a8c597823f167a02043f8423996822cfc1bb8403008a092464283b5166201141248c851522276c11c811f165a01946bd801b005e03e429e88c4847300f418e83f100c231342c78dbd166e2cf4041816d047218b4315811f165a16046bd8b3501da117a1cbcc4d08062d0c1e483ef08210afe22b84e4832f14e41d982be82cf092406340c583b6345459940ad80ca34f203ccb3101b22d6c3d88d671665011603c8a91008a0ddc3ba4079808a12645a280c516820e1c59f8deb0a8a0e5c5a5404589322d1402283f3169206145968b3119c612645a2804507de2d0c1f98b49018a2d0403c8b47073a2b0203cc499168a01141f98b49030a34a4596404589322d14626865f166219a45488045167a060c59680ad09322d1462680c516821a8459a81670172048c5a3839d0c5e2d4459981b91671011624c8b45189a197c3348a91166203145a080b900f22cb40cb839d08da01120cbc185032e2d2203cc6a1166a12645a28c4d047a03145a0800f08ae01e466140ad89322d1462680c516821a8459a8085010202b45a18b2f065605f40bf8181165a2cf45a4800f08ae116c1b6839d168d19a6598866901022cbc0be8d348cd31a8459a8669018a2d041cb8b4b0a8a12645a28c4d0cbe1a8459a81670c52079459d85d307360afa626c0db1661197e29c80c51682197c548839f018a2d0405c87ed8fda347232fc539018a2d0424c8b450d422cd402f8167189a197c68e835906360c8c5a18b3f010a398c01e85d31ac618b434681e506862cec28e8dc4989b1a8459a8669847a19a232fc65f0ba52b666f58b3e8cbf03141cd8b40818b12645a286a1166a017c0b380c507e23444596818302fa061459e8b2f16922cc411e808101b6358c3498c4d15220e0432f8d4d08b22d1c69d8b4b1b062b6269dcc4d1a7535363508b351a222cb40c18b3d047a059c0be8b2f010212645a28b3101b6017c6268a9107020fc46b186931a9a356c29d8d551695356e23d836103be079418e8b331676371c59f4d55818a360a32fc6a1166a34445968183167a08f40b3817d165e020424c8b451662036c02f8c4d15220e041f88d630d26031432f4c4d989a1dd26a8c3791bad313624c8b4507e23444596817d165e02040b386a1166a017c59880db03062cf411e8d630d2606145a480c506ee0ecc5a384590cbf0d9432f8539189935366888b2d030a2d240c18197167934a60918b3087f30ff41fc8b408933126454883b10eeb02e403e4499893219a66a68b3c87f310041fc8b4b16860cac24044998eea2cb459880d302fa2cbc040818516921a8459a823d00be059c05c89db072e174c09b8b4b075a2cec21385e509ea34a45a083fd01661a1c35f866909322ce40f185910bea139a24cc3ad174202e42138de30ae612626a6c1831a7b34d459842dd84060b740a24bf981b22cc2350c6a1166234f454882a7167602e403e813b17f134f63508b31026e30f61538b3a8d431a8461e8b2c8d431a845a58d3b872e2a42350c6a10172007468c8b31152234d608f8b2c80f302e41ce8045808a01e2688cd0d187b2cc405c812300fa2fe61d98b468d4303146d34197968e2cc4091813b165a2cec5fc8b471662048c596817d165e02e411e819689d3116460884e90d7e1a520cbc1391522344459f807d073e0ec45a08b4501b6065a1cbc3970ba72d1c25fc13916610e5e598811f026e2cb459d8bf9072e047c5968137167617946948b4101a6059c02d8183167a09040be8b2f0102358c3288693030a1a842e98457097e0ddc56cc3a7187a0d822e9c65f06ce01bc56c44bf897e174c25e4d29873611b41c8836d097e12f41968c4789ae114a350c5390a7635fc5a0439788020e5c5a481851cc10e5e1ff840107ea0fec5a08b49168a2d0c1cb8ac08c6f085413746359a322a420d2c3e307e2091406b8381034a18d401a803b007a2ccc59f819b0a6a0a9c69c81c4834b01844ed86130c2e1a3c1b085391cfe076459b81a505620ad42dd8b3d18b605ec0b98b49098a2cba31ac38101ae0fc40308c27125a2cbc04085810a72151c1b08b4b0d260ac459e824102e6358a2c0ce7b188e2cca11dc3ef063e0eea0e9c13b167505c618e80db07e2018435586ad0d260d8429c8e7f166e020c11d8d290c65043e5a5859507ea037429c822d08ae0da431b8b2d00ba05dc0078b3504962cdc73e86c10b02160c2b385f116862d242348170801f05dc02e80091ac618d4328800f03a50026004800b021d18de1b586a08943020c0ca81b91da62ccc0f1862f152105c61b58d351696115c23a84eb165a0f0429c84c7165e128459c8b47010608b405d83c302e2109c5a244a1845a091459a81950c6d05c60b8805d0b2a037439c84a10c1d18de0e986371d811ce62ca87389a6b2d2c05d83f507fe10045a28b4116920da427584269a5f39845484d2982d605b459682b116792c5607b8b149a4f35540384d1b81ca34363ba8a909a0705bc5984d0188ea2d22677c3f31a19338e08f8a909987048c5a34cb9873e153468e4c9f8032023405a8b4300f20ec45a2839f08ba2d02642c06301ca031a63fc2a1056231d66188b2c98e70e041c18b450a022d1a0a7cb2f05ba053a62dc0830472358a0e8cd5503a1311e0f581df16762fe61538b34864f) (ReplayFast.packedGroup 6 0x2fe400b8045049a2d1c1d685e5084e158c28085390a8a2d245a0816702de03b422b84610b2509366f9822d897e2a42062c045056a2cd40f180c51521081e15a8b3482eb2cec0ba83b1075a2a4409e8b4682eb092c0ba80e716760a0c548417596762ce4022824d168e08b40ba80c701162cdc10385871669081e59d81e1168e08b41298207061a2cc2129cd8316a9081e0f0823117f2081a116cbf9045a09541278253167a2cdc59a830703c23524103c6510cd609841038b331a2a04f454842dd86462e52126c42716722fe42808b491662059c0b782dd166a017c0f0824d0a72162412a824f167a2cdc6ae8c5a85bb011415ac2530a8e3aca126cbf9008a128409b8b371522022c1278063018d092e4ed80e90492092c21281b904990a0e09b8b30849b03a4584424b9c0607de54883ad0ba506e621284d9084d05d603180651a5d05ce0b78e7482cf0ff45a0839907f105160748166816705ac5984017802e2cb400d80b315222cc40918d21168d03de29d8c0501db388c37783668167005c69e406d83c608e4002c005039500862348e60802f008400b8b4b04a62cd4036824f166e006c05d8249167235240f1863480db008400b8b4b01ea2cbc12a8b3d049e2cdc16f817301da0514327401782e6008407a8b2f010203e407b828313b602cc59c8243048a2cdc59a8175002e1b74548806d1a3e2d02036cb3500be0ffc184862a802f05d4327802101662ce41228b3500be03d45978243166e06540b98081050607dc31581b91682005c36e806d152106e601080b31672091459a805f02e603d45978081050605d40fb862b189a2d140178e9682eb03d4597802101662ce41238b3d04862cdc16f817301da051631e8144816703d4597802101662cd41288b3d04962cdc16f8175152203dc0dc82f304ae0a9c59d8307062e20f20dcc1ed187905d601080bb1bc902ce01080bb003602cc0f18c0515221b845a040b397f205cc01080f5165e020401780b3169210040ba8a91049a2d040dc8539073e34720dcc24d16822fe405d81b91b022cca126cbf90a7606e45cf8b3282eb05cc07a8b2f01020a0c126817301ea2cbc040828301f203dc01789db01fe0ddc1b740ff8c5218b429c803d15b102ce01780ff07ea0ffc5a280b3168103fe02f8bf902e6008407a8b2f010203e407b8283005e006c318866d1a9e03fc59e817515222cc42c885951b9a2d120bac17301ea2cbc0408283005e05d4126cb410a7618320bac47506ea0db429c83770c5103fe1268b37032a005c07f8b4082e703d45ce40ff93b611d468f837480432cc41db8b410aa22d2c017802108020fd45a48b45016711d426e402181ea2cbc0b480ff02e6009c0108045018e032415a8b3500be020414180ed005a02cc31f8b8705ba2cda07fc3b7168205d45a180f5165e020407b8283005e14e44048d1d08da03fc1bb8deb07320e7c5a38b49167e2d1427b8a90876f15445a58173004e008402280c701920ad459a80f5165e0a0c29d83ff0aa505d6088865d168215445a583fb076e05cc0138021008a031c06482b5166a03d459780f9050600bc1ba853902ea1c245a4465d8aa22d2c15a8b350a7605cc0138021008a031c06482b5166a03d4597828307ee154e5c080810c1905d604081750c1905ce07c80f7005e276c0b98b4106de106e1cf839b0ba62a420b9c027008a05cc59e82b5166a15445a58c051672321420d455181ee03e44ed8b990b19106e54881e50cbd0c260698b3082e705cc07c80f713b62e642c681738042009c022855102e507de07b80f508020ffc1fd8b4916822d0c07f880882e72d2c07a8b2f02e60bd415a8b3500be020407b828301da00b41848b37032a0b7c32e81f70ace2d0c20d85530165106e07b80f5005e0084013804508020fd41ff83c116922d145a0841b01fe0db232ec0ed0cba154e31f814486130bbc10142b581ea2cbc04080f901ee0a0c4ed82b1054e2cf459d8173056a2d0403085530a9e2d2c3ba86db07fe2cdc3d886310d0636ec1848b308f63008401380450aa3032406342b581ee03e44ed82b50b7600b42a881d88aa700b40ec42838506154c5a58241167a31fc5984775850203d415882ee8aa70a0c116802d1b4d153e2a78552850708b4017801b0042009c0228b35047e08c45a58b39190a2cc454887b1050616243ba89db1731214609c8b468f632cd41188b39008a009c116823d167a00840638237166e00b4695826b1c691dd607c8d348d7f0a8c59e46a182f205ec5968b3d0cd304f432fc2a3167514fe022811489ef016c03484f707e631344ed86870d4e0e5c046832b12e2115c1ba865f0a7e006c21c88c48cbf016c27b8c4d008a25c422d8593822a2cb22c0c3f508062d0c1e483970ace0c7c5ab44e982de33ba26ec39906d9126613f885110c1117e59a85471cfd0ed61fa82411ac50abe59e816d166108e60f18bb882e313ec0b78b4107e20ddc11c853b166a0ecc5a384e902e215f42c9423989f605bc5a0831d07e20ddc1b086950d7e0ecc5a3845909c9069659f8b41063a0fc4030808d06ee3134022823916962cc40d2806301ca32146ca8d99048e2cd459b8b3d0a7605b426e8c5a834b023411c8b4b16622d0459f8377080601144ed8a91076a069429c853b166a39ec1228d9500ae07640168d1b09860abc59641a5863a))) (q (ReplayFast.packedGroup 6 0x358c3168651000906560bb8194800f068c59a8009152202b40f1823107e22fe41c0847b0a722fd45a58007032b36f459e400783462cd40ca808307e2002454880ad0462078c5fc805b1a8e0fc40048a91070202b40d18b350462078c00b804502ee2cb40e586571aae184c11c8007022a115c6fb41cf87322d020dcc27905aa0a520d2c0550a6a372419340ad80122a4412981b9168a2ce40568069008a06941fa83ef16962d0c124808d018d069613181cf166e08dc0418009152206e45a28c4d1672069402d81f71ac5098e0048a9104c6079459d8b391bbe0aba0e7c0091522098c0ef81cf1665098e59c80ad00d201146cc81b9168a2ce40568069034a011459b8b550ca2099c0638b37011a1c8c1318b4284cf2cdc0418c4d00122a4402d8249048e2d2c59e82af0769098e2a28b4b0ace1c920e7c267167106e659c8045015a073c0dc8b34839f09142a68eb2837302b41cc80c5169601140348d99166e06e45da83c3034a073c1e983dd16862cfc1fd8567063e0eec34f81f78ca21c6a056c1a513b62d0405680c5169607dc21281b904c609a413783c307fe00245488243166e073c1e983dd16862cfc2b3837d0776366c1b0426986420c745a18207167d07de00481f684c710940dc8d12840f0e8c1e88424815b2d040d28045168a02b45a18263166e022c6cc8d95166a081c0328b2d00122a440598607047a2cf4187840a84c72d040d2800915222d140568b431b1a1a5c6a782630e362cd2131cb41034a00245488b45015a2d0c6c686910d3a011415a83bf169502b65a08b4507e200245488c4d00b601140468d95166a02b41038b3704e236ac1238b4b167a0abc13440ad808a02346ca8b351682002454882631696092405680c684c70fc40048a91189a016c11f826303be07945998b3b061e2cc459e816d04ce2cdc134cc5b0ca215d2133c2430c6d098e0048a91189a2fc2129c2531669073e4ed85ee834f0e0461341a583462cd429c81a51b562d2c29d8b41034e0d640e78b45176a0e9413681b91c1d073e0d281cf040f090c13841cf834a36ac5a581a3166a14ec5a08539034e0d645a1800915222cdc56c856708060fec01e838707922a6c28e8560834f0ddc0d18b35034a36ac5a5823f008a01a41cc839b07262d1459f8d99034e2cdc5a4808304cd069e02280691b322cdc0048a91168e14e40d382071011069e5a2858109fa2cc20d2c1a3166a14e40d28de304de2d2c121853b166e2d046f58b3f0836158468e835906362d0c0d38b45176a06e42b783ea834f0fec0048a91189a0e1c37e8b52834b068c59a853900122a4402d804504d2069c5a28c4d034a073c5a0806907262cfc01e8263166e020c11b819504ce2d240638089005602345978375168611d41f7831f06b62cb2133c393167e0e6c5a3837700122a4435084f684c701a40228d98839f068c59a8539039d06960d18b3504d214e40d28b41039f14ec2c28b4a834b14e40228069034a031a0d3c539008a03145a5853b16821b7c1cc81a5805634720d1c00904a62a420cbc1cf02e300ec693414f834e076203ccd01165900260048b4b00f22d041cf8481003e01ea03cc009169605c459c81a31aca2d146268b31029e2cb40b5805d07e2048c5a383b318622e3c6b38b3f16660de403c8d630d26065c141407981061c4459b81db08bd00260b88b391662053c596800919862d046b28b4504ce2cd46028262801305c459c81a31662053c596816b073e069416f8b3500f202145a18db906b2115c29c800880f30e7c6b28b4507ea05c459c814f165a0afc5a48d2900f22d1a15fcd65168a31341fa814f165a01740b88b3903462cc40b586330d0a0e7c2ca84fb0c1e0b945a182bf1b710b966b28b45171e398a16fc39f13b6153465c829d065e10d41b941a59662053c63a41719662327c07281a5169605c403e41a5808a0b7a0b8ce0b167e35945a28b31073e2d040b8845d169206945a1414f829e35945a2414f83a62cc40a7816f02d22d245978475168211742638b42829f2cc4022814f1672039464f82df187e2d2a16fc2491909074e00b853e829f276c0a78b4103a62cec5988017008a0454236813b168d074e1cf805900f611cc14f801f06dd053e0a78c4b167d053e1f8806103462cc46268017008a0de418e81d30766359c6bd811516662d2422b84fb06be053c3498b3b1ac6079c38841d3863a0de459883f1034631345a384fd03a6053e0308b31002e011408a82a308ae2cf41af830b0d2a1a4c32486811ac6063c17b808102a2053a14bc04d00f50a0e1f883791b59099e1d98b3108ba2d0c1f880c11a9601ec16f8b39167e007c34983790d562ec460942639682165411a8b31189a0a0c59a86f50a762ccc76486510cd6099c131859118320c141868205167a2cdc0e38b3b05ca179414b82da85070ecc141866b0d260b7e1f8807d1a9601ec05d8b3f003a0de418e81d90a720d82141c5951662099c2c8830d167a0a8459d42539662093609b8b3b054e34d2125c4830cd23982036c2310c2e1944036420788ea39820bac38307122d041d28b3e82cf0454233846f1609031606280e7152205d45988017008a276c0b3853d0a86081c5a3811f165a0a7c4b78114840f0314073822c82cf03140738a9102ea2cc47008850818b0114103824b167208c406281751662) (q (ReplayFast.packedGroup 6 0x2f7c6328117185103ae0758929031220121bace8f051d0d8e16682c510650d6e47684cc868f0fd4609432f87ee1d4211dc3c50475099e26b8266864f0fc46a8431f810e365a186c45918210b7e2ee82de86131344718430781c62b4a17ec6d90ac90bde0318b9681870de406142f385022c72172c2870f5d047608e8af085bf171417e42bf89b22aa215ac27f10c10abe191832d08a508760e081c5033a2ad2004c21d0011093e1278e28845b08fc11642958b621ca20eac73f19c903ae0c5818d0fcd026e04d80ea835b07540d642698262030418c42678966113a131c1090889094e12989ab0afe26c2129c57b0afa26a2126c9af136e15e44da424b83b62a7211bc5d708f908b61ff853b0df105262788148842f06c40d988f4840714641014207893a25a20fbc2bb057a09440a741d398b2306c08f8afe839f14c42b041cd836e1b2433881cb900614820d2c46b1259068e2f98884832b17ec0bac5f5110d059e2ee876c821f040c08387e4821b0434087885c82c737e41b6413791920cf4465410f90a6043419b8854821b1a2c42940ff8fae041408188dc81ef01440b140ed8b1e36f417640cd836a2062056c1b5015a0a4205bc0b7019a2b9c0ef8c56819b07a40ed8ae4816f314c57181e318a102ce02180cd02aa39740a140af867a1492056c6cd0a45029e0da87a880f301e408281070fb501e63fd810311c101161a38045093a128c4b1406d901a040c4814045868e01144c040698832345a022c347092e259a010c5bd0baa34dc3d582bb06220f8c4b7892c802f03a4213401382123b7c222400f8ae214da005c18709e500260708051014e3424051400781b637a2002c0e1042e39a2001c0af000a03240048a9100b6074c22b800701d22d1459880030d1e002c09b8139049a2cec5a38b35054611b459e8b4102da08f41c087348017001400380e9168a074c1f883f31a022d02001c0091522094c353861316620024548800303be07945998b3b10a200140038b3101d22d140e980c9016e02d40048a91002e01144ed846d08ce11bc2358167168206845a4838107e2069427d8411167e0f0c75c8396800700140038b3101d22d140e9845700122a4409c8b4708da11ac5a08b4907e205bc0018137047a1afc59d400783a6001c5a0846d168e002411640079672068c59a823100122a440f181d308ae002c309868f1aae001c0078195039a004c1b1400f83a6115c00586130d1e001c59c81a3166a08c40048a9103c6355c5a283f106be004c0e540078016184c59c81a3166a08c40e9845700122a441c08383168a2d1c0ca846b000e2d22005c00915222ce40d18b3503a6115c0058b4908d6174a005c23100122a440f183fd1a06000e00280c900122a4402d80ed032a2d141c08dc10006069a003c3fd0d1e001406480091522016c1b3800d1a061a1a002c007000a02cc596400583a6001c0028b4100122a440058b2d02f200845a4400b80162cf40028b4100122a44236824b168d002e0038005168205dc0bd8078800f003c5a28007015a068c59a823100122a440f18bf900d22cfc01e8387018a18b4309800b07d101a607b8b370116003c5a28007000a2d0403480ad03462cd411880091522078c5fc805b008a0c8c0368d63010a2d0c72d80c7167a093c07f8539021e2e9c1bb8db881ff00146f58b4080db03dc59b808b001e2d140028b4100d202b4022806d1a3a396c063836d167a093c08740f7800e02b40d18b3500122a440f18bf91ab101b60048a91015a068c59a837700d9031601e8387184d003e0628005168201a40048a91015a068c59a81e3008a03fc1578e5b166e003c6ae869e801f03dc0028b41021a14e468e831b001e2d0c5a5804500d203fc1578e5b166e159c0038d9f077504360078b43169600145a0804500d203dc07f82af1cb62cdc2b381a3166a001c05680091522078c5aa864f0d3a10941e183bc81ff003c5a18085021a02b40d18b3504622fe40078b43010a00245488007000a2d040f180ff01ee14e41b98175168e11b469e410d800e02b40d18b350462002454881e317f2183207bc005039d003e0028b4101ee00145a085390732043459e8005168236e400380ad17f2068c59a823108ae003c596846d168e11cc19589db06de0024548813d053e2cea086c00516820cac003806900122a4405681a3166a078c5fc80451cb62cdc1cc84dd06b214e41038b5509422cfc6ab803d0c2608e41c48b4708da2b045968179169103de1cc8358800f001c057cb2d00123432032c54506e5001e0028b41002e011408a847516920fcc20080651689001600b8045000a02bc003400581ee00145a28009152202b45fc81a3166a08c40f18195018a2d2c23d837d167e04345d182071685043600b804508ae04342c940f7802e0114003c0071baa03da0cac53b00c903de07b83f707fa2d0c0ca8b4881ef00145a280ad03462cd41188bf901ee01920cac005168a0024548819506ee0df46398bb7084506560028b45015a068c59a823100122a440f18bf9080e0192003c005168a001c032c0c51695001e0048a91015a068c59a8b2d000a2d1411881e317f2101c1ff80f706ee0e0c2308b47169214042134005815a068c59a823100122a440f18bf9008a2fd41c083f1169611ec29c8007166e022c12780c700ca2cb40ca86fb00b6) (ReplayFast.packedGroup 6 0x3c70f82010ae208a40458513001e17640de81ac84031ce40e3cb270ed106b61a2851f0b0106ae39f81ad06320c5414d842d12a105f62ee817d0ed906a639c81c682fb16fc39f851302fa06b439c81a903560ef40e3c5dd0be617ec3738d3f0aa2068c4c5891704ee12320d5c51303561eec27b41ad8e72177459387070f0a041c35841ab84fe06b20d4c5d9038e118c1008d07035606a424c8acd08e60f420bec5d904fa0be4729879f08c62e440be8acc8eeb0be459245c78b8e317415b44ff830a13fa3b4c5dd0bf61b9c3c280790d61024e1d3809288df17ec23744958bf61252358ce930d62177a252c0e5045511be252846e81f703ec27944918bf6129424889468e6b17cc24e87348eb72abc1d68eaa8eaf305449c47398bba1ce23a8c4ab131d1d262f984a5093a251239fc5dd0ac51ce614c89388e6b17ec4bd47318be61e1424e85fb12f6137421c472d8bee21b2378c5fb122d138e2718e2e840f17cc3c282070de11ca6248898a84e3022c04380b5017e09c229fc0751a46089a054c0a90a15086610c8314820314fc743401582020052316c5c30a661642106c25b0419122630189a4872f3b9476c41a78076069a090c62d0911046e1cb811b025a04845c6411b975a046c604471f89661d2413347178f161c5c679837f19e11c5e1bd838519ed1a7e4bb869f1219163605d858c83f7007c018808d03f5174e2fa85d28e1b180c2fc89588acf33ec65d856719fd12564bd8495132918a62bc862889e713cc265470986320c4c123826f01c2384a37ecea10ac507963a381e50bb51bee267850a82af055c3a346ef805e0d520bfc18702fd055e0ab81df0bb50c463778afe845b351473d8310827b07941164125824a32ac0938c1a824b04f40928c208df317d44b246f5834605d60ba88828ddf32941c08ca884f70a8c13d447b88f6311457d81e3190511ee64e847b18f91b862a48162842b085448246dd83da07ac0f28c788db70ab409846d98bea18044a74037807200dc00146c790ae17d442c46958bea25820eac1d50d2a2a5458d46c38ade37f235fc1050d430cec3cb8eae8d3f07d445146958e2e0de458b468b8852262a344c33b12a61cb22a9c4ab0aa5167e2cf84428d07247c2fa89208d03062431b466984b222a2333c25b112d197e11487690455197675e81648c7f007403d463d8f9620ac0d988888c6f1fa40c68806889b0cb4226441781ba105a31ac0db0c6d101e06d8634849708c4125402185ae0082164c2c901990fa611a83e881870344061400782de001a0cbc1df032d08fe11f84068c6f0fc460f463582de2af216cc09d05b118c6241850b008911de255843309d611da316c491093a2592314c57b1339183e6d18c628bb7176c411870d189118362b98dfc8baf263c5858e128ba717e449745939cfe164a15dc0f9057513de1a284f68b8b17743c245539c121e342a941a38bf6068a2c9c1d9048a089227bc513069a13da2c8c4cf0bdd161e018801f0385052621981488b0702e427945818b8210b42dd44f78b8213dc298427b925a09ea2bac22500a2089a103c491040d15a620f850a8aa713ac3d344e18bf635c223fc2f3057111e618080c6877b129c1de436b88fe11e41b5835882c3028427081608aa324f44ad405180a207120d5c1ab040114fe36386c30ad114f62f6822a89e302ec21244378632379c18943e187c20f1c1e28b6e87c333741e58b7284e309c411143d18b6a16e41e8417f82fe13c475583e11d0507ee0fd8436828b07ec0a2453b83f62b82298c1fb118914560fd85148a4b07ec620452383f62da217dc1fb05f510760fd841c8a3f07ec49f451983f63662063c1fb018d107e0fd841e806707ec01944f783f63412278cba11d5513763de8aaa899b15cc6df420d9d0e083436844bf81d23652251cb1502290d0618e83408943076c4e1440b8ae60f021d0c4b71a6d0bae048821283f71c7c20582d705d5050e2688e42816f02dc1d08139024607ec0ed8abe81e703cc0a144978ae2261a175c2eb0bf20bac30187b683c3078457b42eb85d61d6a23dc1e9160d0bae2fa875682fb384407a817d11e500fe2dd82eb007d11be2fe894a86eb1e8c446415792d6055c0ac8153169d0836333820c84c7098c084837480c7018c14b44618be6255a22fc3cb00860de418e82830d120d0a0b9c4fb02e510d645c8259127510ae1fa82350b2a160a031c19b009a018c215409787de0f1c20888df012d0a4e25884d708a909e618e844e80c709e40268b890336018c2a585590a8207141498d19016a10da13cc19b009a15640e28279086911764d385f5134511662bc8880889f01841ff8d60887317cc2fd895e886f16ec21c8437006510d60cd8ddc882f0fd42ca841688572dc40ec4423873e32e42a680310fda02ec0ec441b864e387470244018102361a0b9c3ef01b605cc6ce42e782fe0b9c07d43fb87021cc21fcc2e5107606cc0da889287d720442fa880c87d30fd439c43e3985e045c6354253810608bc6b1424d84a60932197c32f1b36301a1eec9b303e10f4e19e87970a3d0f460b18554879318041d243bf8fbe1ffc08188e4877b10ac72643bb86ee01c21dbcad1020a040c47141f78b6e07da1daccd5197e165466c40a784ee029a1b1c36311820b1c42343a5874a212c16388c2874b0b341628836872f))))) (q (q (q (ReplayFast.packedGroup 6 0xa40df82c504de1c9439187270e5e1c74389834b0afe103465e42c584de06fc0ee42b38e160b2c39542258586015c05e80b5017e3ad40f5c0b50032346409841bb80ae07ac11281bb0ea908961668720837730540f581ba814b029412c8d32814b206c12e887480af0d14052805703d60d8c2ae82ce814b029411282cf00af015c16183d0844b07ac2ab81bb89e617d416240a585660b0c37e856300ae15841598497074a0b0c15985d50ac2015c2b885bf00420d440dd846306260c0426680a50a5a0a5c26e40a5837615c429b84e9044a16dc052801b05710d462b882c30e3e17545c784cd06a23494231831309ff1b6c15c44cd89b21332198c331110508960dd85710eea0892279c875058e23d2274c5710cbd134e5f68be90006106c5f5412982520eda231c22d0b250f4618983190602148a0ddc5710a2e06ec29b42c590f20b1c47c42bb89a6133207dc2bb0b75015e59383a500ae0f440ba85f50661015e02b8d3701f60b0c75085d50b7e1d346c480c1058a14a426e42c58b7e16420abc5bf0ade164207dc05703d60b0c0ab8ea101f5055e16281eb01f60b0c02b870903d60b0c69b81c108c61d3418980c11bce038409882c7125a0ac40ab87d489bb128c098446390ea10fe2fa8878858b07ac1b1420d8d2a257209ec5f511f1015e09e82c500ad04f62fe805780ae083402b8601027a220a1e8c887058e241a07dc0fb10ed0b16165843e841b0834438413d80ae0cc207dc2c711ed015e16280570aae0f4202bc0571a6e16f41618d67038214b4299855d06262ae425c823f0261015e1618057018f0c4c18c82ff04de03847664057827a15741618d370b7a0c4c17f8301018e1d3406080e101f612e402b813081f70b0c1898301004234dc2ea85bd0952118c0be80fa80af044411f852b00ae145209ec2c31a6e07ac2b08377096a0e9c1d9839b00421fd418982ff060236f427480c703c2032407081310562384409e41e79016137447c41e183c2079a274c72d10f1137e2be89a089bb04244ba43d18dca07ae0f5875707a111be28e855e87a70b1c3a543d183d61b9c16381eb069205d2198c2c71205083616388f083d70b0c69c83a509ba0b0c2ea85e7096e137c26784b309063a842de81eb0bde13341068319043e0592106c3d1058e23fc10687d308de1f42106c50f020a1afc1e988c883d70b0c26e85d50bce12dc01084df099e12cc75081eb07a214741068331058e1f4c34487d0841b0f44163820d0356233434488e6841b041424188ff0d4213a4445820d117913be44285f91095137e26e82c30baa179c25b84b31d42137c36384ef0bea21ac237888089df21a4237887e89bf137c43144e9836a06cc44543d187a20b1c47043d18bea0b1c47243a5874a17d41e844df8bea219226ec2c31a720aca1e8c3d1058e0b3446343d19606213a159c2b303cb07941e843c984be096444741ed91fe06d40f641ab879206ac41043c9836606dc41b42c587920b1416682c7117d0b1641882c5108907b647f81b7103d07ae18c831305fe369413741e7977a07b455041e183ce07ac55241dd83ba1b740f08af483bb079c0ee81eb15f90ace163876a847f119c15941e58c0217d4439413d838207941988aa1178a2f0c5dd8bcb063a04f20f2c1e50ca6176c3a3823f0f29126648c85f5122912463b581070eed1236251851b0229008613e82f900421e7a23fc5b50b7211fa231c92d09fe118a242c33b11a111be21484850f99118e268842d09e510fe16888308873147431e43fb877e17d403c43d185be22121dec0e707d90d265938345858634e2015c01900560d543814333809e0d5218fc39b0aa902860508e1285cb00c43b342e192da0b820fcc1f9018d0b7e2fb886e8593190c0ad4289826a29da13fc33d088509ae2ee893905322c9c05742078be617ec394420189ae2be20b4c1e302d106f605a853a835b036c274416987e20fea059c1690165002640a8008815f068c13580af037a086410081ad0be609fa057c5f3015e17ec44240af835a08642ee84390f0a1bdc10380ae84d708642f9826b035909fe2ee81b50de209dc3d486f684d7068c2ee85fb0dee203c28781030591086660a870684032b0c0fbc2f90432394a0dec5dd0eda0a640d685f3037a07dc1728d3f039a1bb42fd82010da219e4144859d0bbe120c72342018a4e14841998599077a1ca42ef41f785321c1a0dec43903ee0b942ee81bd04021b4433c8289040f167439841bd914a0cf40de85268403149c100833d10c90806752833d0b8907de41d88e51126235419e8ea5037b1b3c35b849d067a10fc26e41ad801e13820d5c1b5111d04a62fd8078812f034404b400f9cce003c2ac800f025217740d4c34905261db2094c129001e1ce40d482ff060206b459381aa835b17743b68d2d083e1d420d4c73903520c4c16181ab85be17740d586e7020e1e120d5c5dd0be6081c2fd868b0f0906a6007855302cd05f62da81f68253059c0078b210e6a003c5908200801f003c237800f0252399424840fb885a134407d858082531d24007c5dd0eda003c0be84df0b7e04a400781ab1bc205f426f850b094e1ff40d4417d8bba003c0be876d0ae216fc56b417d8bba1db40d585dd001e378439f851309b6142c75584bd08d213bc70980e1063e378c3c4400f83561cfc289817d04d6) (ReplayFast.packedGroup 6 0x32a41f9807f019225c2114c2a906ee039c654827b05ba01942a2846d08d208a41ac8c1b195a039406f83e10926017464d8b6318b20a7c30e8007045e163c64c427b85520ddc65782d1195a0b4c651839108da306c02e817903a6039c65483f50192039406f8c9b16c6316411a807f0c9a09ea169c2d1195a039c65483f501920e1c57f80e501be326c5b18c590b2a0f2c14f84fb132d0b460738ca907ea0aa41bb80c901720f3c56084691946329c1b68387010a0f140178aff01ca037c7678c5919362d8c60d829f046a01740b5864c85530ddc0738ca9062232941bc8b8f194509ee027829f078e329c192827b17990a7e0208d6718f509ee13d81990a6a31ea073c0e704290a2609c8afe84f70d4c139c3c304970f6c5e64243827232aa114caff19520c441c38deb1945085662c8aff040704ac5e641ff8d6e167a0e1c2d30532085418b41b3935617d44d741898b1a01f209dc40f1d9904b62df855e8223105408883a9156e2242088c877075222ba07ac95908c203d44848021152d03d64ac80570aa21c342fb891f1296305416b8c711d4223344a08ee1129103ae12d80a583621dfa039c0a5125e211c12d8898802b01d407a801501b2312c6b280eb02220ecc76a807b0172006c096811700e62d7c5bd8b77169a0a9c6bd8ecf16ca2dfc5bc805f0462076c0c6816f07fa0de438881fe80e704b403a80f5002a03ac08883b300f600d400f801b1daa02e46b28c4b00e6056409d8189054e045422b81b3191e322c64683cb0236165a0d9c20b03321884328818d196a32cc20d8cb0831b08c40ed84f8831303d400a80eb00ea044476a80b9076601ec00d801f025a045c09d80351aca312c03982d1068230d461b819902bb0f2c08d413b8766108c7678d1d031a0d0429c821c825b01d407a801501d604441d9807b006a007c00d8ed501723594625825700e6000c5e08be917da082c1e58e0502362fac2118d1d0a72090c767818c82370de408d411187a606cc15382290462076c27c864f0ca2187c335812d16fa04bc00140eb81ea01346b38d1907a602e414f82a901d616ac2da8b91094503ae03a8d65009a346407a8d6707a60aa414f80b50496312c09d8297073e03ac22b811102ba16ec17b852d0b0e0814269812f04e62df20aec28913f103ae6b38c4b08a201d46b2804d1a3203d41e982a9053e02e405d80b5052e005412b8073022a24b4016802f02ba385c2dd852d0e86070c169827b0312080c5cc8227156a15cc2b486310782159c075418981ea013468c80b91ace0f4c08a82a9053e00b470b85bb0a5a01cc2af412d81b2082c6d9818904c1046e310868d0d260c7414183430a7211ba00acc4b023604b40728d2300fa346400a83b1049733f40978bec802b04ec07a83d3054e08a40d9819300be00d403a839f002a000c5f583d717dd0056201812f16fa01fc1e580150c420f6a09dccf5025e2fa2096c11b199a04bc5ec411b8766352c1d7807516a201f403d8ccb16d6331c5ec80b900360f2c08b83db184a188408a8ecf0d26115c1938cc881eb015c03a8b6d025a0ebc6a58cd519a2046c1d9807d00f60a5c05c80e500362d9c125407380e6015c07a812d99ae04bc5ef40f580ae01cc6a58cd10276039c66a8075025a03945b38317017202ec5b685bd0236092c016801b05022bcc07c80f500f607642a7815d096e0ed41e8424b822a3b3c22b841b19a504ee039805717be04bc76a8cd6825b013468c80e7052e01cc03a8d67073e04b4625824a825b04ec0968bee8497335c5b68cd519a20f5c669407380e6092c2ad829685a330cc08b8be8849701cc29c80750ab6179403e83d301ca0a9c1148243025e0e945be821d1921090e0018bd9043a2f02114ccb7025e2f3a10ec1930496076c56e40738bca01ca0c6cbcf022e3072039c24300ea0b5469b807300fa3464027804d0aba35941cf86fb07d60634114816480e7090c03a80e705a2039469b8c4b07ca01cc2ae81651a6e0b5403a821d0452136c206418d884e06341ba442783820fbc1f5440d87d60dd40c683ef887220ac46081b111310fae6478c8d16be322c1eb8c9087cb039c62587170df61812168c39f16b201ea139c41b19f10876139855d0439090e2f282d11aca1bea114c5ed045208ac12186ea85a30b5c16843419782045c60b41b38366324200ac68d19ea1c5c67c8341063a0052168c2d107a10f4e1e9811702462fba1e9cb8d025e30e21e8c63703161a0449543a58bca33340978c6083bb077433043639a3a15241b7847102c50d461e58d0f050506ce0978bc0823b0fbc1e286e880cf0a0c348861f1c0a06cc22f402580ce2e0c1a8811d00490d465c18c81153d0d2e1a5825f04b622521a5c8a104b2248a1a2c5f510d502de05b847a86030f940b242d18bea1faa0ddc1bb102e210c12e8868837706ec3338926859b213c301888485973054162c70d0d050ace00d86ee844b01d4252807c83d701d40b241bb84be19a207fcbb315de046460740fd8b6211fa05fc6df0aa902f607e83ea811301e41df857d01fd015e1a283a500ae06ec0448557182a02f2044cc1500ae022405ec2b305a20f4a044c22500ae02d400c8d1901121e7c0dd808700520b0c2ae8d371d4202f42b8884d0a5a06ec2df8057058607ac11f8312817b02d421380bf0b1202f475980190116)) (q (ReplayFast.packedGroup 6 0x2f5c0f48aa6808315f42bd887a807f06dc480400d87e20f2c1bc800c8003000462c400d81a2104c04a400184062bfc5e6812f19560ecc000807c800f35bc7024001800201045b140018002011c62c400198b200040038ca1055a306c08b8bcc800f001c65680e719520034203830b04e500360038cad02de039c65484fb07e6191435e84e70be238346574007807e316406f8b63008e017465180e71952037c5b1800d0002316404c85970c3a18ec00382ad05ce306c0798c4e800f000400385b30b8d003602e8ca30002316404c804f01ce32a40648151001a313c01f80e501be326c5b18e8300860f2c2cb87c90c46189c32486ad068e32bc09d8ca1062e0c2c1198753031e246c32a84fd07e232ac1ce8ca4801b00fc0a8805d194600040038c59013216dc2d9804f01ce32a406480b9148a039406f8c9b16c6010c1e58597001a188c31286270c9219b43568347195e04ec650830b0466063c132840509460aa4379405d812e017204cc16d02d632841568c1a812f316400380010b6e16cc05c8a450246128c60d403f800e00042db85b30172291425181d2801b00042db85b30b7202ec5228205041200fa003c00d18b2001c652846908ea02d46554007800e328c06f8b6301ce32a41e58457064e1a4430f8096801b001c65180e719522bfc04c8ca503a611ac65583d7001a2d8a04cc46908ea049201fc03f1931017604c8caa800f31640038aff00ba352c655405d825e2f32006c0df15fe3164003c00d0485000662c800115fe001c121400181be2d8c62c8001008f05645e6400181be2d8c0738ca900ba328c1e58047194a001c6558c5901ca326c000804f0b2e189c3568347195e048c1cf806508ea306a02ec047194a00045228323072a0d8a023c0df16c6001c65580e71952011c651805d07860f1c3d68ca680bb039c6548c5901be2d8c0038cab00ba18d204bc0df16c6092c62c404798b2037c5b180e719520f2c31a86ab0d1a011c5e640078002001c652804116c6026465180e719520f2c027809f189e131c653832f08ae025a04fc0e719520f2c62c80b301de2f3204ccd4b0429025e62c80e719520fc402780c90b0613d4208805d8d52187c125404181be0852006c46b023e306a003c001148a11a41cd86e106e5000600080e7195232b427d8c58800332b40008ca5001a2d8c62c807f00c2039c65483f3009e032402080070d4e10441e183c70796027c653404180ba039c65483f302f22bfc0728c9b046608bc6508c99012e1aa434e861f0082329c19083c7077101060738ca9019202ec076804118f6067471487ef040a0ba40aa809881db0f0c1e5809e812f013c0738ca90192291420883c3078e07ec653405d995e09cc03f806101ce32a402782350b2a06b462c400d800232940308cad009e039c65480e1193631640068ca7010a017465782350b2a06b202ecca7064231640708c9b01be2bfc03080e7195232b40278577012e0174651409787e600f408e83c50d8a1aac354817303d21a3434e822f0686040411d405d994e31640b780e11936037c57f80e71952025c64c822f00ba181a04bc053194e038406f8aff01ce32a404b80ed04361842076caff03ba069c63d409781ce32a4309868f00ba3632006c0e719520fcc02780c9001a184c30d868f0d5a025c208831b1761003662c816f01c2326c03080e719520fcc02780c9148a00342088417078632bc0fd8c9904a603b4349809683f73ae41e0858f0a8607ea076c31d013f1eb46514097809e039c65480e11936105c65780df15fe1b5c02ec5390b19003662c80df00c2039c65483f3009e032435586a70d2601740038401001a074c627835f08ae24b202ec0e11936037c57f80e7195208d41178caf193201741e0803106361fbc36b853901d901760708c9b045e326411a8caf01be2bfc073809f195100060738ca9195a000404b8ca7065608a45b180df01c22bfc64d8235045e01746578c990d560f0430b809f813e0f641278ca303ba0312114c2290c4e1ab402e82739936039410a4229995a000404b8ca70656316413983c082f3080c62c415582aa313a04bc0e719520fcc0bc86a90d3a187c04b8c9b01c22d8c62c83c70495025e0738ca9046a32bc245809682f3013c0738ca9019210441e383c516c6328c0708c9b046a08a2000ccad00022d8c06f80e11936017457f805b18b2039c65483f301921a9c200813903a6313c2b68caa80bb013c0738ca9082e32bc2a2858c8003039c6548cad07e6013c064807f0002306c02e81790d0e18cc353868508220f2c65184e508ae116c1c88caa8003000462c422985ba32ba04bc2dd1945000603f80e7195232b41f9804f017608a422b827b000e016c0008aff01ca326c1448ca7012e0814105820918f638a464c428980b62bfc1cf8db884f7013c0738ca901921a9c20883cb078e328c65383911b7232ac1ca8288845332b40b7807f01ce32a41f980c912e2013c073805b15fe0e7c3b0876508da1422027c0e7195229141bb822919560e2c1c2837f15fe328c65280e501be0c8c16e8c9b16c631641b68caf09fa115c11a829f195a013c0b7836f04f611cc154c05d18350a7e0738ca9045232ac1bf8ca5070a328c1bb8c591c0e02d60918c1a809f039c654822919560e14651838b15fe013c1bf8ca5064602d428f427b81ce) (q (ReplayFast.packedGroup 6 0x2602b812d0a72115c2df85bd01b603a40048125015611b4235856506ee0e9c1d680bf01a6025c0cb81d4817f016c50b8a21143a289c5118a1f047a05ec1fe80d70e321a640b94097815616fc05f80db001216f409680e908da15941d683a706ee11ac092805b022614e422b8237012d075609589f2812f28ac51e8a35146228cc51c83fd047a025c38c40ab824a02fc06d800901d2044c096853908ae16fc2de81d50aca0ddc11b8279015604e450a40ab815604e450b40ab8326077c0cb80ab01a637445104279944a293c53b8a3b01a608f413c42378b7e170c4bf85230381075609685bf0b7a2b1a092c0e9025a17ac2de85c1024a07541b4847516a214142cd89d483ab049406d80e9022604b42d48789049203440728d1900323212092c0db001203a4096853908ae16fc2de846d08d603044eb89c3137e273c4e583fd00be08f42b28377075a0d944e980978d320752004c0bf061e00244e480c10249002605f830f001200ae50d813914d9002605f82ff01d2044c06d812d08d6002401584c0801302fc18780e908d629bc2368a691436034c06d8001025a14e42f48377074e0eb40cb8a6714d628bc27d8009012e278a074c0db017e04b42d385ad057a0c3c56640db817e04b429c85ab0a8e1534074823701820aa418780db056228845148a05143a09040bb88ab06ee0e9c1d68a1f1446035c01140db825a16ac11b80c10a7216fc2de89bd137e27644e789cb02d609042b28377074e0eb44e689d301b6008a158c12b023e27b2154c2a9141503a61588d6d017f16f449c402b8bd616fc2e085e901d202fc0158424817f16a42d38145017d04b62de812c8553272408f8a1a84f3064c0ef8def1bfd08ee2de85c30d9606d40d34211842215fc2bc89a484532664314899a8423137c4cf420f822227c2105c30f058107e61538a0481eb03d436c8551058a34dc16580f50bea015c25684b31292008448588cf1dc22512021c2ed008607e2067c0cf04160982052c4d1085a029206fc5f301bd080673385dd0eda17ec02b82110be617ec10780570be617ec2ef8c150e0e2a8c1004211958a081c2ef420f893a0806732897a8047008c13c41f58046113a0f6c02307d1075601187f08373008c3044173804618ca0acc0230c5504960928a6c82ab05640aa889d04be20920b0c2a91a71047619e81b500ae047209bc137067212120adc1b1045105262f281d4828f179469b412785ae34da077c0ef1621049609a89f6814b350c594823a810702940418084814b3aac70980e304022abc2538eab014a1092082caaf0eb612f2052caaf1d56136c20c84bd02ca0f54184408392f2041c0414085982a1b2a041c085182a1b2c04182f912290216755831501d2021448a879f1ca6051c28c4085982a1b2c041caaf09b609dc3da8057010612ac07a81491c9605045cd82f5062a095c2918883116e01bc092408380ae35ac33b86b70cde19ec04180a5010a05e2052c4db05ea0b82042c31504ae041404289b105c602940a08161116d0416755831504023782042c9b103ea394445b408393123a544bc4081940226ec09389ec8047008c2f985fb0f7101fe0d881a6804701fc011850d0f7101fe2fc80230eb21434011c02302b634dc60a84b300fe1d0402b80810e02040c041808481033054082407f982a196469b8483095a305403f8057020e020c0408105841e261a040c0210dfd01fe03f86410ce61acc04081090882168c02b828a81033a9c3a2407f810201fc082415b8f7e17d43d9408580421d3a041ce390421008e0ad802103720f340b983cd0b7a008c1078ee30ed6020403f82110cfe190c71685f50e09008e1e682ef0ec6015c04080850106084439b867d035e1a8c3698e2703da38dc712877b0f0e008c3d241ed835e1e043b982bb004607b43ce42ef810a020c3b5879b0f2608447448e3682b71efc2fb8798820b04140ad42eb8bea24ca0e1ce5305f2070a174c9ff13ea165450142e785fe11e216fc4ad0ed50b5e25b876a81ff0e5c07f42d59a620b4e732876c85a335e411542ad835622b2154c2d50ead0a7e3fc8318851b27dc2f7415d82ba3812028c19b00a10a261cf805884ff0bec177427b89b215742b7815084e7136c0f5424f97860f5c5e2422585460c52091cba51792048c5c2411d844a168c08e41ff836a07fa125c1ad1075090e0da86d10cf20b1c148423b87820d6a114c25b05d5089619e895304fd086e47e85f511f5085637c8968813f027c4754209855e0db2101c57b19c107fe0d888a683f7302c5758119175d078674388fe83a7087c21b41bf805200640df40ad836a0a4405681ff0ced06f63fa833906761fcc08188d0835b17d40d3c885034e0b7a0bec5af0b5205f2021c0b903790036021800c834f13bc0bc805718e20b5c0108c1510c63a8441f88371dc221a20bcc1a3110505ce30080ec82b310d4442415584b60974427404190fa010422c41519d7a01f45c783bc8277096c092c1b107ba23ba08ec1b50a4e1b34146410f97ca17945fe40f396a20c62077c5e5161d03b648885f5121d039e08787ce81bf0fe443c88b1036223e2068c9bb026a2752064c5cd0852169205ac09105d6056c321866481670edc001409f8bea239a020c04110f9026614b8224812f0fc41a8405d87261dc2027c25d04b6209a023c1e1177e) (ReplayFast.packedGroup 6 0x385c02a80350b7e0704102812d001a16f40bc8007008a274c4dc89cd0b2a38141e589d9023615144e740458bd217ac1f685390b7e17040248a4d14fa04341bb8044809314e42ca8049148e2a040b4854514f1012629c80c50c261854347861f050638144f5854513cd001e0048a61138e278452d8007018900ee0048023145a003452189c70016227c2de812d0a7216fc2b28377032d008e2de800d005205e40968539001600242df85e9009200ec4e989c30b2a2b7c4ec86570aca008c2a2869906ee08ac028c9cf18c60a0c4e8403b825a16f4006802902f2012429c800b001216fc2f4889f007629342ca8a530aca008c2a28377045629246ff86130d1e36341418a4b15aa291a01dc12d0b7a00340148179009200ec29c8adf1aae184c0158238809314e4006800b138228ac51c81690b2a28d42a28a3e805300a402489c103c628aa024c1e9094100a600489c7145a077c5214023825a14e42df85bd0aca0ddc011800d0012170c0bc8029145a17ec08840298a72165401489c1145628fc0b48545146900a62df85bd0b860062011c00d001600244e98a4d14c228e444f81e302e22b7a006c5bf0b7a157c024800b0b7e16f42e1854d001a070401189d31382151c4ec85950d96069c0d581b11159008e2a6802b001a01240058029004500ae2df85bd0f2100a62a380f50b7a16fc2e18939060a070429c83a7005200ac2ca8a3f151e07a401d811100a22a1c243864a80a317042e187dd105900ae2d385ab034e015c0f48a2f147600ac153847c805716f42e0812080532a345418a39046a07a401d80bf0c261864347866d18c6033c5448ad513d1008e2de85bf0b86153400681c1009214e400585470aca008c1bb808b1505008e01485390b7e16f42b2837700462a1c5408a3f0506368c05f40238b2a069c0f48a3514660a0c34b86930d821aac21585f7082d003610280490a72002c2df85bd0b5600344e985470aca27642ca80571392008c01583a71382275411d89a3054e36c4103402393a6165411a89cf01ba273414186970cda1b0413285f908550036024800b0b7e16f42e1805b001a2a0c2a38565150e0ddc2ca81a700ae07a45348a350056014415082a714f2279c5398a0f079605dc0f6400d8a8e08140248539001616fc2de85c30aca0ddc034808b001a2a0401e82830d221a6430f861b1c0a02fc4f58051147d0036004800b113e012429c85eb0b7e16f42f485c30b2a1b2c0d3805703d2008c5178a6700a2278c006828c804708142ca85bf0b860a841538023140e283402889dd13da0036081800c804708d42df85c3004628c4538805101862792011c23500b605dc0f681f50046181c1e1831b078229ea045c009113e2a3453e82350046015c53582a1054e29d40bb8a1080d300242f4802b04562b540348a39151200ec30780be80d301a451f8a8b007602fc6d18d8c80d3015c11a8595034e07a451b8a2f0c0e0a841538a3102ee281a024c5390016002453089c70a9a151c06b8a5d14ca0e0403489e100ae295c15082a714b2282412081770046181c0248a5a8103022c5314069801229840348a2d0b7e16f42f485c3011e08ac00c4069801216fc2de85c300562e2402881c114b600d44f0820502b9012656a8a5e805701545c4400b91560eb4455802b0b7e16f40058a3b073202042af400b81a222ac049802b015601241d1802901be0ddc06d86130d1e355c05883770012002c52e8a4314b60c740ef806880170ddc0f48adf012e291c18e8c630e320c341b08a4b08ae29441ff808d0016294a06fc09301a20a8409c80571435036e00481391432285405fc1e9177102c61bb8a3514660c746318719061a0d8451b8457147a0ffc046800b147d02ae29c812c812f002452e8adf1491024e00485bd062a24e2045c00902722862040c3770a7200244ea8a63150a0e8c01d81e901aa29fc038831d0c261a3c6ab836107fe2a3c2a38a4f00d3064c05840498b7e16f41cc8564805300a44e68049138100ae034802a801717ac12a81870ad2002a015c08b11560eb4015810b02320202015c5bd0b7e00ac2af853911560ddc04989fb13da00f400489f5054e01144f940938b7a00ac2e188ab075a002416d82250266284a045c8ab075a0342034c055001216fc2e085e90b8607041728e1706ae0f7c168402b8b7e16f402b89c90aca0eb4015404583c608c40e88238801300244554029807a00ec519401981be0442004c0090032022c01480870d4a3a12004c5eb008a07ac02280690012025c4e04009808a024c2e180450b7a002405586e70b7a06d437a40ab80ae16fc2de85c10b8626144b988f71dc23b9c489409380d216f42e1809305b6015c2df80af1ca2037a049c057015501a62f5881502c9011602285c10b8616f409480090bd616f42e089bb01ca3b546b286311401011602280570bd617a403489ef051a047c15389ec80d3015c08c812b03f2286a022c06b0b8200242de809300d212ec0228a2502562802049c5a70b5a16f42e1813104160b6a034c5eb0b82170c05f850b0736141c0498057001216fc2de85e9030a3174055802d0036385c4a680db04923ad429180e100d202bc1db820e81b716fc2d485a70b7a1b5205fc5eb0b7e16a42d385bd075a14140128185028a0bf2055ca1b0bd617a44e4812b0519025e50a812b13e1)))) (q (q (ReplayFast.packedGroup 6 0x13dc2b140118a561592003c0770a0203dc7328011188e16c42dc8007007203fc03681fb0346071c576406d8256045c56481c7159500e607b8011188e39942dc85b1000e16d46388b510ac601f414f80bb0b161552008c0f7171e399407b849f00ee140407f801118e20f9c561401198e203dc03b8c151cca01b401c800b0022021c08c8aed032605cc2b284490a261d7c1a681510141021e55d81b3181900466388e65182a00e407b80770256045c0088acb1526064c043805302e6061c28980a0830f31c407b85648143135c21780a080ef135c22a850b0a0a01dc63b802481ef0a4c2588187182a31c4074c06d0bea03dc08180e883972e8408a40f5871a03d20e3c37901e906f61be80f483670e0407a41af870603d20d1c38701e906861c480f4833f126c07a419786f603d20c9c35d01e9064602b81ee819b015c06640a780ae029a075c05701d5061e02d85d682ff015c0f8408d811a02aa09dc2c70275010629c8040818b0a040624019835e0a6400c417b867203d20bccc4b026105de096811101ee04743c1400f801e117201cc00f0071020e007808282eb003c19840b3801e02ca0b9c00f036505c6007820c82d3003c24c4167801e26420b1c00f0d3d01b6007806c82bb003c1264151801e1de20a7c00f0f6905260078988828f003c4694145801e257209ac00f101904b60078886824b003c45b4121801e22ea08dc00f1325044e00789b68223003c4b0410d801e263207dc00f122903de007890681d3003c40840af801e2242052c00f1071020600788b7116a15ec45d400d801e241c00686ca80cb0844114402b805622cc12f889a8057096412d8932801f059c00784d900ca15bc01d400f80ca133c46c8065001e18b42ee8d3f1272177437382010dda19c4032800f035e17cc0d183491ad223bc14882750056081c04080af0de10206032800f038e204c0528d731ca500ae7328081077e14bc015406580ca1382057c4d5029603dc0cf406580ae019410086ed0d9202bc13581af1d0e17fa032cc1504021bb436480af04d606bc338806481cb016c3b640af815e03740b340b792fe09c2057cd3f1cce015c10086ed039a0862032c1cb03c100a669b80f50bda34b40148313063205fc32e8065048e1072050c4490119026e19b80f480b7136c46c827301d20c5407d818701ca0e8418c82a305860284696805b015e026c280841f04a202dc0ba405b89b6016c709409b81d20c5404d80fd9a5a0b9a07dc75b01c903a626d803b043e384a072c5651c26051c26d8319043e00ea06fc4af1a6d03762b984d90075036e2a0854b00a101be03780f480cb019402b814880cb179406d850709b23aac25684b302c20ddc032855706e501961bb806500ae1cec1df87d9037a080c03c40db895a036c1bb8d7b00ae00bc1b6814881b7179409840d7836e0a42068c1150049033e2b98150800f001c0b140c5800e03ea061c00701f902fe003823e8163001c24640ab800e053a04bc0071a3d024e0038d12811b001c298408b800e0bca040c007172101c60038ad680d3001c15a405b800e088202ac0070341014600385ba809334dc3714045961a317c08f8c228077001c2f7403991d2040c4004035822a10c4229402b800e3b8a014c00706022b5a011c37100ba1132006c57b11fd002e20480f480130cec07a4007800e16fc2f485c3001201340e08e17033a14fa004c8ab000e0ecc0058135001a001c00485bf0b7a17a42e18a3b022201d4115400b8bd20024005822b001a16fc2de85c3041d00362e085c3004617cc00683be8047008c00385eb0bd20a5c0a8826a8047170400385eb004628042f983b10a161252011c3b3000d003600385eb03d5002e03a8007801a002c00485bf0b7a04b429c80070052008c4e38a551486227c5aa8d570c261e440048071007227d2011c5bd0052001c0968539001a002c00485bf0bd2170c01181c1040a15d40c88035113e00ac526823115ba19446ab866b0c2609841828791007500ae004889f0b8617a42df81c10aea064410285bd02f214e40158045060a0124038803913e60ba40b4854513f9012630986191aae19b456e8261045e2902022c02b0b7a170c2f480090b7e07042ba81910a720b3c01d86131aae2b7416d8000807701c401c891c806b170c00385e9001216fc01181c10aea064411385bd005205e40968539001a002c4e989c30b2a2b744ec86570aca151434c837700a100a6003812d001a002c00485bf0b7a17a42e180290382089c01a803b13a6270c4e2856506ee08c406e85bf0b86070410285390fee0c1438d86570ca21a6433582650b2a27642a280508077078c4f9812b142d00d600380090b7e0034096800b0b7a29844e38a551486159401a8a5b074e020201ac539001200d452e82830d2e353c38d403580120e6c0404007801600242df85bd0b8600ec0e0819d1aea081470b803500aa001c53089c713c2296c4fa8e0507960e1c08d80f514ba04cc1cd8a62800f001c01d819d1c2e015401a85bf0b8607041028d75025a003400585bd008a078c52689df148e27cc70283cb070e1594313811b0d5a292409983470a8a0e6c54740458016170c01d8d75033a385c02a80350b7e0704102812d0b7a274c4dc89cd1c0a0f2c313811b0aca1ab44e78377068e15144ec40078b8600ec6ba800b033a) (q (ReplayFast.packedGroup 6 0x14022802900762b3c3bb4017801a011469b80171d420014280850300ae0ebc02c801100b63844098405b801a011401d8057000a34dc1d78aa7060e00dc0018bab01a614045f3816f1d4213d418285c9023e063c5c586470c3e02541e18d25039501666dc836d065a1322024c06f154d0116006805900920c4c01d8d37018e016c25c806d069e14ac05f804480db031c02d805900da0124006803b1a6e12e4210805700ee11b4022406d81e60166006855d1a6e17842ad80df062601140c180b0809339441898319048e0b641374029801a0584093800d1a6e1794006803b009234dc25c800500ae01b45f0802900de2a9c02c83af17c6071c5f240298052058401d882880db00340b0803b009234dc25c800500ae00a45c7834f154e155c03788350ee220bc034c19317c500a60068049007634dc034806d0972179400680290eb901a6034806d801a0584093406980d20584036803511ea003403680690aae058409e406d801a01a40248161007601b446b88db11ba064c3b5800504f60dcc416806f155901b60b0824b02c2012404f806f04360034024803b1a6e12e426c800502c201a40c9806d1d4e1f5413d8373155901b600681930b9e34dc24186b50d5e1a6c35d80f509c61192034c00d02c2049c01d816100d201b40048a9880db0034024803b1a6e12e40028161090623fc75686cf0d6e111454c4069801a012401d8d37097200140b088e711c210a4004873d11fd014655381b317c5012e25681e4809300340b082df1a6d011600682691a6d010e06583ba8077003469b84b50086024422581cf0075010e0068d37008603042f28318808700340488d370bca12d403880570086003469b84b5012231c42b086c30841010e1b980768073338467681c719cd00d62ab800c8033135c024800d801a24e2007c69304a5003600c876d09ae003446c8565003201143b6400d8eda003400c842d006a305400786f700d2053c365803909ee050a007cc15001e350437a80a102d1003e00c876d09ae001460a86e711b21bdc007850f019a1bd201cc00f034e029c07d40358ac600640d4855e80331d5c373876d003217d449c8005006a04440ab800f0dee143c066812c806b015c00c85f5006a350401c80bd1272001409681b112aa056a01ac035008605a201ac27700720a1c00c812900ae1e14145876d0bea19dc35b804b0242014406e817102ee00d42ac800e809700e4143812900ae00643b686f504ee0a2c33a86630bea1e143b7810d017a056c08882bf00de04ea01cc93901ca24e400c876d032a350400284db00ae06c412d82910cea198c109808f02c90066036801902ae00643ab84d912721e1401c804b01f6024c006404b82921b2c0ba8ee0807324e401c84eb010500e63ab86cb12721e1426c808101f609dc2af800f026a11dc27580dd001202740b3848304c5006649c8c15010a1db402586cb12721db40028785028a00642d080570ede0a2c0a486770d6e00e401a4019824a1b2c03f86cb12721db4002809b04ee03ec14280570f3e04d40a08018813705143c280a501361b2c49c876d000a044c147866f015200e40a440a9885217343054039899e12ac2758aaf0071029636589390eda00140898785014a0a3c064867702921adc22284cf09d6120c0418039815200e2052c5a308861ae402b848e810b24e43b68145000a003c3c286f5023a0212050c6f701d61b9a04ec43309961324708836a8123156c69b8c710bca024400bc0170631024669b80a5089202742ad85570122179403885d10626028421b860d187613fa052cd370bca156c048807100ae01dc1898209088e1b6c04b40a18556036a04ec55b00ae34dc2f28091013a05e40388d370892112c638892d0b06132a04ec07100ee0db426882ae80ef021c03b40919a6e17940794087810e2c5c0d98cda810f071c0d18b18802300445f0404385e224e4021814d017209fc2dc876d099e13b42654043927209f417c8042810300ec0fb8939001a1db2036c06d023501de66f8b1b037a3392038c2d505a6135c254804880db17dc0894039807202ca028c55f009715c4267803a808b10b43874039807202f2006c00d0f3e052c05e400d8dee015c00281c30f3e050400680450dea1b9c0d88d40808b00640a380a5015e1b2c12d80b480330a4433b80390591003672981f3000a055c00780190a1e0404040800d036e3a6c06b40399a8202440b84035833e026c2224025963e33840de8ce680232a9c0de8be2800f002409b817b02061fca002c007182a0fec00284db1c262abc01a85e5000a004400381048023136c7098507155e12ac1ea84330991001602d84db02be384c00280e1062a0c64038809d054a0a6c2628ea300a1001607e80111c260c4c03a85e5000e016c18a826f09b6057c0c08249048a384c0028011034a14940128045182a176401c4045862a001460a82c10b6e0c7c01cc15d0dce01140838162804b13ac25e401180220c54709898f09b6057c038856b00960094275892c8023384c4c780e301f9001e638800701ee004460a80e8806b0c6401d80e103a5004673284d71c263af40af892d0261001e26b80070a0e31c403b80f71cca00d4224838f0aca158c008875f0bb213c42c58555053a254201ac42d188d001e63880f71cca135c0038c5d030a00b401380350aca) (ReplayFast.packedGroup 6 0x15843a182b30022028c0ee807f012e091c03680768023023c0328561003601ec017802700c6075c2a0808d01f204c2000c1610042012c020803b013e023c03285610a720244038805700222efc0008ebd0512352c1d7800317c62f8403380448003015c5df808f00ca2a9c02381df012600042a684bf00a20112020c041009500ee025802100e2023c0328069014e00d402f803a80d3010c02b81610a3a07040348083036a0f245eb406980ae2efa012c057004900ee0218071011e019402b8aa717ae00ec01580690139029e02b804300e62f5a051c08f0186119c14a408780ae30ac5f0811718cd020603182b904fa02e4040892480bf018c03e807b017602e400e801b03b2045415c805f056d013602b85610a56021a024c057185a31a408b8be28083006402b808f006a0122008c16100ae0a5c172804106da004201ec217055900ae015881d007a09740d340338c5e06fc6a18b29009a028c01940238046180c4d640a58bea008a02fc27d00bd028e31f8021005a02e4267850509d60342050c045006e325a002c00501cd027e00280b680570014015400d81de003204ec0050375026e0028154809f00140274073800a01ca04ac0050695024e0028d7c81231c7c006408f98860032042c0050ba5020e00283ee81030014589407f95e60032038cea1001901b60028dec80cb12dc00640638baa003202fc0050605017600288c280b7001449b4055800a24ca021c00504d900f60028848806f17940064031800a2222014c0051261008e0028934803f17e44d640198aba0032007c00d003e15742ad8023005201745ed805b17f6003c00c8ab102c20b9402581e317a239fc2058574803300340078029003e157402681610389003e006805b17f601745ed8029003e0114161810f0bc601540cd819d17a22f5402f801915620e7c1d584c317ee2fcc5d98bff061a03640b783fd001d0066006802903362f44018801d00b62fec02e8bdb0046081400f855d0032078c0d3803d17e60d5c1e183d9000600dc2888d6f008500f60f180d5007a01941dd405b801a018c02d8ab080c701745ed8023040a007c1cf83ab17ee2fcc1fb80630c3e01b2031c05d17b600a40318bd1046201145d980d9003e0e7c5fb806102b205ac0b68b9305462fb2036ce1500ea000a032c2310c3219b4194405d805201746918ab080bb003402dc0450586016c087402982c22f1c014804b000a2f6c02e81b50e290176006801f0ab6342c600855d00c900a602e806d005101760068257178e008c00f855b00b901b60068257178e008c00f855b035a01760f481db15622f4473f80750445008e002800d003e15741368bdb00e605840e08bc70356180c1f740199766003400f84b5003211541d58ab102722ff200fc00d008a0b0c087801f00462fdc0d78c4b1561010629a88668047003402080450bca008c161810f00a7067c0054041803e0104038849e80830034002854d17a2155c29c801f00822ac416e8c0106460d543e1834f00a62f1c1e1800303be08747648bdb0c9e09b430f82050a21010600683231bd6127c2ab80710665007e00680450586043c5f981a1156201ec006805d17b60114161810f17e606845588ebd0006065c5fb842317a2007c0268481178e30040ed8041043901760068bf3008a0b0c08781a116a22ac202dc13902662eca02cc00505d5012e0d385f50051011602b8045163631ac0958be4808b015c635804519d204bc5f240458766003402b807516ea31ac5c7807b052e01f45a88be519be006c64480bb0172331409783e3033233a47678d7b022a18842ea8ce519d6115c23386930ca20c741fe8367031a14e40558000807f0034002842d04ce1b8a014c0050599008e00c80710045008600286e2802f001438a40138ab60032005c733000b003469b85e500b60034009800508ae015c0058d37004200a401f8017154e2f9401d8050805300341d081e4802700340028057008a002c0148d370906004c21480490742110477086b90c72012c09f802101da062c3f185f50fc1012e00680571a6e002c024810b076604c201dc05d1be22f840d18be48027003401d8d370016015c02483a10eed001601d8005042a0034002803b1a6e12b43bb40058052041c00680050aba0034014800501be0e8400980571a6e012c10283ad07660e6c1d38be5154e2f8c5f0841b000601645df81b510be18044c1405980ae0114005822d014600040f18bd68097003400280df0026058402b8029038207fc5df4005801a004c02b803b001634dc02584b9000a0122025c00d0026058401d8d37095a12440068d3700ae002c024c049007f2e3c1d7807b17c22f9400f81c71a3a2f8a009c1a7001a34dc0258344801700340b0803b008a002c03c807f034d002602b80090159002e300800d008a00a403680830ab6005c02c808100ae2f94005803f0012004c5ae87c10f8e03743e2403f801a156c041801700da016401d805717ca002c040885b007e03743bb403f801a058402b803b0aae00a40e0803f177d004e00680291a6e120c00480130bea2102041c02100190206006806d0aae10fa036c00d0aae01140148161007601b40da8081000a079c04181090f41020e01d877c8103003403fc0570ab603cc024406d801a016c02b855b177e0a5c024405b82c200ec002849080b3))) (q (ReplayFast.packedGroup 4 0xe7c1d583b100d6058401f80730016012c0e0801b0466004462a8bc91926028464a80d902da0cfc19a843b00c20fc40c88d5302b2072407881b8803b00fc005804b0022058475e803300f601f400e819f017600dc0188bc9020e0094027805c806300440ed803103fa2d8201bc01107920c2c5804031802200940418bd3006a076200ac04b002200546258c6f175a00c46364029807e002a002c005010a00a2018c43d17520252017c3c900b900b62fc857f0afa016a006c0570019009e02b829080030a8c0004025820e00c2010c06f15662a940cf8094802300dc00040078bea026a002c5f9091100060108071011e019402b8161009600040088005051203046b38ed500be352c1d780350172020402281150a8e00e40038049038e321c66085950079001e04780651a963b546b380c11d7a02440b0853d010e033c4a180070fe900160088001009600840988071125a045404980048037020c12f803c800b0244047806500ae05844be807900de2c3c5748adb04be054c00240118002012c010809100e2023c0328161003600bc03d8011006a0dc4013817d009a009449680450112140c0af4027805a018c0458b2301890096017808f00420194038804b002200d41b8801b00f614ac2c280248023015c0478065003601ec140809102c2) (q (ReplayFast.packedGroup 3 0x601f8001000e005c021809b0022000c45888a50032041c0cf8bdc8007001c002803f002e0004025809b0362000c33a8027020e002a001c01900de196c0bf400180960034014802d002e041c01f80110086006429c819f00de000c0008020801b0214003c029002e041c00b804b0f1e005c121804a8007000c6858b511655000e66781890019000604d800302c2001c01f804b005e002c00881070002003c0e0803d0245003e01f800b0022006401a819f005636f40168c028007026c00a801d07620eac1cf801b02c201d42fa803f00320704005804b005e00f4083800f049e000a00dc09b003a004c01585cb0032) (ReplayFast.packedGroup 2 0x6004c000800500b217e4002c02300030584000400382c200040018035000a007c02a4005800600d400086030149000e002804b0052005c08380088003000400380048003000401f801900a500060258011000215c400c801700de026455981070051))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21567 : (runProg 6 (evenMask 217) (s21567,get4 s21567 0) p21567).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h80 h84 h91 h94 h103 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s21567 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5027,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1074 u117 117),(R Z6154 u74 74),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1997 7),(R Z7166 u74 74),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6626,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2241,Z7512,Z2241,Z2241⟩,Z3610⟩,⟨⟨(R u12 Z444 12),(R (R Z5414 u117 117) u127 127),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u91 Z1585 91),Z6810,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2485,Z7823,Z2485,Z2485⟩,Z4083⟩,⟨⟨(R u71 Z746 71),Z5800,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,Z7017,Z1825,Z1825⟩,Z2848,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5070 u84 84) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1121,(R Z6322 u80 80),Z1121,Z1121⟩,⟨(R (R Z2077 u103 103) u120 120),Z7223,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3375⟩,⟨⟨Z293,(R Z5274 u120 120),Z293,Z293⟩,⟨(R u91 Z1372 91),(R Z6734 u74 74),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u12 Z2260 12),Z7588,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3671⟩,⟨⟨(R u12 Z552 12),(R Z5597 u127 127),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u1 Z1672 1),Z6865,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4168 u84 84)⟩,⟨⟨(R u65 Z847 65),(R (R Z5859 u117 117) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1855,(R Z7064 u74 74),Z1855,Z1855⟩,(R u57 Z2946 57),(R Z4683 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5114 u84 84) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1149 7),Z6402,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7283,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3454⟩,⟨⟨(R u71 Z327 71),Z5346,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1393 91),Z6752,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2294 u76 76),Z7689,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3756⟩,⟨⟨Z599,(R Z5669 u120 120),Z599,Z599⟩,⟨Z1734,(R Z6894 u74 74),Z1734,Z1734⟩,(R u116 Z2643 116),Z4275⟩,⟨⟨(R Z912 u84 84),Z5974,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z7086 u74 74),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5151 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1203,Z6514,Z1203,Z1203⟩,⟨Z2207,(R Z7435 u80 80),Z2207,Z2207⟩,Z3530⟩,⟨⟨(R u71 Z363 71),(R Z5379 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6774,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),Z7747,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3824⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5752 u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1788,Z6955,Z1788,Z1788⟩,(R (R u116 (R Z2715 u84 84) 116) u120 120),Z4477⟩,⟨⟨Z975,Z6058,Z975,Z975⟩,⟨Z1966,(R Z7129 u74 74),Z1966,Z1966⟩,(R u116 Z3105 116),(R Z4976 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5041 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1079,Z6190,Z1079,Z1079⟩,⟨Z2042,(R Z7193 u80 80),Z2042,Z2042⟩,Z3319⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5195,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6654,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u12 Z2246 12),Z7526,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3632⟩,⟨⟨Z459,(R Z5529 u120 120),Z459,Z459⟩,⟨Z1612,Z6815,Z1612,Z1612⟩,(R (R Z2505 u80 80) u128 128),(R Z4124 u84 84)⟩,⟨⟨(R u12 Z770 12),(R Z5814 u120 120),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1833,(R Z7042 u74 74),Z1833,Z1833⟩,(R (R (R Z2874 u103 103) u117 117) u120 120),Z4594⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5076 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1127 u94 94),(R Z6346 u80 80),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2086 57),Z7248,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3382⟩,⟨⟨Z297,(R Z5282 u120 120),Z297,Z297⟩,⟨(R u91 Z1377 91),(R Z6739 u74 74),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2271,Z7592,Z2271,Z2271⟩,Z3690⟩,⟨⟨(R u12 Z556 12),(R Z5634 u117 117),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u65 Z1695 65),Z6878,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2587 116),(R Z4182 u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z5864 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1859,(R (R Z7071 u74 74) u80 80),Z1859,Z1859⟩,(R u121 Z2951 121),(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5122 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1165 71),Z6422,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2164,(R Z7294 u80 80),Z2164,Z2164⟩,Z3472⟩,⟨⟨Z334,Z5352,Z334,Z334⟩,⟨Z1409,Z6756,Z1409,Z1409⟩,⟨(R (R u109 Z2342 109) u125 125),Z7698,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3776⟩,⟨⟨(R u109 Z629 109),(R Z5679 u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1752,(R Z6898 u74 74),Z1752,Z1752⟩,(R u116 Z2647 116),(R Z4303 u120 120)⟩,⟨⟨Z921,Z5990,Z921,Z921⟩,⟨Z1931,(R Z7091 u74 74),Z1931,Z1931⟩,(R u57 Z3021 57),(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5162 u84 84) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1210,Z6542,Z1210,Z1210⟩,⟨Z2220,(R Z7446 u80 80),Z2220,Z2220⟩,Z3545⟩,⟨⟨(R u71 Z370 71),Z5388,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1487,(R Z6783 u80 80),Z1487,Z1487⟩,⟨Z2426,Z7759,Z2426,Z2426⟩,Z3854⟩,⟨⟨(R u7 Z707 7),(R Z5760 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1799,Z6978,Z1799,Z1799⟩,(R (R Z2741 u54 54) u61 61),(R Z4499 u117 117)⟩,⟨⟨Z982,Z6082,Z982,Z982⟩,⟨Z1974,(R Z7137 u74 74),Z1974,Z1974⟩,(R u126 Z3204 126),(R Z4988 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5056 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6214,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2052,(R Z7198 u80 80),Z2052,Z2052⟩,Z3328⟩,⟨⟨Z267,Z5206,Z267,Z267⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6713 u74 74),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u12 Z2252 12),Z7535,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3644⟩,⟨⟨(R u91 Z535 91),(R Z5571 u127 127),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6835,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u57 Z2518 57),(R Z4143 u84 84)⟩,⟨⟨Z811,(R Z5842 u127 127),Z811,Z811⟩,⟨Z1846,(R Z7046 u74 74),Z1846,Z1846⟩,(R u64 Z2886 64),Z4650⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5081 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),Z6366,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z7254,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3388⟩,⟨⟨(R u7 Z316 7),(R Z5302 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1384 91),(R Z6743 u74 74),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2279,Z7597,Z2279,Z2279⟩,Z3708⟩,⟨⟨(R u12 Z560 12),(R Z5642 u127 127),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u65 Z1704 65),(R (R Z6886 u74 74) u80 80),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z2598 116),Z4210⟩,⟨⟨Z875,(R (R Z5869 u117 117) u120 120),Z875,Z875⟩,⟨(R u116 Z1863 116),(R (R Z7075 u74 74) u80 80),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z2956 121),(R Z4722 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5127 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1172 71),Z6438,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2186 u74 74),(R Z7398 u80 80),(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3501⟩,⟨⟨(R u7 Z338 7),Z5363,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u12 Z1414 12),Z6760,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7733,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3783⟩,⟨⟨Z652,(R Z5698 u117 117),Z652,Z652⟩,⟨Z1760,Z6919,Z1760,Z1760⟩,Z2655,Z4422⟩,⟨⟨(R Z942 u27 27),Z6006,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1951,(R Z7102 u74 74),Z1951,Z1951⟩,(R u121 Z3046 121),Z4940⟩⟩,⟨⟨⟨Z164,(R Z5176 u84 84),Z164,Z164⟩,⟨(R (R Z1233 u84 84) u120 120),Z6570,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2226,(R Z7469 u80 80),Z2226,Z2226⟩,Z3564⟩,⟨⟨(R u1 Z395 1),Z5401,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6789 u80 80),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u109 Z2440 109),Z7769,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3863⟩,⟨⟨(R u7 Z716 7),(R Z5773 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1815,Z6994,Z1815,Z1815⟩,(R u126 Z2816 126),Z4531⟩,⟨⟨(R Z996 u52 52),(R Z6114 u74 74),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u7 Z1984 7),(R Z7145 u74 74),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3231,(R Z5001 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5066 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1106,(R Z6306 u80 80),Z1106,Z1106⟩,⟨Z2067,Z7211,Z2067,Z2067⟩,Z3357⟩,⟨⟨Z271,Z5241,Z271,Z271⟩,⟨(R (R Z1340 u74 74) u94 94),Z6721,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2256,Z7568,Z2256,Z2256⟩,Z3651⟩,⟨⟨(R u12 Z548 12),(R Z5586 u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6841,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,(R u121 Z2548 121),(R Z4154 u84 84)⟩,⟨⟨(R u1 Z827 1),(R Z5853 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 Z1850 116),(R Z7054 u74 74),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u57 Z2939 57),Z4667⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5086 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1143 7),Z6382,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7261,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3439⟩,⟨⟨(R u71 Z320 71),(R (R Z5311 u120 120) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1389 91),Z6748,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2290 u76 76),Z7645,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3715⟩,⟨⟨(R u12 Z564 12),(R Z5650 u120 120),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1724,(R Z6890 u74 74),Z1724,Z1724⟩,Z2613,(R Z4239 u117 117)⟩,⟨⟨Z887,Z5954,Z887,Z887⟩,⟨(R Z1893 u45 45),(R (R Z7081 u74 74) u80 80),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u121 Z2963 121),(R (R Z4727 u120 120) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z5137 u84 84) u127 127),Z88,Z88⟩,⟨Z1193,Z6498,Z1193,Z1193⟩,⟨Z2194,(R Z7413 u80 80),Z2194,Z2194⟩,Z3509⟩,⟨⟨(R u7 Z342 7),Z5375,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1433,Z6766,Z1433,Z1433⟩,⟨(R u126 Z2388 126),Z7740,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3808⟩,⟨⟨Z663,(R (R Z5706 u120 120) u127 127),Z663,Z663⟩,⟨Z1764,(R Z6933 u80 80),Z1764,Z1764⟩,(R u116 Z2695 116),(R Z4459 u120 120)⟩,⟨⟨(R Z966 u84 84),Z6026,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1957,(R Z7119 u74 74),Z1957,Z1957⟩,(R u121 (R u91 Z3059 91) 121),(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5182 u84 84) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6602,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2237,Z7490,Z2237,Z2237⟩,Z3570⟩,⟨⟨(R u65 Z428 65),(R Z5407 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1580 91),Z6796,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2461,Z7778,Z2461,Z2461⟩,Z3881⟩,⟨⟨(R u7 Z723 7),(R Z5786 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1819,Z7002,Z1819,Z1819⟩,Z2826,Z4548⟩,⟨⟨Z1051,(R Z6134 u74 74),Z1051,Z1051⟩,⟨(R u7 Z1992 7),(R Z7154 u74 74),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u64 (R u62 Z3268 62) 64),(R Z5017 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5036,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1075 u117 117),(R Z6166 u74 74),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2030,(R Z7169 u74 74),Z2030,Z2030⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5190 u84 84) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1279 121),Z6634,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z7518,Z2242,Z2242⟩,Z3611⟩,⟨⟨(R u12 Z452 12),(R Z5415 u120 120),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1603 u127 127),Z6811,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2491,Z7827,Z2491,Z2491⟩,Z4094⟩,⟨⟨(R u71 Z748 71),(R Z5804 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1827,(R (R Z7038 u74 74) u80 80),Z1827,Z1827⟩,Z2850,(R Z4579 u120 120)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5071 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1123 u94 94),(R Z6330 u80 80),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2078 u103 103),Z7237,(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z3376⟩,⟨⟨Z294,Z5275,Z294,Z294⟩,⟨(R u91 Z1373 91),(R Z6735 u74 74),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u12 Z2261 12),Z7589,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3675⟩,⟨⟨(R u12 Z553 12),(R Z5614 u120 120),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1689 65),Z6866,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2584 u52 52) u58 58),(R Z4172 u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5860 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1856 116),(R Z7067 u74 74),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u57 Z2947 57),Z4686⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5118 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1158 71),Z6406,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7284,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3456⟩,⟨⟨(R u71 Z328 71),(R Z5349 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1394,Z6753,Z1394,Z1394⟩,⟨(R u109 Z2332 109),Z7690,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3757⟩,⟨⟨(R Z621 u45 45),Z5670,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1735,(R Z6895 u74 74),Z1735,Z1735⟩,(R u116 Z2644 116),Z4278⟩,⟨⟨(R Z913 u84 84),Z5978,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1924,(R Z7087 u74 74),Z1924,Z1924⟩,(R u126 (R u121 Z2998 121) 126),(R Z4905 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5154 u84 84) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1205,Z6518,Z1205,Z1205⟩,⟨Z2209,(R Z7440 u80 80),Z2209,Z2209⟩,Z3531⟩,⟨⟨(R u71 Z364 71),Z5380,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6779 u80 80),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,Z7748,Z2401,Z2401⟩,Z3830⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5754,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1789,Z6961,Z1789,Z1789⟩,(R (R u116 (R Z2717 u84 84) 116) u120 120),Z4478⟩,⟨⟨Z976,Z6062,Z976,Z976⟩,⟨Z1968,(R Z7130 u74 74),Z1968,Z1968⟩,(R u116 Z3106 116),(R Z4978 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5046 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,Z6194,Z1088,Z1088⟩,⟨Z2044,(R Z7194 u80 80),Z2044,Z2044⟩,Z3321⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5196,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6670,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u12 Z2249 12),Z7531,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3633⟩,⟨⟨Z493,(R Z5531 u127 127),Z493,Z493⟩,⟨Z1614,Z6819,Z1614,Z1614⟩,(R (R Z2506 u80 80) u128 128),(R Z4128 u84 84)⟩,⟨⟨(R u12 Z771 12),(R (R Z5815 u120 120) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1836,(R Z7043 u74 74),Z1836,Z1836⟩,(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R Z4610 u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5077 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1128 u94 94),Z6350,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2112 121),Z7249,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3384⟩,⟨⟨(R u7 Z306 7),Z5292,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1378 91),(R Z6740 u74 74),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2273,Z7593,Z2273,Z2273⟩,Z3691⟩,⟨⟨(R u12 Z557 12),(R Z5635 u120 120),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1698 65),Z6880,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2589 116),(R Z4184 u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5866 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1860 116),(R (R Z7072 u74 74) u80 80),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2952 121),(R (R Z4711 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5124 u84 84) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1167 71),Z6426,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2173,(R Z7297 u80 80),Z2173,Z2173⟩,Z3488⟩,⟨⟨(R u7 Z335 7),Z5353,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u12 Z1410 12),Z6757,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R (R u109 Z2344 109) u125 125),Z7700,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3778⟩,⟨⟨(R u109 Z635 109),(R Z5690 u120 120),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1755,(R Z6900 u74 74),Z1755,Z1755⟩,(R u116 Z2648 116),Z4308⟩,⟨⟨(R Z938 u27 27),Z5994,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1937,(R Z7094 u74 74),Z1937,Z1937⟩,(R u57 Z3029 57),Z4921⟩⟩,⟨⟨⟨Z141,(R (R Z5164 u84 84) u127 127),Z141,Z141⟩,⟨Z1222,Z6550,Z1222,Z1222⟩,⟨Z2222,(R Z7448 u80 80),Z2222,Z2222⟩,Z3547⟩,⟨⟨(R Z386 u80 80),(R Z5389 u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1490,(R Z6785 u80 80),Z1490,Z1490⟩,⟨(R u109 Z2428 109),Z7760,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3858⟩,⟨⟨(R u7 Z710 7),Z5768,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1805,Z6983,Z1805,Z1805⟩,(R (R Z2743 u54 54) u61 61),(R Z4503 u120 120)⟩,⟨⟨Z984,Z6098,Z984,Z984⟩,⟨Z1975,(R Z7138 u74 74),Z1975,Z1975⟩,(R u126 Z3205 126),(R Z4990 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5060 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6218,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2053,(R Z7199 u80 80),Z2053,Z2053⟩,Z3351⟩,⟨⟨Z268,(R Z5207 u127 127),Z268,Z268⟩,⟨Z1316,Z6714,Z1316,Z1316⟩,⟨Z2253,Z7542,Z2253,Z2253⟩,Z3645⟩,⟨⟨(R u91 Z538 91),Z5575,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6836,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,(R u121 Z2535 121),(R Z4144 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5850 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1847 116),(R Z7048 u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u64 Z2887 64),(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5082 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1137 7),Z6370,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7257,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3390⟩,⟨⟨(R u7 Z317 7),(R Z5304 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1386 91),(R Z6744 u74 74),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2280,Z7598,Z2280,Z2280⟩,Z3710⟩,⟨⟨(R u12 Z561 12),(R Z5644 u120 120),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1712,(R Z6887 u74 74),Z1712,Z1712⟩,(R u116 Z2599 116),Z4211⟩,⟨⟨Z877,(R (R (R Z5870 u117 117) u120 120) u127 127),Z877,Z877⟩,⟨(R u116 Z1864 116),(R (R Z7077 u74 74) u80 80),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u121 Z2957 121),(R Z4723 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5128 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1174 71),Z6446,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2187 u74 74),(R Z7400 u80 80),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3503⟩,⟨⟨(R u7 Z339 7),Z5371,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1421 91),Z6761,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7734,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3801⟩,⟨⟨Z653,(R Z5701 u127 127),Z653,Z653⟩,⟨Z1761,Z6922,Z1761,Z1761⟩,Z2657,Z4425⟩,⟨⟨(R Z943 u27 27),Z6010,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1953,(R Z7103 u74 74),Z1953,Z1953⟩,(R u121 Z3047 121),Z4943⟩⟩,⟨⟨⟨Z180,(R (R Z5177 u84 84) u127 127),Z180,Z180⟩,⟨(R (R Z1234 u84 84) u120 120),Z6574,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2230,(R Z7470 u80 80),Z2230,Z2230⟩,Z3566⟩,⟨⟨(R u1 Z398 1),(R Z5402 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1499 u125 125),(R Z6790 u80 80),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2452 u103 103) u127 127),Z7771,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3866⟩,⟨⟨(R u7 Z719 7),Z5777,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1816 u103 103),Z6995,(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u126 Z2818 126),(R Z4539 u117 117)⟩,⟨⟨Z1023,(R Z6118 u74 74),Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R Z7147 u74 74),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u64 (R u62 Z3265 62) 64),Z5002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5067 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,(R Z6310 u80 80),Z1108,Z1108⟩,⟨Z2069,Z7217,Z2069,Z2069⟩,Z3359⟩,⟨⟨Z287,Z5242,Z287,Z287⟩,⟨(R u91 Z1368 91),(R Z6731 u74 74),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u12 Z2257 12),Z7578,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3656⟩,⟨⟨(R u12 Z549 12),Z5587,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1659,Z6843,Z1659,Z1659⟩,(R Z2556 u117 117),(R Z4162 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z5854 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1852 116),(R Z7055 u74 74),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u57 Z2940 57),(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5087 u84 84) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1145 7),Z6386,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2145,Z7267,Z2145,Z2145⟩,Z3441⟩,⟨⟨(R u71 Z321 71),(R Z5312 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1390 91),(R Z6749 u80 80),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2291 u76 76),Z7656,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3716⟩,⟨⟨(R u12 Z565 12),(R (R Z5651 u120 120) u127 127),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1726,(R Z6891 u74 74),Z1726,Z1726⟩,Z2632,(R Z4243 u120 120)⟩,⟨⟨Z897,(R Z5958 u74 74),Z897,Z897⟩,⟨Z1894,(R Z7082 u74 74),Z1894,Z1894⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4728 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5138 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1195,Z6502,Z1195,Z1195⟩,⟨Z2196,(R Z7416 u80 80),Z2196,Z2196⟩,Z3512⟩,⟨⟨(R u7 Z343 7),Z5376,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1446 u76 76) u84 84),Z6769,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u126 Z2390 126),Z7741,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3809⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5707 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1771,(R Z6936 u80 80),Z1771,Z1771⟩,(R u116 Z2700 116),(R Z4466 u127 127)⟩,⟨⟨Z971,(R Z6030 u74 74),Z971,Z971⟩,⟨Z1961,(R Z7123 u74 74),Z1961,Z1961⟩,(R u121 (R u91 Z3060 91) 121),(R Z4949 u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5183 u84 84) u117 117),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u121 Z1268 121),Z6606,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2238,Z7491,Z2238,Z2238⟩,Z3589⟩,⟨⟨(R u65 Z430 65),(R Z5409 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1581,Z6802,Z1581,Z1581⟩,⟨Z2463,Z7783,Z2463,Z2463⟩,(R Z3903 u84 84)⟩,⟨⟨(R u7 Z725 7),(R (R Z5787 u120 120) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1820,Z7004,Z1820,Z1820⟩,Z2827,(R Z4551 u127 127)⟩,⟨⟨Z1070,(R Z6138 u74 74),Z1070,Z1070⟩,⟨(R u7 Z1993 7),(R Z7158 u74 74),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u64 (R u62 Z3275 62) 64),(R Z5018 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5038 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,(R Z6174 u80 80),Z1076,Z1076⟩,⟨Z2038,(R Z7191 u80 80),Z2038,Z2038⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5191 u84 84) u120 120) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1280 121),Z6638,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2244,Z7522,Z2244,Z2244⟩,Z3613⟩,⟨⟨(R u12 Z453 12),(R (R Z5416 u120 120) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1606,Z6813,Z1606,Z1606⟩,(R (R Z2503 u80 80) u128 128),(R Z4119 u127 127)⟩,⟨⟨(R u71 Z749 71),Z5805,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1829,(R Z7039 u74 74),Z1829,Z1829⟩,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z4582⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5072 u84 84) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1124 u94 94),(R Z6334 u80 80),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2079 u103 103) u120 120),Z7239,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3378⟩,⟨⟨Z295,(R Z5276 u127 127),Z295,Z295⟩,⟨(R u91 Z1374 91),(R Z6737 u74 74),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u12 Z2262 12),Z7590,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3677⟩,⟨⟨(R u12 Z554 12),(R Z5616 u127 127),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u65 Z1692 65),Z6874,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2585 u54 54) u58 58),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u65 Z851 65),(R (R Z5861 u120 120) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1857,(R (R Z7068 u74 74) u80 80),Z1857,Z1857⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5120 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1161 71),Z6410,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7287,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3469⟩,⟨⟨(R u71 Z330 71),Z5350,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u12 Z1406 12),Z6754,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u109 Z2334 109),Z7692,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3763⟩,⟨⟨(R Z625 u45 45),(R Z5671 u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1746,(R Z6896 u74 74),Z1746,Z1746⟩,(R u116 Z2645 116),Z4279⟩,⟨⟨(R Z914 u84 84),Z5982,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1925,(R Z7088 u74 74),Z1925,Z1925⟩,(R u57 Z3019 57),(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5156 u84 84) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1206,Z6530,Z1206,Z1206⟩,⟨Z2210,(R Z7444 u80 80),Z2210,Z2210⟩,Z3533⟩,⟨⟨(R u71 Z366 71),(R Z5381 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1484,(R Z6780 u80 80),Z1484,Z1484⟩,⟨(R Z2423 u45 45),Z7749,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3833⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),(R Z5758 u120 120),(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨Z1790,Z6962,Z1790,Z1790⟩,(R (R u116 (R Z2718 u84 84) 116) u120 120),Z4485⟩,⟨⟨Z978,Z6066,Z978,Z978⟩,⟨Z1969,(R Z7132 u74 74),Z1969,Z1969⟩,(R u116 Z3117 116),Z4981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5054 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6202,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2047,(R Z7195 u80 80),Z2047,Z2047⟩,Z3322⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5201,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1312 u58 58),Z6686,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2250,Z7532,Z2250,Z2250⟩,Z3635⟩,⟨⟨(R u12 Z500 12),Z5549,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1623,Z6828,Z1623,Z1623⟩,(R u57 Z2509 57),(R Z4136 u84 84)⟩,⟨⟨(R u12 Z777 12),(R Z5816 u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1843 u52 52),(R Z7044 u74 74),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R (R (R Z2876 u103 103) u120 120) u127 127),Z4614⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5078 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,Z6358,Z1129,Z1129⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7250,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3385⟩,⟨⟨(R u7 Z309 7),(R Z5300 u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u91 Z1379 91),(R Z6741 u74 74),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2274,Z7594,Z2274,Z2274⟩,Z3696⟩,⟨⟨(R u12 Z558 12),(R Z5637 u127 127),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u65 Z1700 65),(R Z6884 u74 74),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2590 116),(R (R Z4187 u84 84) u127 127)⟩,⟨⟨Z859,(R (R Z5867 u120 120) u127 127),Z859,Z859⟩,⟨(R u116 Z1861 116),(R (R Z7073 u74 74) u80 80),(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u121 Z2953 121),(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5125 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1169 71),Z6430,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2183,(R Z7300 u80 80),Z2183,Z2183⟩,Z3498⟩,⟨⟨(R u7 Z336 7),(R Z5360 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u12 Z1411 12),Z6758,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7701,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3780⟩,⟨⟨(R u109 Z641 109),Z5691,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1758,Z6908,Z1758,Z1758⟩,(R u116 Z2649 116),(R Z4311 u127 127)⟩,⟨⟨Z940,Z5998,Z940,Z940⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7097 u74 74),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z3030 57),Z4931⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5172 u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6554,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2224,(R Z7453 u80 80),Z2224,Z2224⟩,Z3550⟩,⟨⟨Z387,Z5397,Z387,Z387⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6786 u80 80),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u109 Z2431 109),Z7762,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3859⟩,⟨⟨(R u7 Z713 7),(R Z5771 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1813 u103 103),Z6992,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R (R Z2744 u54 54) u61 61),Z4518⟩,⟨⟨Z987,(R Z6102 u74 74),Z987,Z987⟩,⟨Z1976,(R Z7140 u74 74),Z1976,Z1976⟩,(R u126 Z3207 126),Z4993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5063 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1103,(R Z6294 u80 80),Z1103,Z1103⟩,⟨Z2054,Z7204,Z2054,Z2054⟩,Z3352⟩,⟨⟨Z269,Z5237,Z269,Z269⟩,⟨(R (R Z1337 u74 74) u94 94),Z6715,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2254,Z7548,Z2254,Z2254⟩,Z3647⟩,⟨⟨(R Z541 u76 76),(R Z5584 u120 120),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6839,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R u121 Z2541 121),(R Z4147 u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R Z5851 u120 120) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1848,(R Z7049 u74 74),Z1848,Z1848⟩,Z2888,(R Z4663 u120 120)⟩⟩,⟨⟨⟨Z35,(R Z5083 u84 84),Z35,Z35⟩,⟨(R u7 Z1139 7),Z6374,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),Z7258,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3425⟩,⟨⟨(R u71 Z318 71),(R Z5308 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1387 91),(R Z6745 u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2282,Z7600,Z2282,Z2282⟩,Z3712⟩,⟨⟨(R u12 Z562 12),(R Z5646 u127 127),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1720,(R Z6888 u74 74),Z1720,Z1720⟩,(R u116 Z2602 116),Z4226⟩,⟨⟨Z879,(R (R Z5871 u117 117) u127 127),Z879,Z879⟩,⟨Z1866,(R (R Z7078 u74 74) u80 80),Z1866,Z1866⟩,(R u121 Z2961 121),(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5132 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1175 71),Z6450,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2188 u74 74),(R Z7407 u80 80),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3505⟩,⟨⟨(R u7 Z340 7),(R Z5372 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1424 91),Z6763,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7736,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3805⟩,⟨⟨Z654,(R (R Z5704 u117 117) u127 127),Z654,Z654⟩,⟨Z1762,Z6925,Z1762,Z1762⟩,Z2665,Z4448⟩,⟨⟨(R u91 Z958 91),Z6014,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1954,(R Z7113 u74 74),Z1954,Z1954⟩,(R u121 (R u91 Z3048 91) 121),Z4946⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5180 u84 84) u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1235,Z6582,Z1235,Z1235⟩,⟨Z2233,(R Z7479 u80 80),Z2233,Z2233⟩,Z3568⟩,⟨⟨(R u65 Z424 65),(R Z5405 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,Z6793,Z1553,Z1553⟩,⟨Z2454,Z7772,Z2454,Z2454⟩,Z3868⟩,⟨⟨(R u7 Z720 7),(R Z5778 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1817 u103 103),Z6996,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R Z2821 u117 117) u120 120),(R Z4542 u120 120)⟩,⟨⟨Z1032,(R Z6126 u74 74),Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R Z7148 u74 74),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u64 (R u62 Z3266 62) 64),Z5015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5068 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R Z6314 u80 80),Z1114,Z1114⟩,⟨Z2071,Z7218,Z2071,Z2071⟩,Z3372⟩,⟨⟨Z288,(R Z5246 u127 127),Z288,Z288⟩,⟨(R u91 Z1369 91),(R Z6732 u74 74),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u12 Z2258 12),Z7584,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3663⟩,⟨⟨(R u12 Z550 12),Z5591,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u1 Z1663 1),Z6845,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2560,(R Z4164 u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5856 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1853,(R Z7058 u74 74),Z1853,Z1853⟩,(R u57 Z2941 57),(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5102 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1146 7),Z6390,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,Z7273,Z2151,Z2151⟩,Z3443⟩,⟨⟨(R u71 Z324 71),Z5328,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1391 91),Z6750,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2292 u76 76),Z7681,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3750⟩,⟨⟨(R u12 Z566 12),(R Z5652 u127 127),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1729,(R Z6892 u74 74),Z1729,Z1729⟩,(R u116 Z2640 116),(R Z4251 u127 127)⟩,⟨⟨Z909,Z5962,Z909,Z909⟩,⟨(R Z1895 u45 45),(R Z7084 u74 74),(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5142 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1197,Z6506,Z1197,Z1197⟩,⟨Z2198,(R Z7419 u80 80),Z2198,Z2198⟩,Z3522⟩,⟨⟨(R u7 Z344 7),Z5377,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1447,Z6770,Z1447,Z1447⟩,⟨(R u126 Z2391 126),Z7742,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3822⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),(R Z5750 u120 120),(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z1773,(R Z6939 u80 80),Z1773,Z1773⟩,(R u116 Z2706 116),(R Z4467 u127 127)⟩,⟨⟨Z972,Z6034,Z972,Z972⟩,⟨Z1962,(R Z7124 u74 74),Z1962,Z1962⟩,Z3071,Z4950⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5184 u84 84) u120 120),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6610,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2239,Z7497,Z2239,Z2239⟩,Z3594⟩,⟨⟨(R u65 Z431 65),(R Z5411 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1582,Z6807,Z1582,Z1582⟩,⟨Z2472,Z7787,Z2472,Z2472⟩,Z3947⟩,⟨⟨(R u71 Z742 71),(R Z5788 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,Z7005,Z1822,Z1822⟩,Z2830,Z4562⟩,⟨⟨(R Z1072 u117 117),(R Z6142 u74 74),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1995 7),(R Z7163 u74 74),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u64 (R u62 Z3276 62) 64),Z5019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5039 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,Z6178,Z1077,Z1077⟩,⟨Z2041,(R Z7192 u80 80),Z2041,Z2041⟩,Z3318⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5192 u84 84) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1288,Z6650,Z1288,Z1288⟩,⟨Z2245,Z7523,Z2245,Z2245⟩,Z3620⟩,⟨⟨(R u12 Z456 12),(R Z5417 u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1611,Z6814,Z1611,Z1611⟩,(R (R Z2504 u80 80) u128 128),(R Z4123 u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z5810 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,(R Z7040 u74 74),Z1831,Z1831⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4587 u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5075 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1126 u94 94),(R Z6338 u80 80),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2081 u103 103) u120 120),Z7244,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3380⟩,⟨⟨Z296,Z5279,Z296,Z296⟩,⟨(R u91 Z1375 91),(R Z6738 u74 74),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2269,Z7591,Z2269,Z2269⟩,Z3689⟩,⟨⟨(R u12 Z555 12),(R Z5622 u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1694 65),Z6875,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4180 u84 84) u120 120)⟩,⟨⟨(R u65 Z853 65),(R Z5862 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1858 116),(R (R Z7069 u74 74) u80 80),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u121 Z2949 121),(R Z4699 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5121 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1163 71),Z6418,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2163,(R Z7293 u80 80),Z2163,Z2163⟩,Z3470⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z5351 u127 127),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u12 Z1408 12),Z6755,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u109 Z2336 109),Z7697,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3775⟩,⟨⟨Z628,(R Z5677 u120 120),Z628,Z628⟩,⟨Z1749,(R Z6897 u74 74),Z1749,Z1749⟩,(R u116 Z2646 116),Z4286⟩,⟨⟨(R Z916 u84 84),Z5986,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1928,(R Z7090 u74 74),Z1928,Z1928⟩,(R u57 Z3020 57),(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5158 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1207,Z6538,Z1207,Z1207⟩,⟨Z2219,(R Z7445 u80 80),Z2219,Z2219⟩,Z3534⟩,⟨⟨(R u71 Z367 71),(R Z5387 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1485,(R Z6782 u80 80),Z1485,Z1485⟩,⟨(R Z2425 u45 45),Z7753,(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3840⟩,⟨⟨Z705,Z5759,Z705,Z705⟩,⟨Z1791,Z6965,Z1791,Z1791⟩,Z2735,Z4486⟩,⟨⟨Z981,Z6074,Z981,Z981⟩,⟨Z1971,(R Z7134 u74 74),Z1971,Z1971⟩,(R Z3120 u128 128),(R Z4987 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5055 u120 120) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6206,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2049,(R Z7197 u80 80),Z2049,Z2049⟩,Z3326⟩,⟨⟨Z247,(R Z5205 u120 120),Z247,Z247⟩,⟨(R (R Z1313 u30 30) u58 58),Z6698,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u12 Z2251 12),Z7534,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3642⟩,⟨⟨(R Z519 u27 27),(R Z5569 u120 120),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1637,Z6829,Z1637,Z1637⟩,(R u57 Z2512 57),(R Z4138 u84 84)⟩,⟨⟨Z782,(R Z5840 u120 120),Z782,Z782⟩,⟨Z1845,(R Z7045 u74 74),Z1845,Z1845⟩,(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z4618 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5079 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1132 7),Z6362,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z7252,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3386⟩,⟨⟨(R u7 Z315 7),Z5301,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z1381 91),(R Z6742 u74 74),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2276,Z7596,Z2276,Z2276⟩,Z3707⟩,⟨⟨(R u12 Z559 12),(R Z5640 u120 120),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1701 65),(R Z6885 u74 74),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2593,(R (R Z4188 u84 84) u127 127)⟩,⟨⟨Z864,(R Z5868 u127 127),Z864,Z864⟩,⟨Z1862,(R (R Z7074 u74 74) u80 80),Z1862,Z1862⟩,(R u121 Z2955 121),(R (R Z4719 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5126 u84 84) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1171 71),Z6434,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2185 u74 74),Z7322,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3500⟩,⟨⟨(R u7 Z337 7),(R Z5362 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u12 Z1413 12),Z6759,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7729,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3782⟩,⟨⟨Z646,(R Z5692 u127 127),Z646,Z646⟩,⟨Z1759,Z6918,Z1759,Z1759⟩,Z2652,Z4383⟩,⟨⟨(R Z941 u27 27),Z6002,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7098 u74 74),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3032 57),Z4939⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5175 u84 84) u120 120),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6558,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2225,(R Z7457 u80 80),Z2225,Z2225⟩,Z3563⟩,⟨⟨(R u1 Z392 1),(R Z5400 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6788 u80 80),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2434,Z7763,Z2434,Z2434⟩,Z3861⟩,⟨⟨(R u7 Z714 7),Z5772,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1814 u103 103),Z6993,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u126 Z2815 126),Z4530⟩,⟨⟨(R Z994 u52 52),(R (R Z6110 u74 74) u80 80),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u7 Z1981 7),(R Z7141 u74 74),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z5000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5064 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1105,(R Z6298 u80 80),Z1105,Z1105⟩,⟨Z2055,Z7206,Z2055,Z2055⟩,Z3353⟩,⟨⟨Z270,Z5238,Z270,Z270⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z6716 u80 80),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u12 Z2255 12),Z7557,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3649⟩,⟨⟨(R u12 Z547 12),(R (R Z5585 u120 120) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6840,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u121 Z2542 121),(R Z4150 u84 84)⟩,⟨⟨(R u1 Z825 1),(R Z5852 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1849,(R Z7050 u74 74),Z1849,Z1849⟩,(R u64 Z2898 64),Z4666⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5085 u84 84) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1141 7),Z6378,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7260,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3427⟩,⟨⟨(R u71 Z319 71),(R Z5310 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1388 91),(R Z6747 u74 74),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2285,Z7601,Z2285,Z2285⟩,Z3713⟩,⟨⟨(R u12 Z563 12),(R (R Z5647 u117 117) u120 120),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1723,(R Z6889 u74 74),Z1723,Z1723⟩,Z2611,Z4231⟩,⟨⟨Z882,(R (R Z5872 u120 120) u127 127),Z882,Z882⟩,⟨Z1871,(R (R Z7079 u74 74) u80 80),Z1871,Z1871⟩,(R u121 Z2962 121),(R (R Z4726 u120 120) u127 127)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z5135 u84 84) u120 120),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1182,Z6494,Z1182,Z1182⟩,⟨Z2189,(R Z7412 u80 80),Z2189,Z2189⟩,Z3506⟩,⟨⟨(R u7 Z341 7),Z5373,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1427 91),(R Z6764 u80 80),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2386 126),Z7737,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3806⟩,⟨⟨Z657,(R Z5705 u120 120),Z657,Z657⟩,⟨Z1763,(R Z6932 u80 80),Z1763,Z1763⟩,(R u116 Z2694 116),(R Z4458 u120 120)⟩,⟨⟨(R u91 Z961 91),Z6018,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1956,(R Z7118 u74 74),Z1956,Z1956⟩,(R u121 Z3058 121),Z4947⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5181 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u57 Z1242 57),Z6586,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2236,(R Z7483 u80 80),Z2236,Z2236⟩,Z3569⟩,⟨⟨(R u65 Z427 65),Z5406,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1574 u27 27),Z6795,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2459,Z7777,Z2459,Z2459⟩,Z3875⟩,⟨⟨(R u7 Z722 7),(R Z5784 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,Z7001,Z1818,Z1818⟩,Z2825,(R Z4543 u120 120)⟩,⟨⟨Z1049,(R Z6130 u74 74),Z1049,Z1049⟩,⟨(R u7 Z1990 7),(R Z7153 u74 74),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u64 (R u62 Z3267 62) 64),Z5016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5069 u84 84) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1118,(R Z6318 u80 80),Z1118,Z1118⟩,⟨Z2074,Z7220,Z2074,Z2074⟩,Z3373⟩,⟨⟨Z289,Z5271,Z289,Z289⟩,⟨(R u91 Z1370 91),(R (R Z6733 u74 74) u80 80),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2259,Z7585,Z2259,Z2259⟩,Z3665⟩,⟨⟨(R u12 Z551 12),(R Z5595 u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u1 Z1666 1),Z6847,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4167 u84 84)⟩,⟨⟨(R u65 Z845 65),(R (R Z5857 u117 117) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1854 116),(R Z7061 u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u57 Z2945 57),(R Z4682 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5112 u84 84) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1148 7),Z6398,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7274,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3446⟩,⟨⟨(R u71 Z325 71),Z5345,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1392 91),Z6751,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2293 u76 76),Z7688,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3754⟩,⟨⟨(R u12 Z569 12),Z5665,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1732,(R Z6893 u74 74),Z1732,Z1732⟩,(R u116 Z2642 116),Z4274⟩,⟨⟨(R Z911 u84 84),(R Z5970 u80 80),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1897 u45 45),(R Z7085 u74 74),(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5150 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1200,Z6510,Z1200,Z1200⟩,⟨Z2204,(R Z7433 u80 80),Z2204,Z2204⟩,Z3527⟩,⟨⟨(R u71 Z361 71),(R Z5378 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1461,Z6772,Z1461,Z1461⟩,⟨(R u126 Z2393 126),Z7743,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3823⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R (R Z5751 u120 120) u127 127),(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨Z1787,Z6950,Z1787,Z1787⟩,(R (R u116 (R Z2714 u84 84) 116) u120 120),Z4474⟩,⟨⟨Z973,Z6050,Z973,Z973⟩,⟨Z1963,(R Z7128 u74 74),Z1963,Z1963⟩,(R (R Z3095 u52 52) u58 58),(R Z4951 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5187 u84 84) u117 117) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6614,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2240,Z7508,Z2240,Z2240⟩,Z3595⟩,⟨⟨(R Z436 u74 74),(R (R Z5412 u117 117) u120 120),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u91 Z1584 91),Z6808,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2481,Z7793,Z2481,Z2481⟩,Z4067⟩,⟨⟨(R u71 Z745 71),Z5796,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,Z7006,Z1823,Z1823⟩,Z2836,Z4566⟩,⟨⟨(R Z1073 u117 117),(R Z6150 u74 74),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1996 7),(R Z7164 u74 74),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u64 (R u62 Z3277 62) 64),(R Z5020 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21567 ok21567)
