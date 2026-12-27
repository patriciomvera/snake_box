import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s41181 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309873) (lf 57349) (lf 57349)) (node (lf 15369347235) (lf 963864884028997672) (lf 15369347235) (lf 15369347235)) (node (lf 57730333745161) (lf 12885639232) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755045) (lf 6124985642184786214924) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918820095555379332) (lf 3178861) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1062946280693907596) (lf 737320) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396716473472877428752) (lf 8412670172889455689804) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 16175177963) (lf 828755801064947750) (lf 16175177963) (lf 16175177963))) (node (node (lf 14295474325) (lf 13690830859) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669463) (lf 8412670155297269645356) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509781) (lf 9150639019429028773972) (lf 123709622509781) (lf 123709622509781)) (lf 2023635)) (node (node (lf 121506840682651) (lf 8265006121918684200988) (lf 121506840682651) (lf 121506840682651)) (node (lf 13624713411) (lf 8486457137089800208438) (lf 13624713411) (lf 13624713411)) (node (lf 6510321753) (lf 9150666053121420951658) (lf 6510321753) (lf 6510321753)) (lf 3178761))) (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 12214255656) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 113813212455107) (lf 9150666030031676768320) (lf 113813212455107) (lf 113813212455107)) (node (lf 66528037642281) (lf 8560036924712169029644) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113261375897744) (lf 3473785) (lf 113261375897744) (lf 113261375897744)) (node (lf 11745452199) (lf 1080992560946429992) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 1117004865827717196) (lf 48933972254741) (lf 48933972254741)) (node (lf 110620845065368920025317422) (lf 1044936280029069354) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805764245) (lf 15704342535) (lf 10805764245) (lf 10805764245)) (node (lf 16711688377) (lf 11543461932) (lf 16711688377) (lf 16711688377)) (node (lf 16711950553) (lf 125358687682646) (lf 16711950553) (lf 16711950553)) (lf 16577781975)) (node (node (lf 2080595991) (lf 7822338307344378200092) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 9150593966940080570422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859683) (lf 101166881873968) (lf 1859683) (lf 1859683)) (lf 3293455))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (node (lf 1333122667527872520) (lf 1026930672914726952) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 100344827939107644646129676) (lf 8855392028460266979400) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1117024664621465828) (lf 828753600833699860) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11879456905) (lf 10469212167) (lf 11879456905) (lf 11879456905)) (node (lf 62125695639569) (lf 7379562415175108132908) (lf 62125695639569) (lf 62125695639569)) (node (lf 1761367) (lf 128656551526476) (lf 1761367) (lf 1761367)) (node (lf 1076488969238724782) (lf 882809992917844030) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12416458889) (lf 1080949679992406044) (lf 12416458889) (lf 12416458889)) (node (lf 11732417495893667069982) (lf 131952938975276) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510321693) (lf 1080992560946430042) (lf 6510321693) (lf 6510321693)) (lf 1153058409375531192)) (node (node (lf 1318945) (lf 8855392004271011168284) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 8265042170506912530496) (lf 117111747289221) (lf 117111747289221)) (node (lf 59930430971973) (lf 7969669054559328321544) (lf 59930430971973) (lf 59930430971973)) (lf 3375389))) (node (node (node (lf 221195) (lf 3490145) (lf 221195) (lf 221195)) (node (lf 59926672416811) (lf 116554273030184) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449862223) (lf 8486529204579442917448) (lf 7449862223) (lf 7449862223)) (node (lf 1071986469458690218) (lf 1044936278955327514) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 46731190509587) (lf 1053936877918584839) (lf 46731190509587) (lf 46731190509587)) (node (lf 3691405347) (lf 8633977040986658373676) (lf 3691405347) (lf 3691405347)) (node (lf 135804653068439) (lf 14227816532) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153054011731837104) (lf 1044957171689521246) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10537361555) (lf 94568469331996) (lf 10537361555) (lf 10537361555)) (node (lf 106115691389105) (lf 8265042165009354391606) (lf 106115691389105) (lf 106115691389105)) (node (lf 52232909938767) (lf 131956428636256) (lf 52232909938767) (lf 52232909938767)) (lf 17249018049)) (node (node (lf 123708011454621) (lf 8634085118581622439964) (lf 123708011454621) (lf 123708011454621)) (node (lf 15503909059) (lf 8486457142587358347328) (lf 15503909059) (lf 15503909059)) (node (lf 131407277777123) (lf 7969786148149640167432) (lf 131407277777123) (lf 131407277777123)) (lf 3424553)))) (node (node (node (node (lf 548869) (lf 3309887) (lf 548869) (lf 548869)) (node (lf 15369347205) (lf 1053936877918584872) (lf 15369347205) (lf 15369347205)) (node (lf 15638143177) (lf 8855446067257749012544) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243913) (lf 7010429357724455305228) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 647185) (lf 3309935) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 1080987063388209192) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 116561923440716) (lf 5839167571) (lf 5839167571)) (node (lf 16175177957) (lf 882806693175001126) (lf 16175177957) (lf 16175177957))) (node (node (lf 47832447049751) (lf 125351037190155) (lf 47832447049751) (lf 47832447049751)) (node (lf 855785096552431766) (lf 9150539918246993887276) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 123709622509769) (lf 136353669906516) (lf 123709622509769) (lf 123709622509769)) (lf 958565)) (node (node (lf 88521223348365) (lf 8855301932278463594524) (lf 88521223348365) (lf 88521223348365)) (node (lf 1728707) (lf 116560447045686) (lf 1728707) (lf 1728707)) (node (lf 123710025212065) (lf 666609718516678668) (lf 123710025212065) (lf 123710025212065)) (lf 3293449))) (node (node (node (lf 872488965) (lf 3244369) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 963875879145439272) (lf 127005875364007) (lf 127005875364007)) (node (lf 113263389532354) (lf 918844281186779208) (lf 113263389532354) (lf 113263389532354)) (node (lf 108807751488355205487591464) (lf 7969786150348663422988) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3288473613) (lf 3219847) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 16643981352) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400518164) (lf 8855446073854818779212) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192090855) (lf 882806693846089776) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10805764233) (lf 16643981323) (lf 10805764233) (lf 10805764233)) (node (lf 1556650) (lf 123156845821996) (lf 1556650) (lf 1556650)) (node (lf 104576584825608357357961290) (lf 9150639020528540401750) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2039929)) (node (node (lf 6375596055) (lf 8412634117704157593628) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853827) (lf 8855464076158700388406) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913024035) (lf 118759604789336) (lf 6913024035) (lf 6913024035)) (lf 3162391))) (node (node (node (lf 73735) (lf 3359067) (lf 73735) (lf 73735)) (node (lf 10994736874783047434250) (lf 1117002666804314152) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1062970472097464516) (lf 8412679177889687191624) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1117024664621449416) (lf 828753600967917590) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1543675923) (lf 125351036780555) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 864785692495446060) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104419557713788950) (lf 8265105231896812109908) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7584210993) (lf 1044939579503476798) (lf 7584210993) (lf 7584210993))) (node (node (lf 828750302433935496) (lf 7084324429206577840156) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953575583) (lf 7896071254737473241142) (lf 12953575583) (lf 12953575583)) (node (lf 15101305045) (lf 16643981402) (lf 15101305045) (lf 15101305045)) (lf 1007709)) (node (node (lf 10625612834976808796176) (lf 8265105201110486532124) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8412634141899923931268) (lf 9150485886046581620800) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134604257418382426180) (lf 7969687068957837836296) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3178785))) (node (node (node (lf 42334217805837) (lf 3424613) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532865974057410602) (lf 1053958868151468072) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1827023) (lf 125357748158536) (lf 1827023) (lf 1827023)) (node (lf 1941613) (lf 855785095008075808) (lf 1941613) (lf 1941613))) (node (node (lf 1220755) (lf 1008906378532012043) (lf 1220755) (lf 1220755)) (node (lf 1499191) (lf 7822338316140471222316) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 8855446078252865290324) (lf 53332287348821) (lf 53332287348821)) (node (lf 958547) (lf 8560262132181328658494) (lf 958547) (lf 958547))) (node (node (lf 18143888236565) (lf 7822239228152575868956) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 109963377180726) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025162959) (lf 126459138850916) (lf 123710025162959) (lf 123710025162959)) (lf 1157561459784024256)) (node (node (lf 123708011454609) (lf 8855464061865049227292) (lf 123708011454609) (lf 123708011454609)) (node (lf 126458200129730) (lf 116561118134336) (lf 126458200129730) (lf 126458200129730)) (node (lf 16040927463) (lf 972878683709308936) (lf 16040927463) (lf 16040927463)) (lf 3195179)))) (node (node (node (node (lf 548875) (lf 3473729) (lf 548875) (lf 548875)) (node (lf 30239321546787) (lf 864791188308672552) (lf 30239321546787) (lf 30239321546787)) (node (lf 1044953874296242312) (lf 8855464081656258527296) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 57731273269289) (lf 8191020978444014092300) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 647215) (lf 3482023) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 1053967664244621352) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 8634040108973627719756) (lf 14430150867) (lf 14430150867)) (node (lf 15906676909) (lf 1044936279760633894) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777044239291965446) (lf 1080987063388209163) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1107989974220062870) (lf 8634040091381441675308) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564384969) (lf 14362034262) (lf 14564384969) (lf 14564384969)) (lf 8121147479)) (node (node (lf 990879889489084556) (lf 7822320292945868685340) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 8634040096878999814198) (lf 1613893) (lf 1613893)) (node (lf 123709890961569) (lf 792710508485935116) (lf 123709890961569) (lf 123709890961569)) (lf 3244301))) (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (node (lf 126456052433063) (lf 1053947873035026472) (lf 126456052433063) (lf 126456052433063)) (node (lf 128656686538946) (lf 8855355999663247949896) (lf 128656686538946) (lf 128656686538946)) (node (lf 136905372803303) (lf 972878683977744396) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 139273) (lf 3441021) (lf 139273) (lf 139273)) (node (lf 62126769446959) (lf 7822239236948668891180) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510599237829) (lf 8634103159368411021388) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507192058031) (lf 1044936280431722544) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14563860617) (lf 918820090991149084) (lf 14563860617) (lf 14563860617)) (node (lf 4362575917) (lf 125355869110316) (lf 4362575917) (lf 4362575917)) (node (lf 104576584825607806998102042) (lf 1026943867054456922) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1693419988130267224)) (node (node (lf 12819112095) (lf 9150503880653881835548) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 126456051843126) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 5903588682303826657288) (lf 15369789603) (lf 15369789603)) (lf 3293463))) (node (node (node (lf 9740061023700435124228) (lf 3490139) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129204227498147) (lf 1008918473160097832) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854107422429315212) (lf 117661166649416) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 109412288176133265261609002) (lf 882806692101259286) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 10134659219) (lf 327691) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 8633941012189639344172) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804653084887) (lf 9150548947436481200212) (lf 135804653084887) (lf 135804653084887)) (node (lf 141303419363561) (lf 999906881764573252) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 972878685320429704) (lf 7895981168451274506268) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 864796144030826654) (lf 8633941017687197483062) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832803997) (lf 9150612004428334268512) (lf 14832803997) (lf 14832803997)) (lf 761917)) (node (node (lf 123705863954589) (lf 117658213859356) (lf 123705863954589) (lf 123705863954589)) (node (lf 13893181635) (lf 8412634137495366893632) (lf 13893181635) (lf 13893181635)) (node (lf 15638241477) (lf 6272640657369000624136) (lf 15638241477) (lf 15638241477)) (lf 3326241))) (node (node (node (lf 95118293082253) (lf 3359079) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532865974057410572) (lf 1008923970718318632) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 6510207049) (lf 8855491107652069310536) (lf 6510207049) (lf 6510207049)) (node (lf 7315742765) (lf 1044936279357980704) (lf 7315742765) (lf 7315742765))) (node (node (lf 14295408787) (lf 12214255627) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503578662) (lf 8412634126500250615852) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769431) (lf 8634103163766457532500) (lf 66526963769431) (lf 66526963769431)) (node (lf 974899) (lf 8191327257303536304202) (lf 974899) (lf 974899))) (node (node (lf 18143888187405) (lf 8412535038512355262492) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620231119008) (lf 8265060179407863906358) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123160269340830) (lf 9150666049822886068324) (lf 123160269340830) (lf 123160269340830)) (lf 3252619)) (node (node (lf 10699552943005631823907) (lf 8855491083462813499420) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 5973286981) (lf 8855401031261475225664) (lf 5973286981) (lf 5973286981)) (node (lf 16040911075) (lf 7453367386077380771848) (lf 16040911075) (lf 16040911075)) (lf 3391789)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 1008906378532012072) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979607107) (lf 126456722931776) (lf 58829979607107) (lf 58829979607107)) (node (lf 66527500738633) (lf 828753600296828940) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695889) (lf 3375481) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 1053968763756265512) (lf 11879702699) (lf 11879702699)) (node (lf 14430134419) (lf 1008918473160212556) (lf 14430134419) (lf 14430134419)) (node (lf 62129856929895) (lf 828759099868315690) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14429708439) (lf 1080989262411497483) (lf 14429708439) (lf 14429708439)) (node (lf 12953526455) (lf 1026915279752085548) (lf 12953526455) (lf 12953526455)) (node (lf 14564368585) (lf 9150593984532266614870) (lf 14564368585) (lf 14564368585)) (lf 7986667575)) (node (node (lf 2214846491) (lf 8633977032190565351452) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 1026920777310224438) (lf 55531042054213) (lf 55531042054213)) (node (lf 9445746397716005191840) (lf 792724802137096230) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3162383))) (node (node (node (lf 1122437) (lf 3490133) (lf 1122437) (lf 1122437)) (node (lf 57727112241161) (lf 918844280247222312) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241755205) (lf 954873078205808712) (lf 6241755205) (lf 6241755205)) (node (lf 132506789388489) (lf 7969903243938975268876) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9731940489) (lf 3383707) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446957) (lf 8412535047308448284716) (lf 62126769446957) (lf 62126769446957)) (node (lf 990910679573217428) (lf 8855473095452583051340) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1080995317913796782) (lf 8191327243009885143088) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14563942549) (lf 1008892084880736284) (lf 14563942549) (lf 14563942549)) (node (lf 35738356211759) (lf 8855491092258906521644) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241869901) (lf 1053967664244621402) (lf 6241869901) (lf 6241869901)) (lf 1153058410315186392)) (node (node (lf 14966579355) (lf 8265096193911231774748) (lf 14966579355) (lf 14966579355)) (node (lf 125908377215173) (lf 7527172407557188288576) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772442819) (lf 7453115184498247565320) (lf 15772442819) (lf 15772442819)) (lf 3244315))) (node (node (node (lf 9731907717) (lf 3318163) (lf 9731907717) (lf 9731907717)) (node (lf 15771984035) (lf 1080976068271767592) (lf 15771984035) (lf 15771984035)) (node (lf 778319) (lf 8486511190180933402696) (lf 778319) (lf 778319)) (node (lf 131407411962059) (lf 828753601236353050) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161207443) (lf 963864884028997639) (lf 14161207443) (lf 14161207443)) (node (lf 1080969475564880044) (lf 7527172396562072010796) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122609976631447) (lf 1035944469373599828) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303419314353) (lf 1044946176573243466) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 85232590831888008332066826) (lf 8486276978811053899804) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187619047702576) (lf 7527172402059630149686) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 53332690034775) (lf 126458870415456) (lf 53332690034775) (lf 53332690034775)) (lf 1941725)) (node (node (lf 10805813393) (lf 1080949679992815644) (lf 10805813393) (lf 10805813393)) (node (lf 15503843529) (lf 112163071557696) (lf 15503843529) (lf 15503843529)) (node (lf 61029942616103) (lf 8781397851398063046664) (lf 61029942616103) (lf 61029942616103)) (lf 3227943))) (node (node (node (lf 112710479093893) (lf 3391851) (lf 112710479093893) (lf 112710479093893)) (node (lf 15906218155) (lf 14362001448) (lf 15906218155) (lf 15906218155)) (node (lf 7584096333) (lf 131954818023496) (lf 7584096333) (lf 7584096333)) (node (lf 7315693645) (lf 8191237162221244547104) (lf 7315693645) (lf 7315693645))) (node (node (lf 14295408773) (lf 1008916274136809479) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091735) (lf 9150503889449974857772) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 8634112170965712289876) (lf 66526426865737) (lf 66526426865737)) (lf 811059)) (node (node (lf 85837127663781805736280076) (lf 7527136358968959959068) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5033730115) (lf 7896161326730020814902) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 128658296356966) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 11476983971) (lf 136349911810076) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 1026926274868363328) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 8560262102494514708488) (lf 16577781927) (lf 16577781927)) (lf 3522861))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 90117) (lf 90117)) (node (lf 1876131) (lf 1008900880973791272) (lf 1876131) (lf 1876131)) (node (lf 14564270277) (lf 8412724209487914467392) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498697) (lf 6272559594774731063308) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 918828891648401540) (lf 3195245) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1433647) (lf 1026943867054456872) (lf 1433647) (lf 1433647)) (node (lf 12396716473472877395984) (lf 8634031101774372962380) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 15906726117) (lf 828759099599880230) (lf 15906726117) (lf 15906726117))) (node (node (lf 14295408773) (lf 1026937269984591883) (lf 14295408773) (lf 14295408773)) (node (lf 105015642742935) (lf 8486457131592242069548) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441764553) (lf 128657088397396) (lf 119311441764553) (lf 119311441764553)) (lf 1859795)) (node (node (lf 86322065875085) (lf 8412580074508629049372) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 8634031089679745056822) (lf 14161584323) (lf 14161584323)) (node (lf 6510288929) (lf 131957099724906) (lf 6510288929) (lf 6510288929)) (lf 3211529))) (node (node (node (lf 1597603) (lf 3490125) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 900825483422728232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 131954281152576) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129453998121) (lf 7453250294686092181516) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1187857) (lf 3506553) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 15704342568) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632900) (lf 13690945612) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13503521126143666798638) (lf 1071957877793341482) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10134659209) (lf 15704342539) (lf 10134659209) (lf 10134659209)) (node (lf 2039993) (lf 8486511174787770613804) (lf 2039993) (lf 2039993)) (node (lf 16711885001) (lf 8855473100950141190230) (lf 16711885001) (lf 16711885001)) (lf 16577781943)) (node (node (lf 4228112411) (lf 7896125283639350624284) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 123157516910646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040483) (lf 101166881923120) (lf 6913040483) (lf 6913040483)) (lf 3326223))) (node (node (node (lf 1220741) (lf 3178841) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 1035937872303685672) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 9150539933640156676168) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110461640) (lf 8781442893991406600212) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11879587985) (lf 10469212171) (lf 11879587985) (lf 11879587985)) (node (lf 91882494582086001678942224) (lf 7527136367765052981292) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232775720983) (lf 9150666036628746534988) (lf 52232775720983) (lf 52232775720983)) (node (lf 1974385) (lf 909831590682116158) (lf 1974385) (lf 1974385))) (node (node (lf 14563942537) (lf 1116978477548240924) (lf 14563942537) (lf 14563942537)) (node (lf 1432179319744348190) (lf 136350985551916) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 6241820749) (lf 1117021358502264922) (lf 6241820749) (lf 6241820749)) (lf 1007723)) (node (node (lf 53330676293663) (lf 9150539909450900865052) (lf 53330676293663) (lf 53330676293663)) (node (lf 125908377182341) (lf 8486403099391829803072) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304280644) (lf 5903651732698609958920) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391773))) (node (node (node (lf 352267) (lf 3514795) (lf 352267) (lf 352267)) (node (lf 33538124898317) (lf 1008922871206674472) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695947) (lf 8634103157169387765832) (lf 1695947) (lf 1695947)) (node (lf 1071986469458493610) (lf 828753601639006240) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 46731190509573) (lf 1080958476085461003) (lf 46731190509573) (lf 46731190509573)) (node (lf 3691405331) (lf 8855337969871575646252) (lf 3691405331) (lf 3691405331)) (node (lf 16577650839) (lf 8412724220483030745172) (lf 16577650839) (lf 16577650839)) (node (lf 1153054011731804336) (lf 1071978769453793374) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10671579283) (lf 7084369465202851627036) (lf 10671579283) (lf 10671579283)) (node (lf 106115691389089) (lf 8633977046484216512566) (lf 106115691389089) (lf 106115691389089)) (node (lf 105784551419033653416149022) (lf 136354475212896) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 17248952545)) (node (node (lf 12953329809) (lf 8855446047466539712540) (lf 12953329809) (lf 12953329809)) (node (lf 15503909071) (lf 8634031095177303195712) (lf 15503909071) (lf 15503909071)) (node (lf 15638257891) (lf 855785093397463048) (lf 15638257891) (lf 15638257891)) (lf 3457321)))) (node (node (node (node (lf 548871) (lf 3350935) (lf 548871) (lf 548871)) (node (lf 1876101) (lf 1080958476085461032) (lf 1876101) (lf 1876101)) (node (lf 14564270217) (lf 123158187999296) (lf 14564270217) (lf 14564270217)) (node (lf 62129454243881) (lf 7231790286609372577804) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 385035) (lf 3342703) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 1117015860944044072) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 963882476483821644) (lf 6107603027) (lf 6107603027)) (node (lf 16175177933) (lf 909828290939273254) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256632915856606773254) (lf 737287) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107989974287311014) (lf 116559775957036) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 136904298930391) (lf 1026938369496268886) (lf 136904298930391) (lf 136904298930391)) (lf 958549)) (node (node (lf 121506572181645) (lf 9150449837458353291292) (lf 121506572181645) (lf 121506572181645)) (node (lf 1859779) (lf 963870381855916086) (lf 1859779) (lf 1859779)) (node (lf 141302345490649) (lf 666609718919331852) (lf 141302345490649) (lf 141302345490649)) (lf 3326217))) (node (node (node (lf 1409359877) (lf 3260753) (lf 1409359877) (lf 1409359877)) (node (lf 100067236438178) (lf 1008911876090232872) (lf 100067236438178) (lf 100067236438178)) (node (lf 1053955576194228418) (lf 8265060189303468556360) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 132506789404901) (lf 8560081960708442816524) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 139277) (lf 3375485) (lf 139277) (lf 139277)) (node (lf 16040583343) (lf 7084369473998944649260) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 9150593979034708475980) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192090831) (lf 909828291610361904) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12416458903) (lf 774704900767809564) (lf 12416458903) (lf 12416458903)) (node (lf 1556634) (lf 8634103141776224976940) (lf 1556634) (lf 1556634)) (node (lf 104576584825608357357961242) (lf 128657222615126) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 13872496543863466164312)) (node (node (lf 6375858207) (lf 8486421093999130017820) (lf 6375858207) (lf 6375858207)) (node (lf 125907571876035) (lf 125356540198966) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 118759604838488) (lf 15504023779) (lf 15504023779)) (lf 3211543))) (node (node (node (lf 188423) (lf 3391835) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 13422362664) (lf 11745468587) (lf 11745468587)) (node (lf 990904631520952460) (lf 8634040106774604464200) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1925227) (lf 8560036930209727168534) (lf 1925227) (lf 1925227))) (node (node (lf 1812111379) (lf 131948911853575) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 8265006130714777223212) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110882003) (lf 8412679184486756958292) (lf 122610110882003) (lf 122610110882003)) (node (lf 7584194665) (lf 1071961177267748926) (lf 7584194665) (lf 7584194665))) (node (node (lf 972865490509791368) (lf 7379472334386467536924) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115691372703) (lf 8265006136212335362102) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305037) (lf 8486529217773582450784) (lf 15101305037) (lf 15101305037)) (lf 1007677)) (node (node (lf 10625756950164884652048) (lf 8412679153700431380508) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412670170696942895236) (lf 109964048269376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134604257418583777348) (lf 6125039683181291503624) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3211553))) (node (node (node (lf 80999653353768227677749252) (lf 3457381) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532859376786292748) (lf 1080980466318344232) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1958095) (lf 8855473093253559795784) (lf 1958095) (lf 1958095)) (node (lf 7584194667) (lf 882806692772347936) (lf 7584194667) (lf 7584194667))) (node (node (lf 14295408787) (lf 1026920777309929483) (lf 14295408787) (lf 14295408787)) (node (lf 34638307680279) (lf 7896125292435443646508) (lf 34638307680279) (lf 34638307680279)) (node (lf 48934106603593) (lf 9150593983432754987092) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007735) (lf 7969903274725300846660) (lf 1007735) (lf 1007735))) (node (node (lf 18143888236557) (lf 7896026204447548293148) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197630113) (lf 7822338321638029361206) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025162911) (lf 8855491123045232099428) (lf 123710025162911) (lf 123710025162911)) (lf 3162371)) (node (node (lf 8265006124671624773776) (lf 125354795368476) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 126458200178888) (lf 8265105220901695832128) (lf 126458200178888) (lf 126458200178888)) (node (lf 131407277777063) (lf 999900281473581064) (lf 131407277777063) (lf 131407277777063)) (lf 3244331)))) (node (node (node (node (lf 286739) (lf 3522881) (lf 286739) (lf 286739)) (node (lf 30239724216359) (lf 918834384642424872) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 125357211287616) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 8559955859918876213260) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81605370723245044590002182) (lf 3391859) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 1080989262411497512) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 8855401037858544992332) (lf 14295916739) (lf 14295916739)) (node (lf 15906480301) (lf 1071957877524906022) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517546408279781031942) (lf 1117015860944044043) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 8855401020266358947884) (lf 12953526455) (lf 12953526455)) (node (lf 16711885015) (lf 8412724221582542372950) (lf 16711885015) (lf 16711885015)) (lf 8121147447)) (node (node (lf 990878240020267148) (lf 7896107269240841109532) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734143692867) (lf 8855401025763917086774) (lf 46734143692867) (lf 46734143692867)) (node (lf 141302345441441) (lf 101164466003980) (lf 141302345441441) (lf 141302345441441)) (lf 3260685))) (node (node (node (lf 4630683653) (lf 3391829) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652258) (lf 1080969471201902632) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1679437) (lf 9150503904843137646664) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 1044936278015803404) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3288604689) (lf 3473789) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605737) (lf 7896026213243641315372) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307415701) (lf 8855464088253328293964) (lf 119311307415701) (lf 119311307415701)) (node (lf 131407411994831) (lf 1071957878195994672) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14564139159) (lf 954848888546983964) (lf 14564139159) (lf 14564139159)) (node (lf 4362575901) (lf 8634112148975479734316) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 1053965465221333082) (lf 1810525) (lf 1810525)) (lf 141303956300009)) (node (node (lf 14966595743) (lf 112160655638556) (lf 14966595743) (lf 14966595743)) (node (lf 117111747322053) (lf 128655075131446) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772475619) (lf 6124949611188743929864) (lf 15772475619) (lf 15772475619)) (lf 3326231))) (node (node (node (lf 9740205138888510980100) (lf 3539291) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15772000427) (lf 1026932871938015272) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097415308) (lf 1053952271081750600) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 109412288176133265261412394) (lf 972878684648833046) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10403094675) (lf 819749693805658119) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 8855301941074556616748) (lf 132503030833297) (lf 132503030833297)) (node (lf 16577667287) (lf 117661971955796) (lf 16577667287) (lf 16577667287)) (node (lf 132507192074417) (lf 1044942878038360132) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 972878685320413320) (lf 774704903854850076) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1581121) (lf 8855301946572114755638) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 125359358771296) (lf 14832738461) (lf 14832738461)) (lf 14020074998952721350716)) (node (node (lf 12953329823) (lf 1008892084881145884) (lf 12953329823) (lf 12953329823)) (node (lf 14430052547) (lf 8486421113790339317824) (lf 14430052547) (lf 14430052547)) (node (lf 15906676933) (lf 828753600028393480) (lf 15906676933) (lf 15906676933)) (lf 3391779))) (node (node (node (lf 112710479126669) (lf 3457383) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686315) (lf 1035945568885194792) (lf 11879686315) (lf 11879686315)) (node (lf 7584096335) (lf 9150639012831959007304) (lf 7584096335) (lf 7584096335)) (node (lf 7584194661) (lf 1071957877122252832) (lf 7584194661) (lf 7584194661))) (node (node (lf 1286293) (lf 12885426187) (lf 1286293) (lf 1286293)) (node (lf 11437512784544503578646) (lf 8486421102795223040044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882121) (lf 8855464092651374805076) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007715) (lf 8560289168072744091736) (lf 1007715) (lf 1007715))) (node (node (lf 33537319477261) (lf 8486322014807327686684) (lf 33537319477261) (lf 33537319477261)) (node (lf 1153027620231053472) (lf 8412634131997808754742) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123160269275294) (lf 131956697071716) (lf 123160269275294) (lf 123160269275294)) (lf 3260675)) (node (node (lf 1368227) (lf 128653330300956) (lf 1368227) (lf 1368227)) (node (lf 7047028805) (lf 9150548936441364922432) (lf 7047028805) (lf 7047028805)) (node (lf 15504007335) (lf 7969876220142187741192) (lf 15504007335) (lf 15504007335)) (lf 3440941)))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 1026920777309929512) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 8855491103254022799424) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500738601) (lf 7231871351402665394188) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1433759) (lf 3408249) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 1080990361923141672) (lf 11879702695) (lf 11879702695)) (node (lf 963886882651390098) (lf 1026932871938129996) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 62129856929871) (lf 8560081977201117233194) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14429905047) (lf 15301640199) (lf 14429905047) (lf 14429905047)) (node (lf 136902151184567) (lf 1053936877918961708) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885013) (lf 123159664394326) (lf 16711885013) (lf 16711885013)) (lf 16712130791)) (node (node (lf 2214846487) (lf 8855337961075482624028) (lf 2214846487) (lf 2214846487)) (node (lf 46734143692805) (lf 12214550582) (lf 46734143692805) (lf 46734143692805)) (node (lf 1153045214564941984) (lf 101166210785318) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211535))) (node (node (node (lf 13221568645) (lf 3539285) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128457) (lf 954873077803057192) (lf 57727649128457) (lf 57727649128457)) (node (lf 7315497029) (lf 8265096218100487585864) (lf 7315497029) (lf 7315497029)) (node (lf 136904835899593) (lf 8560199054298754662412) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10805715085) (lf 774704900767711243) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672337) (lf 8633895976193365557292) (lf 62125695672337) (lf 62125695672337)) (node (lf 972894631594852500) (lf 126457528238156) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8855513644349823500462) (lf 8560262124484747264048) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12416360585) (lf 1026906483658653724) (lf 12416360585) (lf 12416360585)) (node (lf 35738356211743) (lf 9150638997438796218412) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241869853) (lf 1080989262411497562) (lf 6241869853) (lf 6241869853)) (lf 1153058410315186360)) (node (node (lf 12819095703) (lf 8412670146501176623132) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 7822320312737077985344) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772442787) (lf 7969624018563054534664) (lf 15772442787) (lf 15772442787)) (lf 3277083))) (node (node (node (lf 13490069641) (lf 3342687) (lf 13490069641) (lf 13490069641)) (node (lf 1053937981860438178) (lf 1117004865827602472) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 909391) (lf 8634085142770878251080) (lf 909391) (lf 909391)) (node (lf 131407411962027) (lf 828759098794573850) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14161240211) (lf 94564040146951) (lf 14161240211) (lf 14161240211)) (node (lf 1080961229026328720) (lf 7822320301741961707564) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134423) (lf 1053958868151517268) (lf 14430134423) (lf 14430134423)) (node (lf 1153054011731837160) (lf 999917876880851032) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10404368998033136959498) (lf 8633850931400998748188) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1441187619047702560) (lf 7822320307239519846454) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 53332690034719) (lf 9150639026026098540640) (lf 53332690034719) (lf 53332690034719)) (lf 17181802716)) (node (node (lf 12953329821) (lf 10469720092) (lf 12953329821) (lf 12953329821)) (node (lf 15503909065) (lf 7896161332227578953792) (lf 15503909065) (lf 15503909065)) (node (lf 13208400242012188368994) (lf 828755799051681800) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3260711))) (node (node (node (lf 112711552835717) (lf 3441003) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686285) (lf 123151745499176) (lf 11879686285) (lf 11879686285)) (node (lf 7584096329) (lf 136352864600136) (lf 7584096329) (lf 7584096329)) (node (lf 7315693613) (lf 8560172043696106668064) (lf 7315693613) (lf 7315693613))) (node (node (lf 1745045) (lf 1008916274136809483) (lf 1745045) (lf 1745045)) (node (lf 135802505339063) (lf 112161729380396) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769417) (lf 8855473099850629562452) (lf 66526963769417) (lf 66526963769417)) (lf 679987)) (node (node (lf 85837127663780156267462668) (lf 7822284264148849655836) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5570601027) (lf 954863182601158710) (lf 5570601027) (lf 5570601027)) (node (lf 6510338137) (lf 9150666050922397696102) (lf 6510338137) (lf 6510338137)) (lf 3449251)) (node (node (lf 15235080355) (lf 819749693805658152) (lf 15235080355) (lf 15235080355)) (node (lf 7047159881) (lf 1035933474257322048) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394278) (lf 5534689831825006821388) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178801))))) (node (node (node (node (node (lf 155653) (lf 3244351) (lf 155653) (lf 155653)) (node (lf 1417349) (lf 1026915279751708712) (lf 1417349) (lf 1417349)) (node (lf 15638012101) (lf 8486511185782886891584) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498665) (lf 6493920523659648335884) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918828892453707908) (lf 3260783) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288719403) (lf 1035951066443415592) (lf 3288719403) (lf 3288719403)) (node (lf 12396716473472743178256) (lf 8855392030659290234956) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 15906726093) (lf 8560081975002093977638) (lf 15906726093) (lf 15906726093))) (node (node (lf 1237015) (lf 14227767307) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 8634031084182186917932) (lf 135802505322663) (lf 135802505322663)) (node (lf 136903762043093) (lf 9150666041026793046100) (lf 136903762043093) (lf 136903762043093)) (lf 16510632146)) (node (node (lf 121506572230805) (lf 8486367050803601473564) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235326147) (lf 8855392018564662329398) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738600517664) (lf 136355146301546) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227913))) (node (node (node (lf 106663500726404) (lf 3178833) (lf 106663500726404) (lf 106663500726404)) (node (lf 100617059360931) (lf 918839882200645672) (lf 100617059360931) (lf 100617059360931)) (node (lf 129206375243971) (lf 136352327729216) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500509225) (lf 8560054939110678544396) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1140957193) (lf 3539321) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 1117024657037197352) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632852) (lf 8412724216084984234060) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503521126143398363182) (lf 8560199070791429079082) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12416376981) (lf 16107044875) (lf 12416376981) (lf 12416376981)) (node (lf 16711688377) (lf 8634085127377715462188) (lf 16711688377) (lf 16711688377)) (node (lf 9150593986187843240136) (lf 126458199326806) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 16577650871)) (node (node (lf 6375596059) (lf 918820091930968092) (lf 6375596059) (lf 6375596059)) (node (lf 97926681115941660810297348) (lf 8486529194683838267446) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181475939) (lf 1044931878828441648) (lf 7181475939) (lf 7181475939)) (lf 3178773))) (node (node (node (lf 13221666949) (lf 3277145) (lf 13221666949) (lf 13221666949)) (node (lf 10994466657705893576714) (lf 1053952271081603112) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793849485) (lf 116561655005256) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117020816129425608) (lf 8560262109091584475156) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 792721505079361672) (lf 116553870016523) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 91882494649641645491191824) (lf 7822284272944942678060) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12618104422856315822162) (lf 131955086458956) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 7584211049) (lf 972881985465417790) (lf 7584211049) (lf 7584211049))) (node (node (lf 14564139169) (lf 10469310492) (lf 14564139169) (lf 14564139169)) (node (lf 12953575607) (lf 7527136373262611120182) (lf 12953575607) (lf 12953575607)) (node (lf 6241820701) (lf 15704342618) (lf 6241820701) (lf 6241820701)) (lf 1007707)) (node (node (lf 53330676293661) (lf 116558702215196) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172896167502018) (lf 8633977051981774651456) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13134604257418583777378) (lf 6125012661583527231496) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3490077))) (node (node (node (lf 614411) (lf 3375461) (lf 614411) (lf 614411)) (node (lf 59926672416781) (lf 1026937269984591912) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972619) (lf 8855464086054305038408) (lf 14966972619) (lf 14966972619)) (node (lf 1062978719843958954) (lf 828759099197227040) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1243008891726479364) (lf 11543085063) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1515669) (lf 9150485875051465343020) (lf 1515669) (lf 1515669)) (node (lf 9076798002144061571222) (lf 8486511196778003169364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153054011597586608) (lf 1071984267011932264) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 86871888846994) (lf 7379517370382741323804) (lf 86871888846994) (lf 86871888846994)) (node (lf 141300197744825) (lf 8855337975369133785142) (lf 141300197744825) (lf 141300197744825)) (node (lf 12913153249393488019486) (lf 8855473108646722584676) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 17248952513)) (node (node (lf 15100813457) (lf 123155772080156) (lf 15100813457) (lf 15100813457)) (node (lf 117661570236610) (lf 8855392024062220468288) (lf 117661570236610) (lf 117661570236610)) (node (lf 128108608643239) (lf 882806691161735176) (lf 128108608643239) (lf 128108608643239)) (lf 3522857)))) (node (node (node (node (lf 155659) (lf 3408193) (lf 155659) (lf 155659)) (node (lf 125355869618308) (lf 1116987273641295912) (lf 125355869618308) (lf 125355869618308)) (node (lf 15638012041) (lf 8486529200181396406336) (lf 15638012041) (lf 15638012041)) (node (lf 66527500755017) (lf 7453151215494289850380) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385055) (lf 3408241) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 15033172008) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 8265105227498765598796) (lf 6107619411) (lf 6107619411)) (node (lf 16175177901) (lf 972878685722574886) (lf 16175177901) (lf 16175177901))) (node (node (lf 10256777031044682629126) (lf 737291) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107989974287310998) (lf 8265105209906579554348) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 15101272279) (lf 1053959967663145046) (lf 15101272279) (lf 15101272279)) (lf 2023543)) (node (node (lf 720662262378037388) (lf 105563585773596) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161633475) (lf 8265105215404137693238) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179297) (lf 720652914447876108) (lf 123710025179297) (lf 123710025179297)) (lf 3178765))) (node (node (node (lf 4630585349) (lf 3293521) (lf 4630585349) (lf 4630585349)) (node (lf 126455515504802) (lf 1026926274868150312) (lf 126455515504802) (lf 126455515504802)) (node (lf 128656686547147) (lf 8412634141893413404744) (lf 128656686547147) (lf 128656686547147)) (node (lf 136904835916005) (lf 882806691430170636) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214731785) (lf 3391869) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 7379517379178834346028) (lf 1450033) (lf 1450033)) (node (lf 121510330785989) (lf 123158993305676) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192090799) (lf 972878686393663536) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14563942551) (lf 864776894657396764) (lf 14563942551) (lf 14563942551)) (node (lf 12752076954) (lf 8855464070661142249516) (lf 12752076954) (lf 12752076954)) (node (lf 104576584825608357357895706) (lf 131955757547606) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1693419988264583272)) (node (node (lf 10805829787) (lf 8633995046589074866204) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 8634112154473037873206) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772459235) (lf 130854232694894) (lf 15772459235) (lf 15772459235)) (lf 3227927))) (node (node (node (lf 319495) (lf 3440987) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 954875276826345512) (lf 129204361732267) (lf 129204361732267)) (node (lf 1062962225558880396) (lf 8855401035659521736776) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 61030076604459) (lf 828759098526138390) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812127763) (lf 131948911853579) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607919) (lf 8412580083304722071596) (lf 132504104607919) (lf 132504104607919)) (node (lf 14564384979) (lf 8634040113371674230868) (lf 14564384979) (lf 14564384979)) (node (lf 7584161841) (lf 909834889216999492) (lf 7584161841) (lf 7584161841))) (node (node (lf 972878685320429716) (lf 7527046286976412385308) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12819292335) (lf 8412580088802280210486) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 8634103170363527299168) (lf 15101304989) (lf 15101304989)) (lf 893021)) (node (node (lf 10625756967207516225552) (lf 8634040082585348653084) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670172895966150788) (lf 918839883140268096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241507) (lf 828750301493461000) (lf 15638241507) (lf 15638241507)) (lf 3244321))) (node (node (node (lf 81000833945388945089052676) (lf 3506533) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651596) (lf 1117009263874179112) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040845519) (lf 9150620998433449492552) (lf 16040845519) (lf 16040845519)) (node (lf 7315742821) (lf 972878685319921696) (lf 7315742821) (lf 7315742821))) (node (node (lf 10537312403) (lf 1080963973643681803) (lf 10537312403) (lf 10537312403)) (node (lf 30239992635415) (lf 918828888023990316) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 123159530176596) (lf 66526426882133) (lf 66526426882133)) (node (lf 974947) (lf 8191327254005001420868) (lf 974947) (lf 974947))) (node (node (lf 33537319477275) (lf 819740900128636956) (lf 33537319477275) (lf 33537319477275)) (node (lf 869299194036617376) (lf 7896125297933001785398) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123160269340878) (lf 9150639028225121796196) (lf 123160269340878) (lf 123160269340878)) (lf 3187075)) (node (node (lf 1335331) (lf 8855473069064303984668) (lf 1335331) (lf 1335331)) (node (lf 126458200178882) (lf 8412679173491640680512) (lf 126458200178882) (lf 126458200178882)) (node (lf 16577798375) (lf 1044936277747367944) (lf 16577798375) (lf 16577798375)) (lf 3309867)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 954863182198259752) (lf 56628003282983) (lf 56628003282983)) (node (lf 58829979623499) (lf 8634112159970596012096) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454227529) (lf 8781316788803793485836) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1302673) (lf 3506547) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 1117018059967332392) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 9150548943038434689100) (lf 14295916691) (lf 14295916691)) (node (lf 8855504637150434525356) (lf 8191327237512327004198) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12282159251) (lf 15033171979) (lf 12282159251) (lf 12282159251)) (node (lf 1515703) (lf 9150548925446248644652) (lf 1515703) (lf 1515703)) (node (lf 123709622493385) (lf 8634085150467459645526) (lf 123709622493385) (lf 123709622493385)) (lf 7986798679)) (node (node (lf 990879889489035404) (lf 900805693421453340) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 46734412161093) (lf 117659958689846) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942040) (lf 972854493581082636) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3293453))) (node (node (node (lf 9463472261) (lf 3424597) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 1116998268757737512) (lf 26940786663433) (lf 26940786663433)) (node (lf 5167996997) (lf 112163608428616) (lf 5167996997) (lf 5167996997)) (node (lf 136904835915977) (lf 1071957875780075532) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 270353) (lf 3506557) (lf 270353) (lf 270353)) (node (lf 26941055115281) (lf 819749696221659180) (lf 26941055115281) (lf 26941055115281)) (node (lf 121510330671253) (lf 9150611993433217990732) (lf 121510330671253) (lf 121510330671253)) (node (lf 131407411994799) (lf 8560172052492199690288) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805747849) (lf 963856087935942684) (lf 10805747849) (lf 10805747849)) (node (lf 4094009373) (lf 8855473077860397006892) (lf 4094009373) (lf 4094009373)) (node (lf 6510321755) (lf 1117015860944044122) (lf 6510321755) (lf 6510321755)) (lf 136905775456473)) (node (node (lf 10671579287) (lf 7896161312436369653788) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 131953610063926) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007363) (lf 828739306377019400) (lf 15504007363) (lf 15504007363)) (lf 3162395))) (node (node (node (lf 79791760605864921497911300) (lf 3162463) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452195) (lf 1035940071326973992) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 1117002666804461640) (lf 1695823) (lf 1695823)) (node (lf 109412288167125515646877738) (lf 1044936278686892054) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 14161191059) (lf 819749693805658123) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607889) (lf 9150449846254446313516) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564384919) (lf 1008922871206723668) (lf 14564384919) (lf 14564384919)) (node (lf 141303419363505) (lf 1071964475802632260) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269787) (lf 8264916049926136627228) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 9150449851752004452406) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008927826794610844) (lf 8634112177562782056544) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 2105581)) (node (node (lf 15100813471) (lf 1026906483659063324) (lf 15100813471) (lf 15100813471)) (node (lf 15503794371) (lf 8633995066380284166208) (lf 15503794371) (lf 15503794371)) (node (lf 1062977070778040516) (lf 7453232278088559411208) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3162407))) (node (node (node (lf 112711552868493) (lf 3309929) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 1053959967663112232) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510190665) (lf 128656283091016) (lf 6510190665) (lf 6510190665)) (node (lf 7584194637) (lf 7969849211738563002400) (lf 7584194637) (lf 7584194637))) (node (node (lf 14295474325) (lf 918844280247222279) (lf 14295474325) (lf 14295474325)) (node (lf 11437512780695877238806) (lf 8633995055385167888428) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287332425) (lf 9150611997831264501844) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007699) (lf 8781695132953935151192) (lf 1007699) (lf 1007699))) (node (node (lf 51129505521677) (lf 100066027552796) (lf 51129505521677) (lf 51129505521677)) (node (lf 1153027619828400288) (lf 8855355989767643299894) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1008928926440472734) (lf 136354743648356) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3285391)) (node (node (lf 1400995) (lf 9150666010240467468316) (lf 1400995) (lf 1400995)) (node (lf 4899512329) (lf 117660629778496) (lf 4899512329) (lf 4899512329)) (node (lf 16577847527) (lf 8560172030501967134728) (lf 16577847527) (lf 16577847527)) (lf 3457325)))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 1035927976698888232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 9150639008433912496192) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 57731139051561) (lf 7453232280287582666764) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1695903) (lf 3424633) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 1117019159478976552) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 1053954470105006156) (lf 1744981) (lf 1744981)) (node (lf 62129856929839) (lf 855785095679164458) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118209782145171) (lf 15301640203) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622839) (lf 1080958476085837868) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930377) (lf 8855464093750886432854) (lf 136904298930377) (lf 136904298930377)) (lf 16712130775)) (node (node (lf 4228128799) (lf 9150485866255372320796) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 8412724203990356328502) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564909216) (lf 101166210834470) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3244303))) (node (node (node (lf 10000375941) (lf 3359063) (lf 10000375941) (lf 10000375941)) (node (lf 1333122667527872550) (lf 109957203165224) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 5167947789) (lf 8486457146985404858440) (lf 5167947789) (lf 5167947789)) (node (lf 136905372803273) (lf 8560262104693537964044) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11879456909) (lf 1026906483658555403) (lf 11879456909) (lf 11879456909)) (node (lf 35737416572945) (lf 8855256905078282829868) (lf 35737416572945) (lf 35737416572945)) (node (lf 990909030104334484) (lf 8855491109851092566092) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1080995317913600174) (lf 8781623053369664536624) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14563844233) (lf 1035913683047612444) (lf 14563844233) (lf 14563844233)) (node (lf 11732417495893667069982) (lf 128654404042796) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510321749) (lf 15301640282) (lf 6510321749) (lf 6510321749)) (lf 1153058410315055288)) (node (node (lf 14966579351) (lf 8486457122796149047324) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 7896107289032050409536) (lf 125907571875973) (lf 125907571875973)) (node (lf 8634112179769926238370) (lf 5682272789415183171592) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293467))) (node (node (node (lf 109960827576452) (lf 3408225) (lf 109960827576452) (lf 109960827576452)) (node (lf 1417261) (lf 13690830888) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 9150593976835685220424) (lf 6375989323) (lf 6375989323)) (node (lf 131407411765419) (lf 855785094605422618) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 945840594210685075) (lf 94564040146955) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1080969475564880016) (lf 7896107278036934131756) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16577716439) (lf 1080980466318393428) (lf 16577716439) (lf 16577716439)) (node (lf 9445818464107210014896) (lf 1044953873154637912) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 87421711769747) (lf 8855211860285916020764) (lf 87421711769747) (lf 87421711769747)) (node (lf 11806208975238779502624) (lf 7896107283534492270646) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 53332690001999) (lf 128657893703776) (lf 53332690001999) (lf 53332690001999)) (lf 17249018097)) (node (node (lf 15100813469) (lf 8412724189696705167388) (lf 15100813469) (lf 15100813469)) (node (lf 14430101699) (lf 8265096213702441074752) (lf 14430101699) (lf 14430101699)) (node (lf 108203214782563847118798886) (lf 8781415865796572561416) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309863))) (node (node (node (lf 112711552966797) (lf 3457387) (lf 112711552966797) (lf 112711552966797)) (node (lf 15906250925) (lf 125351037190184) (lf 15906250925) (lf 15906250925)) (node (lf 12396644405983100600336) (lf 954875277229064268) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 7315497005) (lf 8191327234213792120864) (lf 7315497005) (lf 7315497005))) (node (node (lf 10537312389) (lf 13422362635) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 7896161321232462676012) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438565960) (lf 126458065109076) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 111830139851395718072385586)) (node (node (lf 88521223397525) (lf 7896071240443822080028) (lf 88521223397525) (lf 88521223397525)) (node (lf 6644342851) (lf 8265096208204882935862) (lf 6644342851) (lf 6644342851)) (node (lf 53332690018337) (lf 131956831289446) (lf 53332690018337) (lf 53332690018337)) (lf 3482023)) (node (node (lf 15235113123) (lf 864785690750451752) (lf 15235113123) (lf 15235113123)) (node (lf 5973286921) (lf 1053947873035239488) (lf 5973286921) (lf 5973286921)) (node (lf 1908841) (lf 5682263784414951669772) (lf 1908841) (lf 1908841)) (lf 3211569))))) (node (node (node (node (node (lf 286725) (lf 3277119) (lf 286725) (lf 286725)) (node (lf 1876141) (lf 1035922479140667432) (lf 1876141) (lf 1876141)) (node (lf 13490495625) (lf 8634085138372831739968) (lf 13490495625) (lf 13490495625)) (node (lf 66528037642343) (lf 828743704692031500) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 253969) (lf 3285391) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 1053965465221333032) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 9150539935839179931724) (lf 1728595) (lf 1728595)) (node (lf 15906726061) (lf 855785095410728998) (lf 15906726061) (lf 15906726061))) (node (node (lf 30238650327059) (lf 14362001419) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802505322647) (lf 8855392013067104190508) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564384981) (lf 131955623329876) (lf 14564384981) (lf 14564384981)) (lf 991349)) (node (node (lf 121506572230797) (lf 8633941003393546321948) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663171) (lf 9150539923744552026166) (lf 1663171) (lf 1663171)) (node (lf 123710025212121) (lf 136355548954736) (lf 123710025212121) (lf 123710025212121)) (lf 3260681))) (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 954868679756480552) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206509461699) (lf 7896125307828606435400) (lf 129206509461699) (lf 129206509461699)) (node (lf 108807456308923179341512744) (lf 7231916387398939181068) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2214731789) (lf 3187075) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 16107044904) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726246480931749908) (lf 8634085144969901506636) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13503516619794991923246) (lf 855785096081817648) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14563860629) (lf 16643981319) (lf 14563860629) (lf 14563860629)) (node (lf 12819194011) (lf 8855446056262632734764) (lf 12819194011) (lf 12819194011)) (node (lf 52232909840411) (lf 8855491115348650704982) (lf 52232909840411) (lf 52232909840411)) (lf 1117028512710705334)) (node (node (lf 4228112407) (lf 8265060165114212745244) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342723) (lf 8634103147273783115830) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181492323) (lf 1071953476190060592) (lf 7181492323) (lf 7181492323)) (lf 3227925))) (node (node (node (lf 1613957) (lf 3342681) (lf 1613957) (lf 1613957)) (node (lf 90068884478223274941366282) (lf 1080973869248479272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 8265105225299742343240) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117024664621465800) (lf 828750302432985110) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1204243) (lf 117653515862027) (lf 1204243) (lf 1204243)) (node (lf 91882494649641645491159056) (lf 7896071249239915102252) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 103367511432038939215151126) (lf 136353133035596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856913457) (lf 999903583229689918) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14564139145) (lf 6715389547731715719196) (lf 14564139145) (lf 14564139145)) (node (lf 12953575599) (lf 7822284278442500816950) (lf 12953575599) (lf 12953575599)) (node (lf 6241755165) (lf 16107044954) (lf 6241755165) (lf 6241755165)) (lf 1007725)) (node (node (lf 53330676293649) (lf 963856088204754972) (lf 53330676293649) (lf 53330676293649)) (node (lf 7822338331541218279556) (lf 8855337980866691924032) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13134604255219359170628) (lf 828747002958528520) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3522845))) (node (node (node (lf 1155085) (lf 3391845) (lf 1155085) (lf 1155085)) (node (lf 11068316686594672508940) (lf 1035944469373550632) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 16040714443) (lf 9150611991234194735176) (lf 16040714443) (lf 16040714443)) (node (lf 1071985919098699946) (lf 7969786161343779700768) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10537312403) (lf 11543085067) (lf 10537312403) (lf 10537312403)) (node (lf 1507476) (lf 109962706092076) (lf 1507476) (lf 1507476)) (node (lf 1777753) (lf 8634085149367948017748) (lf 1777753) (lf 1777753)) (node (lf 958563) (lf 8191327250706466537534) (lf 958563) (lf 958563))) (node (node (lf 1286173) (lf 7527091322972686172188) (lf 1286173) (lf 1286173)) (node (lf 106115691323553) (lf 9150485880549023481910) (lf 106115691323553) (lf 106115691323553)) (node (lf 12913148743045081579550) (lf 9150621013826612281444) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 17248821441)) (node (node (lf 15101075617) (lf 8634103132980131954716) (lf 15101075617) (lf 15101075617)) (node (lf 126457663258818) (lf 9150539929242110165056) (lf 126457663258818) (lf 126457663258818)) (node (lf 135805726957799) (lf 909828288926007304) (lf 135805726957799) (lf 135805726957799)) (lf 3162411)))) (node (node (node (node (lf 286731) (lf 3440961) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 11543085096) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 8634103152771341254720) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500754985) (lf 7969660049559096819724) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647199) (lf 3457393) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 1035953265466703912) (lf 4228243499) (lf 4228243499)) (node (lf 5839151123) (lf 8412679180088710447180) (lf 5839151123) (lf 5839151123)) (node (lf 15906676941) (lf 999900283486847014) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256777044238822162438) (lf 1026943867054456843) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1107986675685179542) (lf 8412679162496524402732) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 136903762043081) (lf 1117010363385856086) (lf 136903762043081) (lf 136903762043081)) (lf 8121147495)) (node (node (lf 990879889489084564) (lf 7527172387765978988572) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235375299) (lf 8412679167994082541622) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490593) (lf 792710508083281932) (lf 141302345490593) (lf 141302345490593)) (lf 3195149))) (node (node (node (lf 1409392645) (lf 3342673) (lf 1409392645) (lf 1409392645)) (node (lf 126456052375714) (lf 1035933474257109032) (lf 126456052375714) (lf 126456052375714)) (node (lf 128656552321218) (lf 8633995070778330677320) (lf 128656552321218) (lf 128656552321218)) (node (lf 128108608659657) (lf 909828289194442764) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 3288473609) (lf 3416479) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622121) (lf 7527091331768779194412) (lf 35737416622121) (lf 35737416622121)) (node (lf 117112149942421) (lf 8486529206778466173004) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192058063) (lf 999900284157935664) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12416376969) (lf 900805692213231644) (lf 12416376969) (lf 12416376969)) (node (lf 1392794) (lf 9150611975841031946284) (lf 1392794) (lf 1392794)) (node (lf 104576584816600607743361050) (lf 136353804124246) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1693419988264583256)) (node (node (lf 10805829783) (lf 8855355975473992138780) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 8855473083357955145782) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789635) (lf 5460866824533992112136) (lf 15369789635) (lf 15369789635)) (lf 3277079))) (node (node (node (lf 1122313) (lf 3473755) (lf 1122313) (lf 1122313)) (node (lf 11611234467) (lf 963882476215304232) (lf 11611234467) (lf 11611234467)) (node (lf 1062970472097464460) (lf 9150548940839411433544) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 109412288176133265261609034) (lf 855785094336987158) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5570224147) (lf 327687) (lf 5570224147) (lf 5570224147)) (node (lf 106114751766673) (lf 8486367059599694495788) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967054551) (lf 8855401042256591503444) (lf 14967054551) (lf 14967054551)) (node (lf 13577312605488510992432) (lf 972885284000301124) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 972878684649324680) (lf 7822194192156302082076) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12819292319) (lf 8486367065097252634678) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 8855464099248444571744) (lf 14832804045) (lf 14832804045)) (lf 892989)) (node (node (lf 10805829789) (lf 8855401011470265925660) (lf 10805829789) (lf 10805829789)) (node (lf 8412670172896167501956) (lf 8265060184905422045248) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906709733) (lf 8781370829800298774536) (lf 15906709733) (lf 15906709733)) (lf 3277089))) (node (node (node (lf 81000834017446539126980612) (lf 3539301) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068532865973856059404) (lf 14227767336) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6510207053) (lf 126457259802696) (lf 6510207053) (lf 6510207053)) (node (lf 7315742797) (lf 999900283084193824) (lf 7315742797) (lf 7315742797))) (node (node (lf 117108525670547) (lf 12214255623) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307581975) (lf 8265060173910305767468) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 8486529211176512684116) (lf 53332287348809) (lf 53332287348809)) (node (lf 974931) (lf 8560262135479863541828) (lf 974931) (lf 974931))) (node (node (lf 51129505521691) (lf 8264961085922410414108) (lf 51129505521691) (lf 51129505521691)) (node (lf 1153027620231119024) (lf 918834385582129206) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1008928926440472734) (lf 128658162139236) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3195139)) (node (node (lf 2886000675) (lf 126454307012636) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 8634040102376557953088) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1071957875511640072) (lf 15638257831) (lf 15638257831)) (lf 3326251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 963870381587218472) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979639883) (lf 8855473088855513284672) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454227497) (lf 7969714092754625363980) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1433745) (lf 3252619) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 15301640232) (lf 7449600047) (lf 7449600047)) (node (lf 14430134467) (lf 117661435084876) (lf 14430134467) (lf 14430134467)) (node (lf 1957999) (lf 8560262118987189125158) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 1080989262411497479) (lf 14429642899) (lf 14429642899)) (node (lf 16711622839) (lf 117659287601196) (lf 16711622839) (lf 16711622839)) (node (lf 15101272277) (lf 8855446079352376918102) (lf 15101272277) (lf 15101272277)) (lf 7986798647)) (node (node (lf 1302559) (lf 8265042150715703230492) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 1008906378532306998) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013431976714764448) (lf 1044912087619141644) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326221))) (node (node (node (lf 10000343173) (lf 3473749) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 12885426216) (lf 57727649128487) (lf 57727649128487)) (node (lf 5167996941) (lf 7896161336625625464904) (lf 5167996941) (lf 5167996941)) (node (lf 136905372803301) (lf 7969876222341210996748) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 401425) (lf 3539325) (lf 401425) (lf 401425)) (node (lf 62125695672361) (lf 8264961094718503436332) (lf 62125695672361) (lf 62125695672361)) (node (lf 990910679573217476) (lf 125358016593996) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1080995317913796814) (lf 8781532981377116962864) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12416458901) (lf 85767947091996) (lf 12416458901) (lf 12416458901)) (node (lf 1564735) (lf 126455380754476) (lf 1564735) (lf 1564735)) (node (lf 6241869909) (lf 15033172058) (lf 6241869909) (lf 6241869909)) (lf 136904835801273)) (node (node (lf 12819095707) (lf 954848888949997596) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342661) (lf 136351656640566) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007331) (lf 7231754255613330292744) (lf 15504007331) (lf 15504007331)) (lf 3195163))) (node (node (node (lf 9740205152083120300038) (lf 3277151) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 15772016811) (lf 1053954470104891432) (lf 15772016811) (lf 15772016811)) (node (lf 647243) (lf 13422510152) (lf 647243) (lf 647243)) (node (lf 109412288176132714901618730) (lf 1071957876451164182) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 10403111059) (lf 918828887084204039) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544912) (lf 105564659515436) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967038163) (lf 1026937269984641108) (lf 14967038163) (lf 14967038163)) (node (lf 132507057856689) (lf 999910180299456586) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10404098780955983101962) (lf 8412490002516081475612) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 35738221944865) (lf 105565330604086) (lf 35738221944865) (lf 35738221944865)) (node (lf 1826911) (lf 8855473106447699329120) (lf 1826911) (lf 1826911)) (lf 2105565)) (node (node (lf 123708011454623) (lf 1053928081825939484) (lf 123708011454623) (lf 123708011454623)) (node (lf 14430101705) (lf 8855355995265201438784) (lf 14430101705) (lf 14430101705)) (node (lf 1892455) (lf 7969741112153366380552) (lf 1892455) (lf 1892455)) (lf 3211559))) (node (node (node (lf 95118293049477) (lf 3359083) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611234445) (lf 1080981565829988392) (lf 11611234445) (lf 11611234445)) (node (lf 7583932489) (lf 9150666034429723279432) (lf 7583932489) (lf 7583932489)) (node (lf 7584194605) (lf 7969876233336327274528) (lf 7584194605) (lf 7584194605))) (node (node (lf 1220741) (lf 963880277192015879) (lf 1220741) (lf 1220741)) (node (lf 105015777091751) (lf 8855355984270085161004) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 125358553464916) (lf 66526963769429) (lf 66526963769429)) (lf 811091)) (node (node (lf 85837127663781805736280084) (lf 7379562406379015110684) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1597507) (lf 112162400469046) (lf 1597507) (lf 1597507)) (node (lf 122609909481630) (lf 8855491124144743727206) (lf 122609909481630) (lf 122609909481630)) (lf 3318163)) (node (node (lf 1859747) (lf 131951865233436) (lf 1859747) (lf 1859747)) (node (lf 48933166948361) (lf 1008911876090445888) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 8191327221019652587528) (lf 16040911015) (lf 16040911015)) (lf 3506477)))) (node (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1080963973643681832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 128655746220096) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642313) (lf 7969741114352389636108) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1695919) (lf 3449251) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 15435874344) (lf 16040468655) (lf 16040468655)) (node (lf 51133264076869) (lf 1080976068271882316) (lf 51133264076869) (lf 51133264076869)) (node (lf 13503521126143666995246) (lf 972878685991010346) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 963870386419851410) (lf 15435874315) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1581241) (lf 1116987273641672748) (lf 1581241) (lf 1581241)) (node (lf 15101272265) (lf 9150611998930776129622) (lf 15101272265) (lf 15101272265)) (lf 16712130743)) (node (node (lf 6375612447) (lf 109961632350236) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021381) (lf 8486511180285328752694) (lf 55531042021381) (lf 55531042021381)) (node (lf 1153045214430691488) (lf 1044926381270302758) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3260687))) (node (node (node (lf 1155205) (lf 3408215) (lf 1155205) (lf 1155205)) (node (lf 1333122667058085896) (lf 1008916274136809512) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 7315496973) (lf 8634031099575349706824) (lf 7315496973) (lf 7315496973)) (node (lf 9150666052579048063176) (lf 8191075026037589147668) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10805715081) (lf 1080949679992307723) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446953) (lf 100067101294636) (lf 62126769446953) (lf 62126769446953)) (node (lf 990910679573102740) (lf 9150639015030982262860) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1080995317645164718) (lf 8781695110963702595632) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14564139157) (lf 1053928081825529884) (lf 14564139157) (lf 14564139157)) (node (lf 1432179870104141854) (lf 9150666019036560490540) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 6510321741) (lf 15435874394) (lf 6510321741) (lf 6510321741)) (lf 1121531562716496056)) (node (node (lf 14966841503) (lf 8634031075386093895708) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 900825484630753344) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 5903633718300100444168) (lf 1876069) (lf 1876069)) (lf 3326235))) (node (node (node (lf 106507) (lf 3440993) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 963886874261880872) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 123158724870216) (lf 7449731147) (lf 7449731147)) (node (lf 1071986469458690250) (lf 882806692369694746) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1220629) (lf 1008900880973791243) (lf 1220629) (lf 1220629)) (node (lf 1080969475564863632) (lf 8265042159511796252716) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14967038103) (lf 1117009263874228308) (lf 14967038103) (lf 14967038103)) (node (lf 1085498367919587504) (lf 1071975470918910040) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671595675) (lf 9150359765465805717532) (lf 10671595675) (lf 10671595675)) (node (lf 1441187618913386528) (lf 900819987072614454) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 53332690001951) (lf 9150666047623862812768) (lf 53332690001951) (lf 53332690001951)) (lf 17249018081)) (node (node (lf 123705863938193) (lf 8486511165991677591580) (lf 123705863938193) (lf 123705863938193)) (node (lf 15503843523) (lf 8412670166292385923136) (lf 15503843523) (lf 15503843523)) (node (lf 13208400238713586335782) (lf 828759097586614280) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3326247))) (node (node (node (lf 774704907479523460) (lf 3506539) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15906218125) (lf 128649974726696) (lf 15906218125) (lf 15906218125)) (node (lf 12396716463577138528272) (lf 8265096220299510841420) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 110016382146554406048989228) (lf 8560262115688654241824) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117108525670533) (lf 13690830855) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 8265096202707324796972) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900407449987498056) (lf 8855491114249139077204) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 2023651)) (node (node (lf 88521223397517) (lf 864776896402423836) (lf 88521223397517) (lf 88521223397517)) (node (lf 1614019) (lf 8412670160794827784246) (lf 1614019) (lf 1614019)) (node (lf 6510338081) (lf 136354877866086) (lf 6510338081) (lf 6510338081)) (lf 3514795)) (node (node (lf 1417379) (lf 954857684640038952) (lf 1417379) (lf 1417379)) (node (lf 7047028745) (lf 1116998268757950528) (lf 7047028745) (lf 7047028745)) (node (lf 62129454243941) (lf 5903624713299868942348) (lf 62129454243941) (lf 62129454243941)) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p41181 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42b60f9820ca15700741f347e98fd20922854c2a50d81429e01c805ca14b11a42b950a388d202823cfc79f0125404622b9010a14305ac4d6509f8a3e167a84ec40d00b9426e801806ea133101c02e50978182028284ac46b0141424e364847ea123027c1f2508f8d322a9a846c81510260d7a820d0410399200640080929fab0a347ea481d91522072845c2990141422602480930f32229c3c08055000e3f5a843c2d30141421602080809fe3024c7f8810ca1070a6c050508187ea11f283fd015039941f62bc8482a0f70bbc3ee507981320b7283bc02900dd1e763ce8092a0eb229c412847e8f3b1e743c280548f471e8c049507380920432838c2e904553ce62bf8f38a0df1e14414506d8bde08b2835c2b7057228da834c79901253f5e7eb821ea0b7416c0495067820212f2449c8af11261bf2832c5d707d5418e20183e4a0c30dfc1f2505f862a0c3282ec355058d3fde2fb86c09fbf15fc24147dd80923fdc42c87dd043a004c0038fde9fef01243c487b11fed20064008220a0b71e7c403c887100d3f960498fe503993fa600b80931fd21dba3f6c8590fd9416614f86c09033225c40c5003a006024a3cdc79b01253ce604984831e721e6282bc29f0db5415681b835ea0a702f416b505187563cb2827d015039141363c28790a09714d424685590a5541262ac8d52848b018c1225047847a41163f188a0a0870cc4159835e8ef71dec3f050418f5a1f3281fc82f10161e5a81ec7ed10b21e5281dc0bd04f60b5a806c0bd04f6403281cc1e70b3d40de44e880e8ef31de44175035853608aa819c72d20631d4c44d88af11591f8e44887e2a05f0dbc09b8372824b04940908370a05b0c7c173477f8efe20e2815c29b1f9540a67be8584909722bc4255027857e0d62812c7ad0fd5227644f889c8f431e84049502381be0b9a419c8af1065408607982e6a03f0c7c1b8501d8c023c8a80dc3751fb702ec7ed4fff81723ffa80cc2470fd3024c7f487e88fcf229c3f35017912e1f6280ac7cd0f0b225c3c250138096024c7f88112a02302dc049478f91521e3a807cfd30585403601f807e9ff3018c02681ef1ff2091c805c7d7201322a43f4480190021f62803c04d1ff14016049806d20071e64453878ca00301040414fff806a01fa3bcc0930ef21e8a7fec79d01253fee23285769ff307bc10f4ff780a200140854ff5854e0bdc7e54ff39fe2024a3bac77501251eb644b87ac9fe31eb4400c8970f391dd63ba879e8eef1ddc4004fdb83123f3a3d4c8a70f513f4602887bb81263f443c047af910e1eea3bac7750f5e042a3eacfdb0fa93fbe0d0810a9fdb229c3ea47b791521eda7f5c0930f6e3fa6454879a8edb1db47f3c7c903953f967e887c89fc7025416b4fe18f5e221c3ed4fdf821601447eec7a91fb7229c3c04fd98eee1f7243cc8af10f13f5e3ee80930eee1e823b8c7710f4e03927eac1ef04393f4e04987fb1fa3229c3cc4fcf807a01fa7e6c2a71f9707cc1154fc9854e223e0f9822c8efb1df44474fc788d215da7e2c3b31f87153c25b4fc183f61c123bfc77f11453efe08d830e9f7b01cc2294fbb8e1e18343954fb98e3e3ede18b873c9f6b1c7c3b0831b0e793e363ae8f8c9f673d540124fb1857e2cb27d7c1f5007e08327d6c0f31f4d3eae2488f9c900722e44014fa9837e0d427d3c32305cd3e9631e86da9f4707647d0c0f5031d3e7e24885071f3b15447cdc0f509711dee3bd880e9f330c7c7cbc0fb05cd1cbe383872e9f2b1c74289876110930c8439e4835913e20d23e0c84911721f027c9c04304193e464188f8f917221227c6c6310e713e2e06182d69f1318f439c483d917220f27c3c2d5059a02822dec01f004216f27c2c1fd054a096a7c1c75311621dec43485c49f030a8412d4f7f8a9e1a3c1df84489efb227444f885e9ef717543ac84b69ef31c2c275848909453dde00c8021078d3dd60fa832e9ee70cac1978f7183ea3dbe151825a9edb137c26b80dc8ae30e1c2b84f6b88c60e1c2184f698ebe1d027b3c75f0ec619227b2c469037a137c2b74f6387ce1c841f24f61910e1eba7afc3e71ebb178c2f687049eb706cc2b94f598e12172c7abc75310d2227c4584f5583ee1c127a9c46307c93d4623284309e9f1ce438d871d07d93d3623680a09e97152c2274f498dfe1c0c2724f47836615ba7a2c7610e813d0e38d873e870b0e0c1c2870490ab229c42a4f418a96114a79fc09b03d53cf632486430e361c1279dc0c100b93ce645388249e6f03a479ac1ff00493cce14f86be8ae3118c214456d8ae202742b64f31892e12647964f2f8ea60d6445688af10193cb6105820300493cae2a9875a9e5314e43a284150cde14a4793c753109222e44554f258e8a19bc20a86529e471c1c39685c51e43226c433c8af10cd3c7e1348f1d8ea61fd444888b29e371a4c78cc54b0eb53c5e3a28539082a14ba78ac5350a553c4e3af831d1e23148439e4f0f81b6059268bcf0f19d213b468b4f0f89e213dc6674f0d8e0e189427d87309e171c1c389872e9e132f941988b069e0f0ccc19a8ad29e0b2624198895c9e07124c24a80249e0319c45504eff8a6a1d142ac848d0a512f0677f84f109e62f0277fcbbd09f62faa77ecefd16ba13ec5c64efd89e213cc5b04efb857219dc1344ef9842e08f2395c7070e553bde23b847b1955) (q (ReplayFast.packedGroup 6 0x20e445551a58ebe1d6a8d1c5350b09458e3369162a34320cc43385c30dee128a8cfc74d0ea2017c0319170a33b18e42ea519b877e12f28ccc7250619465e1dc9195892212ea8c9c3b9097d46463b1859ea31f220443e8654a31b1c0c2ea804707060f1a8c5c49109714626392811b0619461e129832ea30b16b432f51838f8a22aa8c0c7250236141c2724f7b87723dea8bfc83911461cba8bec835094945ee3b2875aa2f303fc25e51778b6216bc01251618a8245828bac4f709460e4422950878596421a8a9c53722a540de81b835a83bf077c0e880a0a2e722747855171857209b28b7c31f06e945b61298660a2d704fc0c75169a0621caa8b3c253065145960fa825aa2c701940319156a2c3018402f915f866645760e28178a2b7412c4269159913a1cba8abc5a50ca945563b3875aa2a7122c297515180ca117c40d514f81760282831c37f20c54536216843107023d028a5c469035a135c78781df0add0cf614483550679452601680af04760fe402a51478b66197a8a2c28906aa1e84404833ca1ef15340ca459d8a3e165e2ce87570b2d01ae03590f70395450e7a28f6903d5413e1aa819d209d45060d382ef021544fe1bf84df21c53cde14681ef1e6d44f60558031087a01ba875c68321d522ce14681ef05de22ca89dc1bf0ae942fe2dd90bea273008406a83ed226f17c42fa8704a26b15443ad513387160e2438247e980c60a3c3f451318a9611223eac7d5043d44be1c283c686d70dac3ad5025a04a0922459c8b3049144b614e80c306ce0b5a895c48b0a5144a62ac81caa24f0b6c3b28370a24b11a41f65123880a0f9a890c4591035447e0dd80a0a23b00a41fa843d00a6446e826806ca2331a143324fe78f523f9a88bc5ad0ba9445614f82d6a2270a7c36982daa2231a2c3ad510f88b6206a886c54f0eb51f9e14787990fce44340098248a21b068c0ab510b85d20d423b8c1570ee21ee2884c3490141441e3458f2aa20b06fc7a651038d7e1af42d98664a203140c2488fc4a1ff1aac05050fd81a2047a87dc047078d43e60e5806d21ef1e3c3e550f5870a0f2a879c5430ea543c623690c8a1df0a1c2ec86c70d413d361558f4ca1db11a426f83eaa1d716b433250e98d021992873d06f08f943961fe858300ae40540e550e388d20f92870c5cd0e09437e3618642a1bb10f403650db8a9e12e286cc5830395435e20283e4a1ab04347f08222802f3d8400b427f84fe1d6a869c37f078d434601183c8a19f0ff402b50cd9eaa0832865c81b1fcd432615586bea18f0dfc1f650c584ba020a84dc4c10bae0fb2840c78500a941de235837f07cd3bee05783fd1df522ce45987eaa0e7204c3a950698556425282ec0830aa6063a81ec37f080a0f2a7fcc6850eb521067ab85c88dfb131442086fc8f4b1e940724fdf8f0a015a7ebc37f07953cde035903d048d3c563a9881306b5111e01f827f088e020a783c1a510353c167ee8fee9df71b2422d847e91730aac1a848b78eba1d0245ac40d214d22ce80b8fd48ac306ac2b048b180be426a457c04d1fad20060268800915b03dc79b48a981624202453c4591fbd227e144905c912f066c839489580be41da448c28d1ff10156024805480a3012402840538092014a02bc04900ad195e3a186568ca71d0c32946558e861952328c7430ca1193e3a1864e8a631d14298452d8e8a14b2294c7450a51171e38485c68b931c242e4415780c2055a10ec04d043901be02f806e848f018c123415980c205620adc06102b501ae02f806a883b019420e4223809a088a10fc04d043d088602682208227012c089410d80960432087c04b021d044602581108217012c085441b80ca106a036c05f00d912a638584a8894f1c2c25344a58e161292124c0630491107e032841e8e5b1c1c396452f8e8a14ba295c7450a55222e3a28f148e631c1c39844a38e16128a444cf071e09221e1988efa8b971c242e545c38e12170a2e2c7090b891f8644f87e090d3227c4344863915e22520f8c8af03e11fc645787f08f8722bc3e147a7912e1e9a40dc8a720d11dae453876a902b229c40d4813902a204a3fcc8150ff11f9640a87e48f8f20543e3486190c62182428c86310a1210643188409073218c41c482390c6208a3e2c8630f8921f6448887c90e72244439486b912221aa43bc8b910ed21c645c88709017202c445485b9016216a423c80b108d20be405882e90b32164444487590b221d242bc88710ad211644388448f9f221c3e7477391521dca3b7c8a90edd205e45488168ea722dc3a948ab916a1d4a44ac8ad0ea5220e4558752910322cc3a947d391621d4a37ec8950df919fe440867e8ee7220c33f41f18fa607c200bc773002d1dbe3b780168ed71dac00b504f815a012482750c383460a3c19e4fd5809a3f527f7c0cd00963fba7d1c5511f45412e3a2904a9f131d747c44f8d8e363e327a9c3871ea53cee01c8f3aa1831f340e4504fa09e014285fc5b9004942f63b4875a8feb22443fa50bb8ece3c6285cc71d0e7142de3b38f1aa16b09747ed50b38d2611222b0c5610226416e3d88809068515862b0905b068542c60d98576a0eb1a1c140480990b22022808c75706dd1f661a187d9112e2012410c80b10411ed61d384488f33229c3da476d8166019480885830eda1e62049c09320ea1e62857c1af0141) (ReplayFast.packedGroup 6 0x1c446bf53658186165a9aac61526a94d8e392872307d14d8630a86090c3e359a9afcc6f0d3231d29aed35d0c0e1884521535d9492182c636535b865e09cc7b953598e4a137c1875357a6aa319c3108a40a6ab188c30f8a94a6a717fc30a861318d9487e633921f18c13f1e26b8fc69e9b02e47a6535187fa160c2414fe19fc204429a7c94d12ae0e744a7534d84e617449a5c1f504194d26055845b11614d1e2db8024a68b14f427b924aa6871d94370441b86f210d420d53418bd24b5299fc65d08613e060fc8f80a67b11942b9533b8eba0c8c39d53398d0a16e4212865ea66f0b5c34682dca66b15343b193068d7306ec1a846b78d6e027c35c53338dfe1c0c7e0829b04594cc6020807ea65f19e42e152c38e1e168c961872ca65b19e4791532b8aa60652994c54f09794c9e29b848b09454c8644d853709164c82992c19b01663fc2991c36106a1387602f80651c394c8641984a2a63f0ae4198835ea63305c498c531d84ee01fa98dc06303de1dba98cc0a700d90c463928310a62f153c24884bca62b16ac2ea531391421cc2988c14503291de63bc8480a61f1dfc39852f7815a4bda986c7110e5d4bde06692f6a61702bc11a828710363fc43c0800500a14c260f788aea00f0a3480353078d1a1d6a982c19b03994c0e29b925ca5ef05ac97b53018efe1caa97fc5a50cda171297ec5a30b854bee149907aa5f3153c8c552f780be00a403687910f1a1e143d6881b00a2084c08552f58f52042a8cdc4910a9e466a7f9c2ef05263fca979c69300fa114a833c55120cd48e60d09238a5e31a242ea52ef805a014c1d188170f054bb633d85caa5330b441ba431b8e3e0c6c94c52eb8d221d6a974c48909454b9e15f835ea5cb09cc16b52e3840e0b5a19ec19d06794b867ee8110a5bf0a1c45752dd939613c44ee52db88fa42068408828a5b300740118f0309754b5e40c881ea5ab11ac1f352d38bde223a968c099012e1b02967c38108514b3603f8f2b01054b2e293815aa59306ac14b8342a4d3068406681129123012c0d487a0871f0e3c38246e3851a088a36fc6df0eaa1b8a3f7c0d909b6047a160c1a702250aee05c805c856b019432681ef056a22bc10f88910fbe0aec40586a0856b0ad412387ef2012202c3cd82c10d410ad615b82b524d21a82963d0370e614b1638284670cb20e3c215484f90fa213a961c89b10ce170a3e0c7c102f14b0624892bf8e4a1c1295ec49307914aee2d285c2a57315342cd52b7862a0b9a95ac1b123d94ace1cc91a0a5631d64957c191031e00f404152918b564a42956c82310d946a62ea804723514aae34c85a70c9d4aa6349807d05014a9e1d583bd00494a9633d833125470acc13852a18082021294fc5230c854a767408e8b0c9a3a4a94dc71b25331d8439d47d58faa0152726ce4d1d060bbc75352978e0e13ec2a09266a52b3a84719825f1d614a4e2a587671ff14a4631785d4a51f037c252528d8a1e4932945c71b0e7547c68f88584a513142c92652878a2e167a942c1e706e94a0e0f38370a50320e4251527f8a86499a93ec6890eb549ee20a8efea4f3154c22752778d521b7293ac51109c949ce28a84b6a4e31c4c791526f8eb20a02936c5490a02462a935c6a524d321643d05267a2b21f4a931c70724c549962d285c4a4c740c4930c6210e59497e20a8528a4bb122c252525b882a19522f0c5e10e094966440886b0b85495e43e8650a207440c33141258eae049281cc7672071495613e82daa4a73cec1ba504d8052014c8268894a4a303cc0c6524f8efe1292926c71d0e7945f68be87d2a34f469c251524b8e0e1cac44d924990ce218c37985c4a48f22943965245854207e411652439fba042a920c29b111d07f638281fd065d48fe03182850f410e0e1c18491079a18bc1e3523d8b1a15d2891c37f224548ee061836905ad48e60668ff0a46f019422e881aa46b08ec7485233852606ac7fe52318af6159273cd2310af6160c73c52319dda15fc73b522f818648b60d880a0a457030c914c1b30141489e1fa8ecea44b11ac1f552238c32184c63552218ce6471a90fc6070c1a1804632521d8b4a3c8a90dc537091614aa90cc613242f172c90acf210e59484e198835aa423125c26e838b0e093e6e2a6850109223e6a907c5a50b914836389872aa41710dc21a8e0aa4131c1c903cf0b066240c2902c33105723cba901c6cf0efa2282900c6670d0a10a28ffc4ff108e1e2a8fec029086e01b28fdc527083547e62fb823282af06840668156a3ef0a7416b51f5853a0d428f9d06f08fd47c643088aaa3df02c422b8ff0a3db0a8c05051eb9ed615c48f4c6850cc1479e06480cd1bf93fc60258ff0a3cb011c01251e38b6a47863918704a3bf026404b86bca3bb0b3c34980750501476e04f8099045a006c02e51d98d920b1a8ebc1b501ae047a8eac4cf23a711a41f551b188c646c27f9c19b1fe604428e8c337239f090c19451cd8a0214241e342df817a020a16cc2df012e0b628e5c345065147262a9807d03293da62908f68a38f168c2e251c5891213a425251c390e221928e0c32306e146fe3b0875aa37b15243ad51bb8a9212da8dcc71f0c6e46de3ae873aa36b0a8c1a851b38d021d6a8d8c38707cd46be434887aa35b1d743ad43cf8d121b921e2c3c5003a0f3a8d5c041088646a61c083c6a34f))) (q (ReplayFast.packedGroup 6 0x19d433b8af4a9935324309861f18c553266b5861918e15316a6286770ce62caaa63c713176553166b5867b1671530e29f8535193953062a0853513ad52fe59e867b1add4eae2a093aaa97b123429454bb8ab22e52a5cc53f0a6a326a69acd350a7214d46554d359a6a14fc65054b78e4616dc38254b5807a52ce05e807ea9633e041945457a8ae034c19754af8a9e01e41e084529edf0cbc7b7832aa95b52b429a853f194552b665685391a6d52ae65285391a6152a629a8936a94f25fc29a8980a2d31c1c8b454a5a0521cbaa51c391097952861c89214a93f186c4a24f219e421caaa4ec6890b5618ac2ea549b8e1e32eaa4cc7210e0951563369454a92f0d3419454958a3212e2a49c4670dbd5236a46853f0a8226a25e7d493179e151c4c054938a7e15044bc54918c3628daa47c54712715236652854713b9522ea458cad0a8e2792a45c53f0a8226caa44c2b31e5d50d63449434a90f338429c8c88a90b19bc3368c80a76f1a349db5483a90614d429d89b8a90733542a089b6a9034cdc36f547f86a20ca2a3ec697055a1b8290ac66d242a4aeaa3dc67b10c551e695d9281a50221b2a3bc54d28eb05941975473891651c62448d0ea8d71514a354fbd8aa63ef2a02d4050e5551be1ce91a6a8db13d41cc84a2a8d714dc29e89d2a8d314dc2a18ca2a8cf21a440754658916469aa31c70f1a7d51861ce91a0a8bf0cc44554c998a6e150c29e8c98a8bb14dc29e8d36a8b71d7431e8740a8b313dc5ce5457865e502c0b254558ce22b32a29c71d0e09514623386daa89f152c2ca51578486455aa26c63d2897148c3a054498a7a25ba438c871113140762d1870f2039511e30d8a6ea0af415c3725059a0b21b92a22c723061d42e628990b8a34f1c2c8d3544380ce09c2a20c6310e7550fe19b8328a87b13e4785543b8c661b6a956c441255a1722a1cc6970dc1021601f8084a86f19bc3859431a8621f4a1c7c38d071d50d63ae86370db550ce27684f71a2550a63369428a86321a49b6542f855a1b92a16c345065550aea15867b0cf22bd2a15cb2b0cfa32c2a14c6710cde2bc2a13cf1d04dd509603488ab10461102a11d423284a268429f89b8a84b15042a38c7ea847150c29e8545134d508601f8080a83f270c2a38c86a83b071478a515d8f8e204c0e28333065e0ca40aa833722ba0d7403382ad0501506e337866d196950663888bf4a82f071482a541588ce1b826a8c6792585347e6a884e91a3d504e1c38463085550463368862a81f122c2448d0aa81b2e6c7858d48939313b44e4540b869e0ca2a04c329036e0592a03c7430b4a19b47c154059136212c77f5403813210c2a00c6250c1a2a3a9ffc09d06a13df62c28f7d0e554ff6309861518e545e62a783c122f14e8e38893a2a7b719cc9ed517589ee45d439853fb89ee1cc29fcc6fb0a5d4fde1da92f2a7eb1c4c8195055a0aa1cba8abc66d22ad4fce0aa9152a7e3186c55153ef87224bca9f6c1cf014145d62a9889b106645d29f5c7430b4e1c3c44993dca717129c374c83910d91b9e9c586e70dd21954427852ea717220c8c78f8f27153c9e7939152a7d30ed494853e7872217529f2c30d27c706d406b8164a7c313b493353df8c261b3a9eec89b0e594f6e30993d990c6226c39853158c5a4c529ebce650afe3aba61bc4f109f630da9eac02527a7126438253d18916454c7c8cf9109454f3e8d0889aa44f489c6f453cd8ec6166a35dc6bb02a14f2e336921ca7931a6467e53c787323de29e2c8a31e194f0e98084a2a783011c22953bf89ea13a462553bd876e114a9ddc1c5277340dc78553b785a24d0a8c7c743231d4ed63398752a76713d427b8c72a7630e6490753af91361caa9d6c2a50dbd4eae0e28176a75313bc6664c4f89ea13dc2748c4ea74f06b40f553a58cd619b44f44e79854a1af271fc4e70af6160c73c84a11c7d4e8e2789266a5b702c496d406b814e01aa872c0b121c91fa60d187e8a6a302c49a8533f88ce4cfa961c6012585476605b91d8a467013491953a1815a072a918c459246144e62359138a6ef030c9bb536d8cda4db2264c71109914c6e026931aa597069496552238c02488a86ec0ab21b948be14e922ea47b06cc91e539f8ec61b929cec68b0dc94476055911ca7370a3c12248a7816a229a44fc0b3113d49ce2a49272a69b011c9a6441b88ae106a99ec1b926794e660dc8164a63300bc98c52f38aa64bca9cbc7652531483e336920ea55719ac95552218bfe48828fcc2a923f14e560df88b8a38b14f48e253938182427244ac0a5112946163419184a667179499952898ebe4a229c8c0f3256d0aee01a82baa71f06e47874f858cb63e129c6c5a70ca94e2e37b852ea7130a94050538788d2133c8315385864e0dca9c1c5150b294e0644e872ca573078495c537f9e3a09b29bec503096d4dee302867b238d4de614d8230a6ef0da40f5537583e608ba900c6730b8543f69008660a18b3f74029504f8056413a35dd0fd02a50b1623382a50cba1aea0e1c8290d920a2c7fe848308fe070c21990c505894dce2369371837e15ca371c1ef0dc5269629b89a4a6df3b64772864d1d414db61ce920ea6d74dac9b686750ce632c29b6d36b1ad619e465e536b8cd619bc3368cb2a6d32c1433b8cfe899313b424484c8934b15142a189a4a6cf152425c47158e2a) (q (ReplayFast.packedGroup 6 0x340c63a8aa32aaa4ecc6608395264e20e49e2552fa5463eb46c252a38de254bc62b8d372546538c3b2847b1a8d4a8e65184792546351aaa9c2b70d9d54c67d68d48aa5f3eb4378951f2a62554ca7187652aaa54bc5468b2918be33b46b082b709f21cc444d88a110661f8c99383f504815556a7187650d1e547caaa955b08f6341aaadd51f0d1e538c3b295552ab611ec5535563892e1c12aadc48b2a3e1a3ca7187652aaa14d431284fb28c7518c39855558aa631145258c7909ee1884398889b1066212caaa55539f5a1bc4a98951f2aa632b462f8ced082a0e5427c93271a3220e40aa88a3285a3c2c5d15553aa3e3eb437895312aa64a8c23a955aaac311e46835553988a30d427b847918f21d94344875b1ee606140aa82e719aa0c4c426917316d154c66b18c7b08ea331ca7187652a4b11ec6c3546391364fce41984a527cf037c81652a38eca1a243ad8f73030a40b2378d51f0de233b43788d5d0de23eb49f394db1a6e538c3b485371ac62ca462f8c0b2aa619c427c85fd0c565582378d51f0de2340c3788fad27ce536ca8f8ce129c61da4a8f85351a122c2c6228be92aa619c427d83310bfa18aca9291688de33eb49f386f11a8a4ecc29e94e30ed21a3c2a9848b1b0a307c63a8b3d2aa618ac6bc8aa30e1e3eec8ac889b101e21344199043264e12940e0839101be063c9f98448989f104c8a946f18a7a3eb49f394e30ed2536c3788d4918022c8427b95530ce20cc42fe862b28c645a2378c53d2546313c33884f72aa617f431586f0a54714f43478553254613dca9895530bfa18acab08c190e1e3eec8ac889b109a20ccaaad555264d558638586f106624f62378c48b0e161a3c2a98b370e1e45649f5884d0de255561c884491ee64fce20993f2aaa71a3c7b9816104164da42ea83af1e5954c638595550fa651948ac83910e1e527463752a38a7a1c2c3478553184a31ec5a184f5066251943a983910ff2114c03392a315514fee209839108914f9ea8f93e719da4f9c5928fad1ac62ca460583312a614f9ea8f8c7f1f5a536caa9870b27ce17f47d6956108ea2f646638afb06624feaab0c70b18f655549fd555d82aa3dca9f3d51f18fe3eb4a6d93e72aa754f46848b0b188a2fa438384fb240e53be9c88b88a7cf1c2ca8f8c7f1f5a536c9f394ef1a92300462b8b2109f6550e903939117354f9ea8f820b1ee65574344815518fe536ca67954309ea554c5ec8afb06624da49f39464aabb3dcc0aa8c7f29b65574aafcca308ea315aaaed4cb2a86554caadc47b1989550e38595552a8630d2aacc31705cd555e7c7852aaaab2f2c1988ae6aa87550c4418f8f19a9554e245870b08660e5427a84a31a3220e4a6784151156307c1988b3caaa330041988b20aa87550c63a43258a460c947a24bc788f211d45e3554f863a1cfa8dac32f236a0caaaa6c2b90d9d45ae0a2916aaa971a646ac5549995a335469b53018e224c047bc5547872a3de28cec689233955163779266a7c307d4a7d4c998e224f8263fcc9918fd55063899540aa8713d41ca9464aa8345fc993553f872a4c9aa9ed53d0cfa19bc582553d990619c4574488b8916222aa9dc18f032602ec041431182360c42a9cd153198e10546c2553795ce183459b4cd589163c5a5e6c3951a312efe5df8395179931fe63f853f0a6a31f263fcc7f0a723352a9ac6ef234d4fee64c94db299e4feaa99c5ab23c14fee431953111364feaa6dc74329b554c664c8c5f1a6e4f0c27c9464aa5f2a343128c5ea9df53bc337867115d92c96592866f0ce22bba592cca70cfa2c92a96d52d0c1a183c51d53c3995a0e5462f53698b6216bca8746fba6d219ac3388b068de31bec37893c2aa5b30f43128a66aa5719dc8b4552999da13ec6225527856e09a25d0cba109ea2d9aa92c70f19f9548e1598358a7a32df427c8b60989f36143388b42988f12248d34c37988e313c61b95229a3314dc9e84cc99cfe15fc7794c479992311c68c4cc9999233ac2798c3a988f13b427c8c469a3331742758d18aa4733442778c42aa431c4c3878bb0aa3f54541e183b10406543a7d1c55101ea3e8c8008192aa3b1c1c933551b8eaa1752a8cc1b1031d545e425852eaa2b154407a9513897a124ca88c4951e59543e012950d82c23dbaa85c0990add542658f904b1629541e15c94deaa0b05840124e759cea15fc77351ef80ca47ba5a9c1d9032a02e40a54b5196a62d449558b4eaa071c4c3888b48aa03027c04c82daa9ff1d143a18d4297fb1d143a18bfca9fb14fc29a8b6ea9f70a6412d54f9864a1d02a67d4cf0cde53de3388afaa99f2cf433e8cc0a3e3533c338866b16813e863a288831f1e15442ac904b23e205540e08fa0a997532c33786710cd62bdaa7ad4f51a8219c458e54f58cd619dc58d54d1a9a219c43358b3ea9e753cc337867115f153ce59d867d197d2af6338866b157953c62a880f50a3212faa77cb1b0cfa3272a76c689235953ae3358671164d53a62fd94e788d60f92a72c1bf06554fa634793e8a9c71a3c79554e1972e14e45b854df8fe6203c1ac835f066e070419481950486019c13654dd866e07041ae54db8e8a3512a6ccd6f073a3302a6bc5231e8551963a29464a9ab218c406835ea9a70cdc79754d19b0219dc59d54cf9b0619dc59e54cba99632f433e8b38a99b150429f89aca997) (ReplayFast.packedGroup 6 0xb8e17186f119ae354a9fdc84f1e2d335e37882e319ae35ba9facfcd2961335e9b493fb27ea3e7c17186f119ad4fd69fa8f9f27f54fd69fa82e30de21d0c5988671272252445d587130e0e499c27b8cf6a923304c1988b30a7f70b8c37893fb0a6a34f29fdd3f50e860b8c3788f7302aa4feca2393a31a41511e3388b30a80f13c466553a38e0e4e8a9fdd157163e2fb41988b0ea7eb0b8cad453b38eca3e1c1ba53478a72329a989c7210e0a49c62da9346a2e71a2c1d98448972313b468d435da96e0092171c2e31aba2e44171939117461c4c1ae8a8ca2b7186c54650a5875a12f27d0c04707922fce011820c97230b8c9d9435d8b4a19b41ae4b15a626171220cc4f109ee2bf2171c2e302020b9c18f8418873f0e7c6a28b9b17e62a02559c66d2b31106620c8f7302aa2c543a28535163e4e447cf8b91162228045598d298cda2fce2d2861b24e12e46384867b17e629d45f78b910c360cc49fa4bf38cf616945f987131e462ffe30d8a7897e71c2450b8b490c36429258fc4f122b52c5620c81010aa21bc4540839f16423004aa88d450566186ca6f4893a41e10544328f8f0a591e96281918a88330404173831f1f5a3dcca7f888b02aa1c2420c8d43183a2cec29a833111063e3c8258f9f1a5110667d684190a6a352220cc5a51f5a222c7b981550e1210642e2940710ca3e3c3b5904b1f3e2fcc1988b148ed72ffc1988b1e88333eb40808f7302aa54c42d294ff111615443848f9f0ed6106427384bf07221724432886b1f1e2204825833117e51dae7cf9509141a213430e886915ca17241c894f088333e7c3848c251a5e0cc47d0439f8cda52fa171d36905c50d7630d8f2285c70d7437894472b0e4e4427b94db0e0e0b8c59e8c1f176652fc90342e389ee536c383866d1ee6055417188830fa655247c78613286245cc5cd8b77176a51948a985530d164fea171cf7302aa169427b94db0e0e059caa8848b29220cc447288e7157e1c4c785915911362134419889322a6129499382e105c610641cf876b0f49524627b866d16ae1c4ca489598a88f2fa4383959b29b6561c585833110c6226ca778713288e1cb21aec35d2b533eb43788d7486bb3eb41ae8d62ab4f1a2c22955a38fe220321aed36906b950de24b85b529310d767d6888b27220d72802c49723c5222e33d866d16750d767d68b431f5a568c5db8d8529fe569c195832902aa090c29e870902ce249c4948c251a920cc4a2f94370dce1d4c4408851082e1fe4435888b0ab60d7419c826f04d2483c054803120090d76384853d184a0cc444188770ca21a5c3a987f904d20ab41ae55a7866e3dcc0af835105560a741aec53d0e1230946a48331286e501c66385fd06ba1b7c6c355a58eca441aad1cfad1a1156863899218a88719eca21557b8e123cbaa21c6132af6221a1aec7090e8a19ec29e833110c6203415c835d057219ec29e8709066222043fa87d3106a122c0e085830cf6129406f944326554c4e4359312ab3f16949385597ab2e1cc2acec6010c362a12a18c7090e8650c2acdc67b0cda2c12accc72b2b2f226c932c86724c9484e1988ab0a0e70cc48399212ab2b1ba49b65593873a0e64615559190de1f9477c54378e8650daac7d4b10615563618b86351e855176a2e8cecaa1b007ca86557399da454c69b54dfaae6537aac5c0fd2b1301e4995554baa963582a15c6691e5650aaac3c53d0a6a3382ac2c3991911560e1598268a8831d7438f831728813e2638e850f1f1155fe15f957eab03143c39f557f8c2e1b3aabec41305720cc438487530ff209c4033888110d6483c1c8844aa98b531433586710cda2cb2328c5a50ca155eeabb926483fb07f47b74f578e863d5c95d557984de55de3fc886ea6ff0ae49bf4cd78a7a14d466b557589ea0e64993557390d24992ab8c39928c955be3a287431a81495e44085a524ad55b62d387170d32177610b85dcaad70ecca78515797f20cc458c4d199f1e412a43ec415073a4c9c68c883702aa21f48ab832eaad30e141e44c47873a311aab3c39d28c950a6a14942aaacb3e3c4325561a2660fb2aaec709280d556e1ce93272aab1ba42e550a58662501a775d0a509c938de1ca8eeb086e38daa2fc7430ce2517aaa4c70b0a7a4f628adc71122b5550e15987531e5e1fe4a9cc337239e09a2a8fc2b31df1534e24b8f2ca78b0ae415b8a26a5470afc5605051901a410a378c6f120a254e437890512a3e31fc9e292a30e0e33b46b094d326d2302aa69cb291aba2c94a6d82b90662220c7c7954902aa534c19553c58de241449e29539a9c64a8c39493690ed14f1695186f12a3e31fc9e2905129b6532c6818b3d09ee54e49b48c1eaa731c1c903939117654f1637890512a3e31fc95194db29964f146708b2109ee54e49b48c00aa731c1caa153c5aa3e31fc95194db278a54beab08c88a78b4da427b94cb0e0e4f14a978afb17b2481c9c88b76aa5f13dc9c88f7302aa3354426889d22b21cc4389862114414f16a658cc51682308c19888831f1e557466a52a3aa624a8c9d9cfad1ac54a8e9519369863e4082951c6f125460ed4a71868f26d241443b453698c763dcc2ea81610b5e3cb2951c53529b6547ca678fad184a2d0c68483310e16220c7c7955d2a71414610593691ee646740b090508de34a8c6a2952f25463eb4378951f1aba)))) (q (q (ReplayFast.packedGroup 6 0x56ce07682e6ab6319f413855af98de183c52555878566099aa2ed58728b956b618780d90e0956ae39293d2aa6f54dc5a155a181da0092933c7072a42499aabec1bd02a14fae38393eaaaf72b9c23a8afaaacf1b0436f555f855208b215ac29505694c2e026930aaa8b11d463d55298c1e2a8a0e7c5831cd1057601280a1039e05740c744d189a213840a554ef9bda3ac411a8e90a90f1544781802501de12e2990d487264254a2a6ccc7b072a3422a5fcbcb17b20e545f44fbf8e4a3efaa4dc89b10662e849938c45191211d46764ba1aabe34da5c3cba1170d521e63d8d0909ea358a990c4f909ee317a7ddcc2518322f2c5f48c0126423eea93cc07d24f15036a0693271a1151fe06a8704a7db154498884b883b307649f653dba7b63a0c11c8ddea8d34d745238c6b0c1e31daa15c7110e1e34929fac29f05b94f6e11b823b1ba549fe38384ed24fd44261a39108a437085c11f4f9b8a9a45525d6c071059e0a0257ed469290d2b763b1887d8a9a222a179d36905e51bc60ee859c85e74e44179439f873e3d2a179c2e329de0bca1cfd14d08423d42179c1fd09ce0e7c17944cba94212fa1cfc2e31f36526a179c87d0e5207f4a6284e705c61534378839f03ba03cc0c790f727ea08340af802303ee07d4a3f8329013e0cdc155843109962b749ed86490576541c0a59521020a1cb479188990df2169440182f31575132e84f875508920e445a095a1157d0e7e171887d0e521bc40fe94c509ce1534a6c839f03ba03cc0c790f70c92340415d93f5041a057c0a581f703ea51fc0828329066e0aaca8395210e5a3c8c44c86f90b4a168c40182f317590e7e17181fd10fa5314a6c86f109ce1534a5f85970996155cabe85690eaa46d40aa80f327ea083401181f703ea10c4194844911720e44961839f0b96483c2fe861b2a0e2a621cfd4c505c6153443288691f1e0e7c90d8be92856341a56ecafd09f213b456e4afd95fa13cc56d550daa1a13e42768c4aaa1b30fc2798ccc97772eec2798bdaaa130e647ab55078e4217eaa6cc4e72935517e8eb814a90fb21f40fe84e705c652fc7d685971a12155cabe91b51b0a05545a187091a9214dc245852b10a2517c61254bf83ba0b8aa4dc2e32936165cabe8577013e51faa4dc2e30a9a07448da817f28fe027c2bb85950eaa4534227547f86a2510e8b28328a87f1c4c5da5431a3ae063a7e2c54d07663f1425f849328621d54229844903123d442cb54318a9a167c2ca81891ea2112aa15c3312a0d4f6e30c861315c54bb604b809506a146461bf83e8a20f119c05041fda6d207f27c8c6031af5340630c861b0c26291a0fec1fd272221f60808f7302be54341718f9b0a9a21f49b384bf1f22124c0238d009f230b8c0ee85969a0315dc012809f03ea51fa43ec51705c507f69b4887d03fa34046814d418a6e150c64e4d0185c61d8c883942b167a307c19894691a8a5364a3241fd90fa07f468082e30ec6441c6a093db0cda1d0c38483311a863e4429b94650fa60e648ac8711293630d41ed8c969f230cc46518d438cda150ca184d4185c61d8c8838f911801340643e81fd05c62fa46708b0b0ec6441ca4383310ec6441c2d2866d0e861c24a2f8851191210548c78243065e0554aa2852e997b1c4c90a4c478e4617ea58ec7431a0521f6a6281fd1a863404a349191188e21f465e8b392ace350243ecb1d10fa331258ecc9f163a0cc4a184c47a9b6311c97693db964221f457d51919802307c7c8c87d17b13406a6d8d43290e34026a1cf91232214dc6a38d4329b946469ed91911b064f6c8c88b4127b64644a6d870905c6517c19888510fa6351ca32915907221c447b994bf1a5a1424ad45191a322311e59e94db188d464630994db05c64bb4590848b29624644a3c871107222b9c58b85090e62226c42595aaa7b7308c6a18c1e9467186c51952ed8662510c15c8243287e55ea8c8c6132b313e466818d071a8716943098b149a032c2c5f48d07188f0cc438493da983b0e749764b3b8a3e4642265c5090b3d07f662384cb285230747c895091676350c24581fd29fe32846805509988e132c60e95091f23311c60e8d0899af40fc2404c1d85c615343af850b111707742cf44cb988e3eb444541fd9a86122c29b82e30ece07842a692b90b3e155c26584d10a1207f463981551f21222e9b494ff11161c241718d0919ae2cec60e8d43066214dc44194651f1e0e441cc8c730a1256ae7b995a9891614dc2a681550a56454c2ab84130b2e05fc2254cd785c653bc6848d490916335aa84cd4910fa331a623d50928523eb49b494ff1a1232846238cd129fe331c43e8d011675311e3b58c46aacf0cc4ab355099f5a5422abec15f29c954269b49508aae3555c44155518a3e1042a84d5091b095526abb8270aa630b8ca6fc76329bd54261718d2f1a12122466b94ef8ec6441aa6fc54d0eb5335e5a18c25066253fc445870905c615346c382b91a9214dca2f88631072214440684a501be335c0aa957d0a5d53766a285371a053e461cc8f910a5552fe6118b4118f20cc4ab854b187321854a3c54918ebe14742cf546f813215da650cca10a6e14e46434ca199be150c65052ed873230ca687c3970c3a4bb2680cd01183a32fc198946e988f343c6238ca099af0caca6e818e99a3122c2468cd08de303f403c81dd2655) (q (ReplayFast.packedGroup 6 0xb8a849c0b7212558260c181648f3b01243ce56078bde448ab02c3ed2ac2008c17f822eac070e1c7b591eb0b660fb29d0c57d033e4e82b00c1a1021939e632e8e78abff16b433055fd9d1a0bbc76255fb815e0152afcc78700a5123e2d9916c8193032424784c6abef197421554958aa203d4a4a55f5891213120e4c0ad0392405402955f387724672a52c53d09ee5292927d24f0e5557c6346876505a21b72af7c89b10664ba28b6c68722d957b634495eb87724a428a6c42d0d164532a48c5f72abd4eae19993aaa3b30a2c8ec450b8e3a142a7ddc6811f75520e2a594908ca319b432851738a9e45ca95cc76725714bdea359482a57719b495d4f4d837e3d32789c71f1e25070e3ff81c28ac3012c2b04ff3809a3fca8a2c04b25ed1dd60258774889b06748a2444b889a1d6422555cb8336572aaf4c3f5005a014aaf3c7db0f0e0144003821eabcb018491c55e380723ecaa3dc70928f549263849248859f0b3c16480a0abc314e43e955df8b6a0f92285c50b0e71577643385caabb7202c35355d9857e3cbaaa3c5432a8d575e07d95d2abab01141e3432d84960cb2ae9c51726cd40de81b872caba30a7c9154585838a15042c25059a0b21b6aae3d5c71b0219d465f55c78cd619bc66155c5808201140c655b99cee0b6aadac2fb0e09526e01280e702c21264a4d557b8172020aab1c5af076217529e8c48b094d2e1e9e88b8682bb081c0ae55378a7e4e8a8d5c5511e0646ac012552d83620632a89c02502c20caaa4dc11701b95036392956295bb0cac0d891b484d307cc7df415d82ba09a42738add264209a25dec6ad1cee1b825ddcbbb09da13e45de46d180ba052a134c2690d12537a134c6d102bb09a40809513262205740ca83c3040656cc0a29486a6230ec424984bc9f771aa43304e178cfa19c45ea412d896604b2368c26902ba1b441718e17293a1aa41058203230a5364ae74e17a6d230945a18aa918f6358c134815d1afe184470b868908a60acc1d793110ba2503475d4e179a1214f470b4ba18e424f4a36ad2d10dbd1b4617186d50da218ac35486de8da309a434485ad02ba536410586d10baa080c1c895cf004a113c1c2870d29361cba368c20b02ba09a4a6c93690d121d6c2d685fd0da21cc4330918504b2104c0128425071a3eec382952d0b5a4afc5d0552da7221c9a99ec573267a5392988c0f326224082a6cc16101da064a36ac6d505c551961bf8f2ca81b1b641f35277aa0e3d4a73ec6250c1a2a7a36cc09f2ba51b56134936902ba1a242d686d51cee3e2c227842503221b640ca4e7785320a7c33046d981a63cb236ac5ad0d121d6c36c86d51ceb46a48c2426984d206049b495b89c2f3eeca6c946484d340849c8875704d215341718e670aa615449b4815d01e606340af8e169ccf1a2431592769c2f57442b986890dca1b842e886ad06a20ca432e80a1018a051c9908fbb1c2e33b46568e3718bd385e73e8e752af6399c1aa82b31c2e39dc21e8a5c9ccf15fc7334fe381363f8a5e6d2d1222909a69b48269053a571416b4269a6d2154c299854d05c6154419481f505320b5c04c95d527220cac0b080250652090c2d682ad0d122f348c286a90da646342ea870507221c349908fbb281a1fcca32872f2b6a226ca9b952d10660cc499382690cfa328aa32cb43198e3424a328d48ab6b1c1c397889b114220cc3f195c72bae1d149938b0b2b6a3222aebca811df234fa5e6c329048616b4344841323520e3431587050e1a4c8419581551f76575c44d872f1799575e3f8884b2bae5764198867d04d1576664491531945575e5859153164157562d68689003a011c21485d50da64612ae9c09905ad437601890dcaba31a2435594152309573e1c08024ab9b0434006881aab970324086415da6d20572a6cd4d9198d572623a8ae6ab8f2e6c9938b88ab87193412354d3871a10a20aec15d2a2a534aadcd5c70655534e344815d29be572499095c2a7a34f4427d95b8a57f534c95f55c98d12537c2ea82070b5a0b8aae1c2070bfa1a24a6f815d293a0b8cae1815502c2061c3ad86d1230a104cae48f2d26722f3663d8d09198e2f346a455c985c6461420987311e5a4ce47dd93911741561e1989586ab870cacae195c783624e448da54d3ab56534aae1c68929be0b8c195820b2b861b44ae292ccab87080c10595c3010657169c892ecab87154c99c95a1031d548e19895229bd337a475682351d1957060de814aa8df0254a3740d589360354173519982363efc8cc95bf854e08b2adec2ab0d81413e11a904eab7711a41f355458e0e4f62a5fcd632a8a331a773d1b1089139f673e8ee706aa3ae29e1c553084a11227ddd4bf1f752e8644d88a1114a20cc3f1881327862e84add8c6f15ce292ca8f8b68ab7715fc23a8afb208629725d0c89b10664f0c4258c7f174214a42458c8908ea3112adac67d240d4f0e69b8ced27864c9aa38c49901b9337e668947119bd05760ae83b1077e154434494df0082081c17190010b5a0264214866504b204047968f03025a521a8d5d48701de04b60b080dd025a063a0aed1ab0d12537c10382e30b5a461435586ad0cca1744ada875720420b8c12c804105ca0dfc1e3807302b956e65ad8b6109ee2d9aa06c89d106a1cbca065465866219f4a3255b3ab663cb2adbd50707c956d6372905720a5) (ReplayFast.packedGroup 6 0x5cd604b80990d7d594e1418285050e0a2c7018e012ca63852b99c3611c0d5cc622d8e14ae5f0da4703572d81620152b95c0b70d9a120ab94c65d0d815c9e17e8e06a5cb0a64972568b88ca5a2ab92c2f71c0d5c8e7f78dfcae43101c01d530980c64c22b8fc1411c0d5c76707971b828e381a094c129016e5c52094c6c70bb208dc14397191bfa06640d08128ae330c9c70190070fbe202c350864b0c9a3dac7065717810e176411b90070fbe202cb8b864d105a3832094cdfb025237fab8bc6c70bb20a1c34f57158d8e176411b900f2e27018c030970f9c0644a61938dfca01f0a1c02688af0f42403c0f681ef10b2097470186a1064e192c7b750ef8bb21f54894482d811e0e1c23186c70ae210c4219864b08fe43bc42c882cae1b37fc062819d220a38223eac003001e1f52b85c5d7036611a42fb85e91c02384c14382372e16028405f8daf07fe5c44706970f2e195c46032845721115c3e1ed81b308d207942ba570d9ea6135c89b570b8bd2384c2fb8e01046e0a1c2eb82ab054a1ad47048e0300c607bc80388af0fbe20bcb8584571c1a381c7a984df028241ec6d7570b836611a41f783db0aea15e43668457090a38342199412ae131304086507ba0f637eab83c3551c115c1642c86a4ae075bf40cc819f1bfa3844b80c4df23ad5bfe05696fd825637fa442c29708b60f941f384c109be13542eb8e111c1e06ac352923110ae22122f3c12f1c0d17862f385e0adf710149a052b18d164ac2b7cc67b0cf22beab7bcc0309ee2f7ab7ac4f715615bce26984cd0e095bc626b84dd1f815bbe7858baa85eb168c17a56ed96862ca427b8b0aadd7283c3078b36add3138c38256e788b222c2b72c55308915b8e21e84351c19420605890812c5d5b8621a92d6adbf11aca4885f700460fb29a4c43d26915b7622d96d2adb7011c1e6504d814a4132b6cd6d508fd5b5e21a962f0c9a5b56413881d083958be21a962ea2530a5411c908882b306847b087af0f9e04348948158ada702c41fe848320de014ab68c32f036e0ca2b67c1d50b2d53be9ed94eead9b196c19744c5891a1312b65c1752549252e198833312951ce63ae86810db61aa48ea91d309ba1ce201dc03b00b95b2620a80691c7152662489498ad8f15340ee8b3aad8b1d64372527f8e2249fab61c48909da12928dec76323794df61dc937cad83152428a9192ad7f14549b356bd8a0e03ec97c56bb8d1650ea902c3232b0146de33b92049bb31c7c8db4dd19ba219346ec56b982d6072ab5bc4b307955ad68d8844ead671a3c2ea56b181d6045c283814ead5f1d0c337854710c55ab630c87111e41530e5ee854112f53c8679092baa94f150429e89baa70b276c2a08d3697ef529c2a0853b17ed4d1e9c282809a67530c9a38d32a98353044f0853b1a655aae3a1866b2a395aa617380430e2d5a9e19a854110c55a962ca96a38eb21b6ab50c39d25754f7e33993deaaef19ec13895770b915a7e1b19394ad3b19cc90c569b8f020142b4cc0b12bd13d5e3368f56ad2f1c4c81b5695aba21b6a36ec6b10db95a4e15d814a9fa702dc7e95691aa0e0f6c324471784a6096410645dd8e2e17728dcc31723715a3e7488e5505de3b22b46c4cf1ea55a2e1c68430a34346849d750d180364342b44c33106b15a1e10382d8ad0b153c1df84b6ad0756ac01255d188da5742a72c1b929c936fe0d081991b7d5916057823b0d9a5912b40c049015e0a143cf567f8a2e12fab0ec54d02c955ee2a8961ca5af0de420e92d7074500d601a957aa30312448c0554189ee5502b3ec48d24bd59ee38992609f7716cc7dd56798da60b12008c009016201543c5882f0f121ddc008845b0d924764849879d05864d4419d843b087241cab3bc55109794df6248937caceb1aa48a3567385260882b38c701061559be0528054acdb067405a87a2acd7153c25f56698e1615144315665acce599454a8aa50bfe2a72b33d6672cd22a4c3038a8eacd318043098a9aaccf183c30d86211ac95996b328d710c16359ab32c6050c2e35eab31c61d1ae159861728374acbf08ec02b565d85561af2449c5391125596e066810cacb3186c4a0565788ca4b3ab2ac19b0391594e0fc85eb045959460638164ac9f1ca4324564d8f9e0732b25c02900a55926389871116b94a1e2a49286ac8f0064b234fd385163f4c8ec564780420f22459ce091bf638044598e02a083066c820810aac8b0a1416356438d221752b20c75f0b3d436605a90d8ac7f07e4150822a99df352c67784f71acd58f6231838707d958ee8569639862658de02182e6ac4f0a7c83c8f32abff1a0caff42f58c02177a00bc2f52c4e012c00b563599ee145c6a95633a2120ca4845836ea34715648d15631a5d21dfe3bf930cac5f115c23f450b8ebe142aac0c71d2b0158b6b168024a70715243b19382ac5b03a4173544b86461d74a2551b7862e46da134c31504d24662925c70924961bb43758f82ac5703ec28c84baac530404173562785e20bd40d3810cac4b1194214562381e62d4ab10c685237d587e2a78452ac3b3c0c25b5415a82a1aac32f561b866e083c185561986260b9ab0bc5a510d617121b9c2d10eca0dca9ecc7070a8e0ccc9ec5615808e573a8ccc3152331495e3849256ac271a348bd56118656035c012560f8cea295ab06cd6d0cf232fab05c2570496))) (q (ReplayFast.packedGroup 6 0x5b8c22b971b1c1e160c1f8847d11ea209440d819b1bf643b426f91e3023d45067f0838706fe382c22596e32e360fcc2fe971f1bfe383c2c18c2b1e7638143668c310ec65b142cf4fe188d25c7c6ff95bb07ca130426784df1c1e37ec7f08e010bee17bc70a8e1321de439e22d90e6a1df022c141828b2189439e0cd804b267e160c36283fb2b9a120a7f0c46907ca135c7f090419ebe384a7f0d04108d25c7c6ff808b02de3f841418287218b425c7024fe1ab76175c23483e50982137c6fd819b1fc2382499f93092bca5c3a820c46907ca135cadd845b226e38527f0c2ef1fc259ca0b7c2371e763812045c16f1b5e022c1f780951c0e051c707803b07e2382a0b7c08b07de4cfcb828e01013a0ff41fa83ff1c1e382c709912320c64e1c2eb85e9098213547088e151bf65dcc14a97472bca38240db8dfc81174cfcb828e010116116c22c84571c2a384470681bd037e06e41c38dfb1c1237f4177816f1b5e5dbc7f782391ec2384c3c396fb0d9757a4705416f8116115c70684591c2205bc707840b2d1905beb828e010116116470881bf1c1206f46fd82ef036637fc0dc91e708ae383499f8583228241043d986cb105e1b0c0acd76d0909022e0cb808b1c1206ec0db81bf1bf6479c70881591c1e130c08687b310b648c20acc1592ec5022e99f90ef02b236bc04596011bfe5c14700804d032e0a4c3cf87cf02de37ec0de8e110afe3ce436181cd0d97025404d835306aa0b74702416fae0a3804026933f0116065c1498ffd202e0bbc11180130ee9022e99f97051c0202740328061011638346fe8387036a06dc0dc8dfb1c123844ba384c109860f942058e0e82b34cfcb828e0102b20184001800d1bfa06d40db8dfb1c1243148a04159ac0237fc99f90ef2e0a38040cb8d891b16439c70982392ede42247088293050e15fc70481bb036e37ec6fe91e700ae1e1c3c587cf02b220bc0e6816f02da229c3658f2ea1cf58046ff933f2e0a380404e92f91c2a17a48918e0b2e520a4c14682871c12380c70281bf2cf23844af496e30afe439ab94c09d25f238542f491231c164cfcb828e01009a065cb91cffd0f0a57a297cd33f2e0a38040268197013a0a547fe87852bd2014c7058027000a0dfc20285d107ca40f41e484c125f23fc4b8bc4d51bf5580699f97051c02065c0d781ad03625c5c6fd533f816202d4bb550ef8bae5c14700809d013643bc6d7971f1bfe580420684070816384c7058e0f0bb2160c70a97292e0a380402681972e464cfc40d88252eef11f4bb6c4330ae14cfe1c397051c020a3499f8e02ae475c14700804d032e026c70696e306f211f44138825103a206c20e828d050e192c7018e0503ea09cc12d5601ae3e37fcb828e01013a0f9c1f591b106fe1304706844b00ca482c08c8dfb1fe638240db81bf1bfa38442938c28a1df175c04e960121de0f9c1bf97771c155806b828e010526086c10a8e091fba5c8a877c5d72e0a380404e90ef1c1e5ddc70591231c2608e4b0080032ed95ddeb828e01009a065c01695e92eda1e0410b87a9103601840068dfd021606d46fd50efae0a38040cb809d013610242018e131c1608e4877802d1c2a1e74b94c06300ca380cb948e0cae2f38246fe91e705260bbcb8b5775828e383abb9c46108ba3854706838726815dc67998e149fbb3f7402b5601ae0a380411c976f1c22100402b87810f0a1ea49198e09037606dc6fd8dfd0986479cb00576dae0a380402681971fa201846fe81b5036e5db2877c239052a43babb7d7051c02065c0de81bf1bf64bec704576da0f63822bb3c3ff2ecd5dae6ff971f1b5d5c8e0dd81b72e4637eabb4d7251c115d9e22c879caecb1b0c799571780c21dd2b82c09b256e3f2ab4dc27305b522be457881b000e5a6a96fc0a123da0a9c14e8e031c02381403181ef2e0a02bc96f83ff2e2d1a9614a84550d495d8eb8d8daeaec311ac1f6575f8376047a857c0c3215d5d76382838501b23c0c24d575b88ae5d661bc841caeaf1034709575587de0fe41f3837f1c155c162ec90691c2949ae1508e0300c60a6c70282a91c2a012c14180b708b61b2493548859c2a1b2422d80b70bae0a0c04f84c107b622146fd804b034e5d1c70082a11c065c1491f5747834e012c17790d51ffa404c80b801304454356006800f21a922161f08884856b117c15a41299bf6023c2eb84c103de383cba38e09053a38141558e15013e0f847af8e1302525c5c2008daeae8f0a0c0d39746a0fb41f42ba539586c24e52ba9c4c11bfe1444707814b0b06137c7088459033e1592ba8c05b01895d3e26f8e109e73116479c574d837e15daba5cff51c0d5d262d991e0ae8f0bbc7f08222ab9b20a441287ad2b995d1620685ef23b60f9a18ccdff2e72012402780a31c1e054c17e831905f238047048293033a206c03180031c065b4c13986c305b15d0e0ce828910355cee031828f1ff95ce6b9c973d2e765d060958e06ae7f0224047845708b2116c7068e111c2a58f4ae8970b1c095cf60998e06ae7304bc08d845708b6383470a963d2e721c8c2fb830aae77046c22a8daf02a60bf41808e012e7608e4709845b1c2a17a4ab0573b9b5e046c174808908aa383c0a9830105f238241fe80572ac21e042eb8fed2ce55ce622a845908b6384470a838707ca016c88251e5870a4792b9bc5e71bf5) (q (ReplayFast.packedGroup 6 0x20b42eb85d92eae0f9a416d71f1bfe013405b87a10eee025c9848e030546382444f86c72eae429a3dfc1a3009a035c6fe8061083e3ff43c28563013e1efa3fec4011c1d1efe010811700ae0fbc1f2465b88b6013405b81a30ac6035c6fe806101b2107c01087a10eee196c70487bf1b5e5c7c6ff86c9113d1efe0d180d71bfa018420f8563013e008426f83ed07ca175c1f790888cb7027c04b85e70cb636ba0d1c563013e025c06b8dfd01b2008404781a50332068c7088dff1c124414b8f922f054e38546d78e051c0208d432dc08b25be137c7098f5d07d9158e06b8dfd01b20084045865b1c025c0c05080a30ffa38542b18e0d2e1e37fc8578e050f7e069470884df07da0f941f7882d2e0b3d7470947bf81165c0c050970f1bfe1ff470a90af1c0a1b2422d970501461efc704865b1c02035c6fe80612e1a403ab87c7fd1c2a116c06b8dfd03325c342b18e0d0ffa385404597030142028c32d8e01009a018420f80210f422164353864b08615c362b18e0d0ffa3854b81865b1c02035c6fe8061083e00842eb85d92c7a0f9c7098f6d224610347088e0b0fde36bab66c8570acd158e3fe8e1508be022cb8180a10146196c700804d01ae37f4030841f018e158c7b6970d1c21158e3fe8e1508be022cb8180a10146196c70080d71bfa107c063970f0ac51ff606b80d92e4e1ff4b6687048ffb5c0cb9d86bf0d86022c06b87bf1c125c9cb948e0d2e0a02840518dfd083e031c183835106a63e1c70282c70ffa1edc9658e1109c25d32b9dc0d9226d5ca632e832eae4f5c0c3df8e0901b244dcade572388623832b87c04d00c25c360d2879f0f5e4b2ab82c08b2e0602843df8e090cb6380406c80212dd2384c7af840d1b5e08d47028e0705f20d849765703a67e1efc70497051c0e0be4b81570588c6035c6fe8061083e115432d8e01009a1e7c3d780c71c1a4b2c2348e10add3022c11b82391c0a425c6d755abaec25c14b744ff789be5d82410c0d708c2117c7088e0d1eda58f23dfc0d7066e0caa32dd727104117e62f985f90e091966010801f23f217dc32c95aa883f107c7fb97690f7e107c0108297051e385470185f70cb656aead597609fef107c1418821803e08aa3dfc41f0506007c115841f0f7e385414b97688f7f11ac20f82831fed158e2bb8e10883f0a0c00f808b1c020a54143828d1c2a3814701970d083e096c84386bc883f38041468e0305263824193802100325c3414a8e15003e196c20f8e112e9a12649ea84e101b9107e700828d1c060a5470a865d1c1a192c1498e09064e37f41438e0501160a0cb8690971b5e48bc6ff8091011a031c010857f0a4e4b2c3dc87bf0f0a208442d841f0ac6002426094e707de479ab86ce01052a5c1e2358e14ae0b119c32c8430adfb06acb8182f91c115b7e1f7857b08b24cfcb6ac82f2eed0b168d88daf07fa15ec22c933f058a3814b6a8e13080a382caf4878b105e5db445456d5a67e5b5402b90ed847243b2b6ac46308b24cfc3c5882f09061b0c3629770858b118c6d783fd0af6116499f82c51c16448c709965f20de5caa162cdaf009215ec22c933f005a57a4b6a96d30f0a3824b6e86c30d925cec70a82c51c055b760d4819f1bf65d046ff56d588c600b42bd84592da61b0c36490c91c291fbe0248459267e5c8a0fdc7ef2de238440fd96f31c1e15ec70a81f91c06008c00d96dd07ce581c1f78e0b23d6116c70696e325f219341bc96d4adbb3854701809908c60f5c70686670c9a52dc02e8daea96f0ff463a47ef80460fb4b1e976107d2383470a87ef272707cc70047ef80ca11a470883ef08aa4cfc0f6804d052a1fbc70986c50d4a36bcb8f8dff24ab067c79c46a58bb20a5411c821f0fbe202c35247ef881210342028e0f1b5e382c905857b06f222a4413881d083a07d43268e02895b1a5c0f680230036175c2db829105d252dc391822709b617ec7009393052a088c6d78fed0f024cfcaf48e0b0ba2101486883cb07ca3d4c256809f0132113c36b92548523007c04582911bf6047c3f787211ea90a4622d933f0b6e175c34b804b2dba5b7c70081f90bde380c709806305221b143d088590d4219348f58e0cadbf5b74b6f806303ea380ab6fc2950096116c99f81ed01163ff480b822305de381c704829d26455b760d4819b034e38446ff8e0908d248bab3cc1a70f0a012c99f973b1c061e04006881b052638042fb9244a667069c025933f2ce64ccc3c087850f52044408584c1001a5944b6f8e14a6674cfcaf48e0b070a014c1f783ff07fa384c70793330bde5bcc1f45673834e012c99f8003000a042c3d692410bee3854b28c45b052e3ff2b00c04d1c06018c3c0881b1c0e57ee70481a71bf60674b7e55c3846a57ea0acc3ef0b064cfc0ac8e1108b25dda0acce0b0b06056420695c31b5e385401686c92db905661f78583267e384c3668158ab87160c0e0933f08d60ab420685e9224636bc0628e0b2bd21e1c3e7970d220a5c1c0e652f9a67e3834b71845708f948e6235808b218b0a7c84b4ff380ca116499f846b2e3e37fc04584c31fe6382415590c50edb130c0268065033e116499f808b050e1db491c8ff102ce59446fe51e7815a014a8a0c2912b8543b69208e009fc33f848a08e1311eb00749c98e052ca65c7c6ff80b3070e3834032837f1c160e24010808b0896) (ReplayFast.packedGroup 6 0x38021a1c22b1c0208e470982b58bd25cc20acc1590112023c22a81130bae068c6fd841f018e008402b83ef07ca13040868f612bce1ef47004159809e023c22a8113021e0ba40d18dfb018e1e043d48fed021a130422b845b08b25cfc7068e151c2217cc2f48e011c260bbc11c81591c12381c9ca80c482b3044c2eb810f034637ec04582ef200e38248f68e028227008408983e707de0fb40d18dfb083e4cfc1a18e11099e05646d782b5011e066c0d381a11bfe38246fe922f1c0a0c9c7018561080a382caf4878b105e160423f84330ae25b8a2c0c6c30d9243c470a4563805a4cfc840847f2eda38322b0cdaf1c1e4cfc1f78d891b16384cb2f86cd04761e243c58777105e5914161848308fe19f42c09072856b008408983ed034605646d7933f07ce0fbc2608dfb083e031c08682b523de3d8422d8e0d0f0e38542f995e900ae380470582392df6384a0acc02102260fb41a18e11099e383c1f383ef0982068c6fd841f018e5c7c20684071bfe384c705819b0b06439c0868e150f6648e44178e0502b24be21a1d33f0042044c1f383ef07da126426081a31bf6012c20f80c70aae06a422c82b51b5e5c7c206840b1bfe384c70784e50b2e3fc4ae688a70afa1c7448f860712250ad6010811307ce0fbc1f684c1034637ec20f80c7021a3fc47b080032bf1044e0d18dfb083e031c22a846908c6384470681a900ca4cfc7f8933f034637ec025845508d238440d4841f08c63834032881b0f02008426084c307d2383c201840b1c1657a46d7410f821e11a470881a31bf611540d4933f018e107c2318e0d00ca1dd2087c021056a0f9c2eb83e5083e4cfc1a18e11099e383c7f08daf0ac2043c1fe8e050f623d840898fd90f0e380402980070445158601082b507ca0d0c70884cf1c1e107c08787b11ec23f641fe87870cb215847004343a67e008415a83e70bae0f9424c84c1034637ec20f80c70352116480990d50bf2380215ac3ef056a3d843c385631b5e0d0c70081131c0a196605b95e92cbe382cb038e128be7116c70a86591ed5044e00f811305360cf21a1c5631b5e0ad47b087870f623f641f7841f0ac20d0c70280890225158e15a87b3105e0fbcb8f8407081637fc7058e0f0b064be40ac8e05022648e4b98434387de107c1a182391c2610143654343868601522b0c2352b860d0e003821c856b0fbc0d18dfb068638242b08087011e06a40cd81a1022638446ff8dfd1c0a5c7c06d8daf056a380411a8563021f068c6fd80c70982043a2b1c1131c0a107c010808b07da175c89b82211c2a1f7c364882f20f90ad615382b48ac3068c6fd80c702150d0e0d18dfb018e069c08542c184721f544004113834637ec025841f018e0084160829b053a0a647008e091c06069c0318113267e3ff2160c1a31bf6107c06380210116028484b80a3018636bc6ff819b02161dd47b0806100061e1c6fe805301b60fbc1ff9040856b022c05081a31bf6007c0d4819b034238446ff8dfd229617e4116423380c6068c6fd841f018e007c0d382331c0a0ad4700829b05821dd419ec45b1c2a17dc11642c18536007c83842b5834637ec0d380630096107c177833d08aa11a4235879f1c22385440392c88467068c6fd81a700c6012c20f80c700420d0c70682331c020bbc15a811308ae3ff215ac45508d211ac91f8e110ac23852119c2b51bfa036c0d18dfb034e012c00f85f90582027c22a846908d608cc91f8e111c2a0ba42b0c80925910b0615a8dfd01b617e41a18e0d00c6008400f83ed1042130422f82c11c2a0ba48fc4343856a37f406d8021003e118c1a18e010bf20fb426087bf0583068c6fd81a7083e031c82d82c08687118c19ec1a31bf6069c20f80c700420bbc08988050685044e3d690170226426c37142b5834637ec0d383370486012c063802102aa158c0ad865b0be638040f782b51c1a3dac32588b30fd208d411b87af1b5e384c2069340856b031c0d18dfb034e158c0ad841f00c6196c2f98e0105de158470881ef0096008415a83ed0982404c934841720490ad62eb82b50dc638543ed970b100e0cf46ff465b88d2118c70885271c1917ce031841f034637ec0d3804b048605543dc879f1ec248fc42c8021003e196c70a88210bae17cc2f791eb1c263834363864d0d4120860d18dfb034e107c0638021003e0fb426090130f7f0ba4117465b855217dc32d47b98346008422a87af0bee51c41f647af88aa3854230845f1c2238347b696028ac7068c6fd81a700c6012c20f87b90f5e1eb43cf85631c021efc15497308f7f11540d18dfb0042007c32d87bd8bee5cc232dc23307da0ba426092688ac71ef440487ed0f72405c0f782ef2736087415990c28347107c063802101ae03646fe80610ac6068c32d8e15053e0aa47028e01016e01343df8ff71c2256ac70692cb08ba3faa3dfc65b2e76385232dc56301b2196c70282990536380c70087bf0fae20842eb90070bce36bc11c970490431efc2b1865b1c0a0a6c700804d01ae37f40d18061083e20843cd85e71c0e5bfc6d747bf8ac6196c70282991c060a6c70081ef013e107c01090090492192c32697228cb7158c04f80d90042007c32d8e010bf20fb408e822e8cb7158c04b80190cb608d411b8daf213a384a32dc0b70346158c04f80d71bfa018420f80210cb6384423087bf1b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x382c707938708b648cc70842918d8e179c70a808b21061154043846908c60f7c1ec8e111c1a1f6c0138025044e0a423edc16f1b5e0ffc362933f2e5a42043c4878b1c1621d44178627090611fc2df857b08660f1470784ab0bf11b1e0b78daf0d8e1f663d78e00845b3f0411646c78bce385404586a52116380c99f90071fda1e040b78daf2eaa05bc02b8dae8d4b0a540b78daf267e11a42318e111c1a1b141ff97110d4a06940d581ef1bfa38241938e028bcf022c117c29f212907ee0b790ed1b5d068e154888e82df08bc0b78e15247238140d18097016e11acb8f8dff111e3804026828703f6179c6fd819b00b646c41f58e0d0982115cae641fb845e07ec709816f1c2a48e470281a30d9a02dc23586c700b60f9a3dfd74f1bf51ef601286c786fe0e1c7058e0d07e658ba117c22f1c0605bc70a85f5010e00e40fa8343a2660092117c16f1c2a48e470281fb1c2617dc7008237050e175c0d180b72e3e37fc2f38dfb03360d0c98441a382de385491c8e0508d607ec709971f1bfe022c050828305520a941558e011c06382411b81ef0346175c10f90170ffe1b3444f41a3ae3e37fc0b78e15055638240ce82a51c06018c91c8e0503f6384c1548e01046e013414180b70d9a227c3ff87fb202e206c7ea845708b20bbc7068e111bf60e1c7fb416f83f6384c043816f0bae176470092451c064cfc22d86c5007207cc4478025012e0ddc1bf83870346382c70683ef2dad068e02e91db215505be0d1822f1c0a1b1c34b81a303f6384c362822f1c0a1efcb8f8dff08d238442bf87bd1aae165c205816f23b638023dec697034607ecb8f8dff08d238442bf87bd1ab11efeb8f8dff08d238442bf81fb0d8e2a6c54287bda79a1db63b196a28d8f0f6479d422f8346118c70680652e3e37fc2348e11033e15fc0fd8e130d8a4cfc22a80990d2e0ab414586df045e2a6c46583d90ef200ec905422f8132027c0fd8e13046e380444783d9214d068e0fd8e13010e068c3638e05046e3804703803903e600941c4838b0bf21c1411787252c091b1e877971f1bfe022c060908b212e420c701829d1c02018c0f785e71c1201346fd819d05de088c99f90172ca1068e045876d1c02068c70280c12105068e3b68e0103e65c7c6ff81a31c1206741aa845b03f6384c36382ad0d2e1b7c46688cb1fa51db60fd8e1321de5c7c6ff876d011e06740cc8e091bfa1b14b8c476d83f6384c877971f1bfe1db470280b70d8e1ef444f8e0908b65c523dec04d010e1ffc3fd901722a2087c70681ed070e00e4012476da1de022c060908b212e380c14e8e090eda0bbcb9b476d8fb2401a0fdc5e71bf607ec70a840d0bd24d048d8802311ea3834a488e111c023fccb8e41fb88b61a5c3df8e052ca64cfc2f38dfb081a07ec700876d00c601940308e031c1a37f47a991b10982175cba383271c111db620687bd267e116c2f38dfb00961efc70296532e3e37fc0cd86971c0e07ec70086c90afe1de4219876d0ae238323b6c7bf1c0a179c6fd971f1bfe1db4bba41fb881a17bcba291db03f60e2c1f5940d045d1efe06088b48f7b3f8470847b988ce43123d8c1fb20d919663d787b11c1e0ff42348e050f720fb426084df2de237ec32c87810f5208bc11682e9054e04440d38e088f731ec470783fd267e008c1bb837f070e382c7068457248a557c7018e150d925b5a3d8d3870f62133c8ea8e0b2c7a10240168e0d1c261ebc702823b0d9a42023d8c3ef07fe384c2f791d48f5f4de417ece0705ef0ba417e82f705fe37ec9998e088d9708d405b8fde8be70dfc05b972b0906384c36496fb1c29041e70985e91c290046705802d07fa139c11a804f0b0242047068011082246c2008c78b105e1e243bb87810f520ff411a8287016e022c23191b12c7a448c2608e0b2dbe384426f8dfb0ac238242c082c706a60044083910b0221041e0478562802300b43c08fed0f060ff411a8287016e01246c48d8b05460aac7018e1500c63f5422d881b0022041c98d45619bf6069c83d441f86fe5bea14dd72f1bfd056614d81588467067c91b41a3854e0566b92822a822711b42bb410f81b617e2043c5611b5e044c2eb810f034637ec20f8021046638041778e0902b2021c0d4819b034238446ff8dfd08d2036c193922f1c0638140f78235043e3fb43c0805707de0f947af84cf0ffa384a0acc1a31bf6043c1198e011c0e0bbc70485611b5e056408985d705d2107c04585f30d964c8c70246cb834637ec2b08daf02b2044c2eb841f018e008405b82350d9611acaf38f61021a13041f283ef0faa4222365c41f016e056408985d70ac236bc11a93091c06068c6fd810f05de382470a86cb201e018489446cb8d9238522f9c29d0546381470180b7046a4c22119c10f05d2007c81a963f0456381470182a7016e08cc70445618226175c08782e9034637ec00f971f1bfe066c2f985611c1117ce2f981a31bf65c7c6ff819b02b2044c04583d9081a016c70980a1267e0aac14e82a71c2a3814b8a8e008be7068c01080191fc2017404c83e51ec61264b8d84e482b317cc0ac8e088be7023c08985d7021e0ba40d18dfb003e15861778e0124d608aa0acc1591b5e1154045834301420aacb98434380b63f8415ac4591c2105660ac84550226043c174801f01160d0c04b82b51c2608ec11c8e052106) (q (ReplayFast.packedGroup 6 0x3c0518099018637fc0a9858306020c64ab091330f0212b4012802700a500460b7800f055a5d04062400f801e004423496dd1c2100460b78daf03f608bc7008235001e08746fd81a71c120a8404581a91c22441470a92df0d9247b4701819b00220a1c05b81290f021e247f687771faa401c8ec82c30212381c2eb83312c7a431cb4b8e0d0896482c1918c94843b004415081fb045e3804143816f1b5e08d4043808b023e0ba409487811fda3f5410e82211c06001c2eb963d218e02847068e0b054a0a6c70a4129802205bc6d781fb045e380411a80b7056a015c70583ef20c100460b78daf03f608bc7008235016e022c11d8e0923da380c00885d7200e3fb43c08129055313548678e0e825308bc700808b047638248f68e0300220f6c0078dfb0352384426b84cf02520282008c23b1c12003c150816f1b5e07ec1178e01046a02dc04582a91bf606a470884cf220a383c70a83fd25be015c709912300210aa6150822f1c0207ec05b816f1b5e135426f8e0f1c220ff42bd82c50d963834414847d0be6482a11dc00f034e06ac3df400f854207ec1178e01050e05bc6d78235016e022c1ef8e030476382c01683f5056a1e743ea878100ca003c2eb8fed10aa38348d8963d043a118c8f68e0905de381c6fd812b2ea508ee1ef8e03054207ec1178e01050e05bc6d78235016e0124045837f04763ff40328e0d08c647b40508e09054a385415485d7110a1f541f78f52855301947068463045e3804891891f0bb2384a11dc3df1c0607ec045833f04760f9c8f680a107ca3824152888484770cfc80b84631c1a019411d83e90bae0aa211dc16f1b5e01240fd80b7054208bc700828708c63834032879b0f6e08d42348e11246e1fec2358e150d920b1c1a9809f07be380c04584c1047638241a882e9064e08746fe80130cb6056a11dc1fb045e380414380b702de36bc02482a108c6383403287a310b608d42348e11246e1fec2358e150d92227c9188e07047637fa1efc2a103f608bc700828702de36bc11a80b70092018c984923f1ffa175c42c8785056a382c1bf833f23624b547068e150c9a1b24351433f82de36bc0fd822f1c020fbc36542b5805a0fd4b9642a9854207ec1178e01050e05bc6d78235016e012445742a188b238440fd822f1c020a1c05b816f1b5e08d415085611c12116c8828e148543021c0459739023e137c15a423b828a383a117c3df045e0a8470182a91c2a027c0fd80b702de36bc11d96070bde382c8d8833f1c1908ee1ef822f055238540fd86c9055a05bc6d78e130dbe08ec1ff8a4687bf08bc1548e1503f61b2422d82a11c06018c1538e09050602dc0b78daf010e022c0f983f907be384c2008e110cb2175c1ed8229023e37ec0d3926a880305bc6d78049010e06acbb3881b004e20943de43f982de36bc0fd822f05060a8470180630476384c1efc16f1b5e17bc1ef86591c2108be045822f0142223c0b78daf1c260ffc0fd86cd04760ab42fb83d90dbe291a117c5ef0f62022c84a41fb82de36bc70281fb1c2608bc70085ef0f5d08be702808b080208bc22d8e15053e0282117ce05045e0fe4701828d267e05bc6d780490bce018c7fe90170dc60ba43d1885b0802381c043808b01420a7470482ef1bf6047c09984c109be383c9188e108bcf10047038e05011657ec14e80a088030fe470181ef051a05bc6d78e07267e38141178049013e1154234846308d638447068e1508025bf40d48dfa8803193403187a30f42202c3f686a122821b0c12e82da87f305bc6d78e07267e38140fd8e130092022c845834125ca4d34234846308d61b0c1b483611c1638447068e151bfe38241fa8065052a067479c4377805a0fd4840434185325a6a164d241205618acb1d429b87ea5b8c84083792e5a1a643c08815083908be14d92e5267e07ec709829b068238541178e010bae0b248d88e0d08be019414a816f1b5e380c0f7864d067e382c1bf912307d256ec04f86d91c224cdc12e8663228252dc3f68e0f11225c5a19fc64d08be00b41fa96e306f24b5cb6b85bf21bd0b261f7822f1c0207ec709829b0682385414a84051c160cfc16443418da64fd2164c08b211605bc6d7802d267e08bc700845b01420a74b008052853708bc70085d703f6384c045829b0da60b3470a82950592028419fc46908c63844706806507bd0b2699f808b08b60d4c0b78daf009202848d884691c1a384403297331c1206ac3cf8807067d0a6e1178e010bae07ec709816f1b5e0b2488982db1c2a027c141829d0532380c8918e0b005a0a6c32183e7236243ac1bb8e0d08be05bc6d7933f07ea4d7cb6b429b82de36bc1f7933f08b658048f3829a859308bc70081fb1c26022c164834104e6380c031828d07be428c70843df880a382c0b78daf2dba1fba1a0c2c903f6384c2eb8643045e380404591b1014211a4b838e111c1a115c032933f06a605bc6d780490d2e0a548c297331c1206ac3d088090682085c148d08f154508be2eb829083f705bc6d781fb0bae08bc3ec429182de1ebc6d7422f83f6022c2ec822f1c2907ee0b78daf010e022c148823903f638047039083205607cc17f91e51c160fe4705846307b2112cb718c348523179c70a816f1b5e022c1488e010d4a422c0508e03267e0a7403190071c12405c7f6878100ae05bc6d783f90802) (ReplayFast.packedGroup 6 0x158e18a8fbe8ac316ac95f44fd83ca1672256c54513291006232922887f3156469643ed9aa619cc6b043dfaabe19821b2c4912d090cfe283918a867b0cd433e942486330cd433e80690a8e509a180c3b32cd50bfe1dc84bb0e06467217ec6ff0e023dea17cc6972bfd0bde3249276858f0584197827703190ad631995f08553186c538423989da08e2150c3910b9508ee82e818c847312241ce85430945003611d889b1066219c38087211a3608e438682a9056a59dc1c8800d0cd2174c6a99219241e35843408d5c801b1c043908d1b047208ec44d883305520ad4b3b839105421c6c9b482e710ce1d6c3b4800d195a525462f815d1aa619e4162c6190b950036380967707220efc6a9920f27da357403e8073001a59d215ac71b1a6e08ec38087211a3608e444d883326d2302c15088670e8a1c8c5d1945d19da4ba41c882b50eb61da4a4e8d53073a32b49798b2905830cc4a3d42b58e0e19a49038b290d221a1c3498d531aba4db465642a99a6e037c080945d24ba33b2150c7590a66154c2a88cad19da551c9748c5f07220e749488d5284771c8468d872317461c0411d429ba2b6354a11dcf0b0473139c2768f9d19d903b600c80ed2a7508ce34382530cc908be17d836506a108860128f03075a59da10fc6850d260b8a10dc757042b1d5422441f98d2649e20d3c4590356206a0b7c2ab2459056605e803f010640342a9903b22f60b6a084c0d32c11041e3ab8194811b06dca96408b816a4482043cf6b0895014690f922326a631da009c6b70d7e119c33240118846003e3429146801b110c8004007800e0ba404381f91c01001e0b7800d001e03140438e01000e38240f98158800f003c0438e01002600446fd816f1b5e001c048808d01460a5cb398e1500a21e04b3c92f4810f381c00382931c120a1c7028361051a380c14a8e15001e004c0088dfb02de36bc0518097011609cc19382d91bfa1b4c709835107fe0ba478280568027001c0078099012e004c7008287052a0a4c14696e91c0a38547048e031c26381c1b086d304e60b62009c00702de36bcba58e090512381417e902a801b003c0618e05000e0a2470482870025001e008800f014605bc6d78007010e041c0d3845908b600347088e151c021584703969f1c11041e0838e0502de36bc11a81091c01069e0b78107018a003a084c00d000d041e0438007011e00446fd800f0146026404b816f1b5e116c70a8459001a38447008e07272a382497d96e91c2617a43698f32810f001c04780111bf6003c0518099012e05bc6d782e9001a380422d84571c2a38341c387dd2dd2384c2f496fb07da382c26092e12bd100360f9800f012e0cf2003c00d000e004eba58e00800f04247028013001a5c4c00382150f021e2c7f6882f001e00446fd819b1bfe06a470881a11bfa004c006809902de36bc043914b034e086c70585630d9a1b2408385808437011c1bf802503da3d5410f84dd0bae431a0d3c0111bf606a4708816f1b5e0fd40d34215801e00446fd81a91c22028c0b78daf2bd2015c0d3ce0b07fa4e1c70740078212381400980111bf6003c051809902de36bc024881b1ffa3f449858781202e001c2608057043e0fbc832410980260034b8980111bf6003c0618dff0336028c04c816f1b5e012440d8fd10f02001401690cf1fe2382c70784c120c5004e00680111bf6003c0518099012e05bc6d78049046a5ba47028e13018637fc0cd971310361e04af480131c1600147f884c106fe435a009c00f014602640b78daf2bd2014c70583fd0ba2011c707903d0a0e418a006c0111bf6003c051809902de36bc0248e09034e003470282151c020bbc97d82390026384a006c00d02de36bc10d82352726042210dc00f014605bc6d780111bf638240d3821525f6380210ac00d03f307cc007810b812e08aa084c00f012e05bc6d7823504563802006ce0902123804085800d1c16021c0318e0303f20194b0a8e0c801b042c006800305d200446fd81a7001e028c0b78daf07ea490c029410b802237ec0d3800f0146025c0b78daf0092206c3c0810b042a3814705914925a6384a10ac0871c0e0bfc110410b82de0bf46d7410985d200446fd8e09034e003c051809902de36bc02492fb047208d47098e050027042440d8ffd0eea1e0480b80132bd2088c70585d72245042600780111bf6028c0b78daf00c60034701810b269a3d8470587872bd10046008811b021104a62bf8564821304241178e008213003c09480c31bfe004426f8e11033e116426a8e0f0b0605bc6d783fd26ca04240518049042a08cc1ed8a3f16c223ec10d4233950a2e7c48f821b8426206a10ac00f0252030c6ff801109aa383c2c184df26ca384408480a302de36bc02485d7058a3834119821504362862117d02b02510426008800f02de36bc09481091c021ebc39087810146021caf48e0b044307cc8f2410990861e040078129018637fc00884c1014605bc6d781090472384c70381331c1e0ff42c191e72bd213f40138e0b093a08762e8903c8213003c00880a302de0aa46d74011ae7a383c043808b023e5ce4174800f014602640b78daf07fa042470a80111c0a030c6ff815305ee0be41808e011c125584149819d0bae17a41608e1283f713c427b8bda82130424094c0111c0904260b78daf1c1e0ff4043808b023e))) (q (ReplayFast.packedGroup 6 0xf540878024a5f707cc97cd5bf1fed4bd64d089b11346269464c52e189da13dc53852df863e0db2969caa5141a0ae451a4a33982228cc61052cb88b61b2424152c98b3e06cc2ca52c190d6171a958c23308ce45b2956c53f291d370e0f280c4848f07bc14682469b7f100c8d84dbd9b7e370c0cd8dbca3431a1c2dd82510cc13f767ee810ca0eb094c83a4ca9a34226bc2a08ca8a0671c1c819529988ce57da783c0611e0d49e62619080a02340441ba81e302dd49ae2ac8c509c97012c0268e4a8217042c02e526980a218fc76e5127a83e15142a189b0835f026c04a81bb035e449c7f1525d8b665bca7fec063050a3ff2445c7590eaa222a92bc7630a961b9422780bd247147ae348863923d608049535183a75615048c15243866219ec15987b0a47f559478b5239889e4cc42245237a46e32d433e8b2ea46f19ec33c8af8a46b119c96748838cea220a919c51906013ca62bd8f289eaf1c247ab4f398ce63ce2918c6a92d7548b61da90d6a45313dc9815223817e429a90fc5110295486601285bb2581482e387860f0e5933fe67f866f1909481ea4f89eaa263186498791308bbb169c2ee5203930213dc4bd51fb88ce10a28fcc6750ce632da8f5d1eb0ba947be6118b572cf628da8f5c20922ed476e496862113110876023821ca3b312448dd51c18a8250728d0c53f0a8e278a8cbc54119d94626a6185450a7a26028becc830cd632128afc02f015222c260dcd830cda35ca149cc110cda306a147c293051e3a028adc68121aa5d8432f51518e262e52888c54f2221452e38c8bb6a28b1c44688514181d603e401250838332420a89ac6772a993f4e33c8fd28f4f37f43d34859805a2162088c19b022144c629e946ca25314e4b3e42f58e1e0bd2890c0632d01445e057965ea127116c84951138d025052179c5bf05e507f62df81fc9f8b14547e2510b8a82457a87fc2352469401e21a975a90931464803479b8ec2212218ec31d0f353ebe13b8faea14b153c85250ef8d1644c2876c0a52c95439e014966e9cf3119c73c50df8a06465a7d2c68b1f491ff60be87fca1af1a0c88b50d58d0259d20e1c0b3038532663858c988dcf1d1437350cf88ca4cf2862c66d2961430e3369478a18319e495650ab83364512226c0b30899428e33c955a977b1a045de509f8a96427a7d2c75d1f49427630c9400a1373d4c22750958eca415a847c65f0cca11ac9c445f988c646c47a984cd0bf23d7cadb508980863eca841c0a72d7142060d0965a82b309ec0ac42158a9608542cf507d80820e0422183c8a0f706dc8f650738372034c0c28164a0e30a9432e9164a0cb1c04187505d8dfe1fba82dc54b20831a3c1da8448a07b1d8ca2750358a7e0e7427b91a0a05303ec19f50258a32464a6d7d3cf0e6114162828dae9f6f1a3489a47a78f4e0b8a28dc51b1f6d406630e87190b46405e10b85de8f4f1a4c79544c78eca0b5434486390dc905b6814930c81cb412c0b691a28193122438884f70a7a1cbca52889b113220cc41e96c325d2131c06480330336039405a87a72181405602d80710189404e8638410a01f18d494d500781f20eec25d4ff7a48a0ca27f9d37b28ce410a7f6c70b22f93fae789811e9fc31d9c2a6859e9fbf0ea425b4fd98a2e3e727ead2030e5938060cf8e009fa7150ca304fd189f254fa424c71b10913f062d185dc9f230cd433b87d29edb0cccaec4f3986661f4a78ec7630a96166a782c3bf29393aa623690589c6b18d4a6b4e158cee549a709cea31c6a097c7594e119afe361c34c8d849c1f19b433d8ad09c1b0c54b1b962c9c170cd403485471e3a09c2704c5ad02ba381e1da919c9c0b199432f82a50d7d380eb4a86e49c03018c80c4dff808a5ada0e7c1cf1d890a9e305956c845b0c3418782a70459377eb1f8329065e0a9c0db83508c9f10549fd864e9b5f12448c584b7008a0dfc1e44d8b9b16377c6d78b0b141e0c8c6ff8e010c6a2b9a700cb370d86139c926876105b209a455f821726ea3a0a6ffc4e9162d37f63428f2a9bf703cc0a94ddf961636bc2748b171bbe37c615f8a0e9bbf3e5456b4daf8af25bb26c5c4f51615362618e8513249935962789598959713c49864a8f98be13c46284a3fa17e43a230ac6150c2631ea50cc7652365244e2448711249d23ee0cd81ca91eb19b4a8448cd8ec24702465c33506662b2a45ac4371be122ce89983e4915f011487a48918862112a442c0c1205a4b9242cc3f710ab4e8480a91e688bb11748fd482d808600fc0c948218fa61bcc2e148098ad2165a403c763063e079c94c4805a15256f4194435da3c60d72400c6790cde35ba3ffc0d302c91ff606981ad02c91fee01e80808fdf44cc1f447ed9496186c63447e9866209c415c82b3154d1f763b191b28fb71f6c2ff860914811f6e5218615151d014602893610fb618643068d648fb74d846b885bf26c23e423ecc4f722d11f566ef83f51d511efe34692b08f7b007c00c820c8f6355242e247af8d161d8c78c47a38cda495a3d0c6810ae259d23cec62124c20afc823479b8a461c7c39f47758d52123a365c7650d1a0b4437246c78d5a43fa352c39d265d1a8e1e093288d431bcc791465b8eae114a32cc315231117ce69b85e78e1e34fc3898b9b0e2234442c0c11b0a1a158c11383e1062a15940218039029d159601280e9256d) (q (ReplayFast.packedGroup 6 0x31845204a958eca3e1c54a80a0adbb0b5437256d78a7a150c52856cf8a7226daa85c0952a155ae634086a90db55a96afe96a4a3c33c0c8f056a58fda0f6cb5296b9037e0f642bb56b9862a1c8cb67830aad4b1fb4b6796510fda0f6cb5c96a50e5e226441e83150e460c3c0828bff09925a02b67c22707aa383280ac1d90142421c80a56a58bfa139c154876309fa1abcb52568194de186c67b42a98552297c30d9407a80e338a52fca5f09e2298a154d43309da13dc15444fd8bfa1d8c28f84fd2d4a5b3cb4056c5869a0d3c05056bb946e186c60956b98e222ffe5ff8d20ab87153c63184b9096e0eb48a04c638a9e124c7819141078212fa616cc2d2b86318ab5bc03b0295577e2fd84692bbd1fb63f686250c322a5ab4fc7630d161b6a616d5c30cde30b2b4dc76326ca5b142ca56958ec617f4345903d1c065822b41d08909795a0635880a0acfb14e46465679837e0282b00c5352c0159de1a293e528595946b2896758c36184c55356738cfa382ab37c0df256d598e2a2853713a9597ea3784fcacb7055458f8d3a81df03bc9a656538e8635bab28cd730c422a5ab22d4a70a8a2772b03c8ad256d24ee4f48621127556ae679862114c9559619996689877125c9894991ab5630ec4c8498f9852263c4ca4615a2120ca22dad645133e31a463c867316d21c4c30a95652ab616d481985330a82151c62f8c3522aa1a1463a8d29149516d6ab28f99188a59144cf833515ce31e430a96071136219c5b4871318d25594b28831f05ce22b4b4e92ff0b6a0e7463a8233084a30d2b28cc7918d248846375645a6d25596ab28b692ab631a463c899f0c2a2f2c33983332abe14ec62b5621840a461c0b095ccaacb2da43898c6918f21854b03889b2aca15445e58c792ab60404b4e83912bee4d5c573833128f6145ca5687690f4d55963898c452c0e228444d8bcb18ae219c339955b0a6e40cc1988ae7040a588403e95650d2e49942a994d92b9a31d2ab2c77d27be5594156907518e9588661a9617873a172a8ecc50123b130eead58541187558263b1854b0b3d4a1603e855303213cae3b48f2aa4ef58fc93b4fe18ece4a1261cc1e11fc112b62568c3913211856634861518f1581e396871316d1264e4c989909873151429d8c38a2531acc35a80a0909f213c8945591a2663d7aa6bd59126f53ede7db94d6ac0b150481954d78aa2535ab01d5e71ee55806278816cabfb0c547cb4c618c1e31823e0c7c10a5d21de33d951c8ca3219443b8650abf703ec8ca4c298a76151c614498f8a72263a351c0dd0d460092afcc9650a762d7a4cbc9970a8e15046154997932e14fc4c755f7897a57c624a8493040a3cd279fc0971e7d36e66dc8437086a38b26dccecd087a38ba45ac8b5086a10f46dc42218aa201f40c98161040a07fc11055e982024d5c9b3804725793cde7198029014a3cdaa8cc1b72a31579e3de8164932726742768992abc31c4481955d9838a4c7aae6d0bf22d905b62ac816ca2b31c44276915892ef252c4bb83351581570e33c866d185d56ae2a2853d132d4a063098751073a3f4c37686ef25024802ad0d1a70dde54729d7c0f323914cbe2a1839d206a1bb43779281265d3f4e7e993aeab3314840ee96409ea348e403f801d1ea112b629b84acaadb154cb1055658ce6585aaafc7132065290e30d86011485430e24490c2aab71d1462b554daa462f2a6cbc0691b2d547e307951e983b310c60e8c66aa9342fc38242f984860be27e1c3ad1f8503f607e95a09b6f1d8c36d4c47844e311a45ac8b51b6d54fe2448feca5070c7c3b39282aa5b1a3c85d55278eae0dd2a84c0df2c31535e8d982e2a99301a413852fd8c0a4bf2a61c2bf27bd52de3b1927ca9631a6489a548f8c0e523aa4fc10126ad5246343875aa91f1c3c33586991fa951e63a295e0a8e3147c0a5546d85ca052a81ac67920691dfe276877f1acf15146b35461833e072aa27d5fd1ca5509e38d873ca84b1c5c194541f8ec61b82a0ed023260550562a48594a4cb19b49324d6789da4ba2636c259065d2a560f183748c07180c54a8d670c3a31b254ac6110c0a319a301ca49152a180c54e540d8ba219229fec3b52d654b062d1861d2581146e38f851aa6af154425f4aff8a320bfa257d47f095e422220cc419161a13b457f4037806e01729aac50d2d9d40fe36286cd1d793aae3268eaa9adb53246b693fd1b0134062a4849a98cb1494552cc371db9118e2318d0126ae31943128a9288c7118c63b96631549118e9aa93570c2e2922097c46329a5042e01c81f3025e01740858097111e1c8c8998e0c890340fc24054018f1e44f2232c46529a54fee1ea8024a7eb2a9c5a082b318454fb6a3785968387116c0e153cf89da348a9cdcd6b1a7633cc66a8cb2a72b0acc15f8b3ea7271c243858cf4a2a31c448a8538988ae10dc23e903fa07e01ba711c06300be01947115379857e0ae4495536d8d1a4e7a9b0c51526a7152425f534d9e0612f297dcd2d17ea0afc53c4ff5a81a5a0a097cff5024604bc1734ff59fea4bea82fc141026a0b9a7facff520be4cfeb1f83289feb07cc01c8ff507aa58b282fc72320bd4cf66958d5d1b0a2c7c6a25337a28212ea999c021273135963888d64a6630cccaae5323a3c6383298dc1dd0a9a063a987cedf0d923ab2984c4f714d5478e1c691e2821f) (ReplayFast.packedGroup 6 0x4e0c2a492c91f8e5afab22c7431765566eacd8b010ce233c2a7bd4f716d6151c4b454f78a8a150c4b34a29a9ee151451454a7a94e591467153f19ed645ca73ec74327e2594a115c22b1cf956860e29042a3c32d8c3388aaca29b03c48f0510d866a24f260ac7070e5e453444d499b8a7a54724cbcc150ce22b3a115d76904551fb605d82808457568411581150e5217f43f685b52efa265c2a881012622082c79681612a75265e2fe822b2b42045439487ed0b6a5df44cd822b2b421fb4bb88997022a1ca42da8a8f2ab62b8c4bb96492a3a30c62738b6581f615249b393112a212a3e2a49028932f5dc4ad089770fda1ca42fe822b022a16d4bbe8ae32ab6265c5b287132a3a2a3cad081150e521fb42da85ab293208aa5b2cb6516b211e45b04c2f8aa2040498895110971266e4cd86212219266e618854713352b666178ad90cde2b82617c6710cfa30ba886c92f0a8e28e264fd55b18be267cb538ae693b31a4c88649af993e26bc29c89d8993f151c29d8c9eab435decad0577d8b565d3abbdd7690fd95de606991b4867f141c248854f1f86450419f4b6f8a8e14ec5b747edaee21fb411585fd0d12558c2d5949907ca1abc36c86deaeef275429c89a8aeeb0cd45664c9b8a76326abb9c1d502954eee27d93baaee33e64115576f8a9a080c79680fd03ba06540c782bb01ae052a115c22b2ede31e43108a4aaedf08acad0c61f0c4a2a9a9e9d76d2b412b8e9e98c710ce22b8a9e9c66b0cee2b8253ac5450a8626ba115c7ed040e08ac5378625188908ae3f68385045613e42768c5084571fb4115872902ba29d44bb86252e8d29d608a87ed070a52741c8872902ba29d431293d294eb4544397889b106629d42a2894494eb29d4bb6c6f5094529d6ad092e9140219c453a576b866a0ccc4fe5769840e1fb2bb3c3e12ec70c7cb1653d398a21dfc4cf4b3387c24f4c79646dd882a0cf2115c7ed0d125d8c3b2949d022a17f4101822b0dba2ccaa24c09b0692510a815c54528911b762fa86da845740ac36e822aaec71fb41c2d49d0e42011c2d58203070a4f52baec2e313b95d5e29b8b98aeab49c42fd53b3863e0d2488481e327655c3e3b2836f06e2074c7c3413f827204fc1b8517d875e5aca54dd70f0c1e33ea523ca470c1e181c54d4cffa2fa19d467f5753807e010c0ca56a583b20652599c5ab06fe53a2523cb33148d305eb5286210c1e305a448ce07076a16bc448574f877e5aca599c66b0cee2ccaba6c7431af143ee78190faae97008470657378a86327ab99c1390b295cc619b9522ae1f299c3038a6a94e75c0c3038a6709da29cab81ca6b09da29daa7bca4d0a8e24ca514c543126128965188a25144e5c3c5144b358c1e2cd2542d4f72612181cb818a84a6134c2454454f78c42183c6ab84f719f5495e04d809505b5045692b811529ee1884b94c60f1af953de92b811529ed5a965538607145d53de5538607153d3c063a18aa298d731ac310860f19f614f46ab4c6b98d6181c542853d14cd31ae544853d14d52a6e7808a0a948f35dc3388b348c1b1834394935d148e183c635460d8c4a187c3068a9aa5c3345c3108a5fa5c2297a92bd6a50a031c8c899971a822b5a94280811523d60084b034115ad4a1a2428094f70bfa04546db939f0ec6415c92b82d725a25cc486b5683928a183c4f754f7ad4a1a24b998500a4af5a9434485012c72586410180e92e811406b5282070a0143ee8a095d28a0304543b185fd2d4a1a2482b86e521f6558c2a4972905ae3e2c2cd859f0a0251ba1b5c36b0b3547862fe95630baa1c0c37f9682a29b1d0c43196af29ed43ee87d82072d4943ee39496a502ba045473e949d06fe16ac3b186890bfa43ecb4f939d24ae1aa4357900d22990456b9b96a5022a47821efd24507bd4eb612d829927595d1e4a28333146d5d16564833512fd5d062fe9740822b17f418a820b0406045497883ab2c595d0695391770ba95cfe1dc94f0ae7b1aac967573b9ab2183c5465739aec21b6a2d8c3b90a3216c2705c70709ee13b44e48e0b19195c8e67e860f14dd0456b91811522ed5cdeb5291e10d125cce948973187565c6ab97c7230d6208a42fd4bdd99da13c466941fb83f62fac2768bdc829f51fc0a75493964a13dca9e49c9939226e2448c44b11221b64a4946d580fe403436a50fba1f64bc28f0d1e11cf95cb6a108280ae5358640788f2cae4f096c14c86e48b6317f4ab185d50e0616c499b57258bfa45dc8f292f0ae471bfcb8a545191225144225571f8ab23562b8ec0e91e595c6e1018e0cae3317f43655715861e3f2418657138b624502ad7c50706c939f673e95aea3c35a94344949d2e265c5402385ab0e4617f48f09710ae2f026404e81eaae2b5a94a4e8047075e1c8c2fe85ab2e2653a411380250e520efc292810b28fe5d7418a814eae271584b5243c7808e0f841e351e1aac653a411391e0ae23011c869570f8e8649fab86c5bd28fd255e198833312ad5c2e1d49486ae0f17f4b834ff79fee0c42b83c68d210e1b92b7ec4f72dfa33bab82c6010c365674b81c4f714cd3036606860f14595bfe011801d041932062a38c80adfb183c53256fb83ce2ceab78c6ab1f0d290e5218a82ad4b5a94b74d09d152e183c6b456e386e258ecb6fc121061142763008c618c362a7a521c60f1a95290684e8a43213a)))) (q (q (ReplayFast.packedGroup 6 0x204c3fc94cb2e064e9427689c117ca32149868b06a74b532c4e78bf119262c4c986c0692a460acc984d1d104d9345e68b92f58c42184c54b4d178536345c4f1854525c333cc30d8a6aa13f147c18f81e72506427c1ed8d6aa13f4a0c18f8fe1053a0b9c02d83d5115a0b6a6b5c15110be5d7a68bc29b045655bc1ed8115053650fc68b94332a39345e14d8c1a93bf08ac1ed89de941327fc15c8a2693bf08ac6b58d170c424fa414d82072996277c3838a09063e0b9c06f8f010fa620d484f96c314dd427e527847914e128c638387d3113a4c34a8e8713142d282614d822b1ad64b8468b862127d2081ca6589df0e0e427c40787d30e862a1c49f8a312bb2282284fc115113a4c347858a169a2f08ac1ed81150536494468b822b1ad64fa410394cb13be421eab7951c9ad7277c14d8115052618843098a83152256ac50d84f72c1d0a4e4ef829b2c921c4c48b87431282547448b829b05264e924a0c919261213dc30d8cf29233421c6a74917853635ac30d8aa0852708ac1ed829b2c9225045498d4f2b564dac219822b07de345c68e8f0b1136228c452883310c2204c8e280df122e40b41494917922e24646a781c50b0a0d6c1af855f0aba0ce415e809292830a6c30d866d154124f64a086070c4224f2815d7771937151c64d4d239a46183c53b4ce58ece2e360f3909e96fb33945c68b7c99cb13dc2788b7893c759644f44749934a40ac3a449df853608aca1189df13c64fa430994a693bf278c3038ce50a7a15144ef4ce599ca15044de4a7594ea26fc2a189ac94eb15142a38c828e931d243a889a52d9e4bd217fca7505fd599e0f38152ac1f1c4cb555207973a15044b849ed8cd6583a4a0c9410c1e27b250fc115240e287ab24c1151752186c50f5433ae06186ca1955ed8c3635ca674cce90c362a242788a76ab3b0e743bf55058536599a9e7c53b1a6133a66a784f11a39278e4f189c10a8233a24f1c53d0a8a278a539ca730c1e4f3c67d543399e613b468e54078e221c4c5c752518e221c4c5c952078c1e2eba693cc930cde349a843c61b1511217e0a980d102a10bfe642854713810a6e14d885f05fd0a6e17f822b0536421c10281ff1e0644da843c5fd0d1a1b6c3ab820503fe39f67818e7ca02b06dc45c4fdf8776010c25f4e7d8a3212e428c8fdf2281382e19496d106a10a6e17f82072dd208ac1ec82ff0bfa1b2c14d868d0456537c7058097012a4052705c115040a07fc5ff8e0b236a0f54a824e0b82be5b440d8827724a12ffe195832902be582c0504bdd8e1e2e925c6c4ed17192e465ee84f717210a6e17f868d04560a6c04a80992e0e1d5c5ff807508a6113c1d3843097ff08ac14d82ff0bfa0b4c04c8095012e1b7c36086cb040e04541a88205065209dc02d8bff018a051409c82e697ff10441ea83cc90bf081cb74429b85fe081c115829b07b25ba22e0c67919050aa684382732da10a6e17f82070535058e194832b0496058c050429b85fe17f414d943326d90a6ea0382a905fe5c6473e92071c165a045ff96bb053645643bf8333038a217c9d191a30b8234f2a19d719210e4b94b68540785fe081c99ec22b07b65ba292fc8ad05cd45ce0f182d52ea1295e49f806914ad3aa6101974089fb5d5c5bf446789fa119a640d433280d0bfe17f959d0d1254c260ad2a723391e9608087a4981b122c92f42ff8bfa08ac99e82ff0ec656741e786891b6e2f343b196fb03ce1d642ce8ea91b6d119e64089ba85ff119c115959d05fe139c1158467267a3034a458c14a29b255cbba8982981b4404b1e9172945f3034300861b145d0bfe2fe86892be6558cb8982fe897b453425e55298e862c7427b8d5ca4cf33f427b8d5888cf119c99e9648a20f5dac49683311255119e233933d045617f4b7496832e7615044488c1492b342544ac8331130942561998335159d119e2338765267a08ac2fe8a4324fa42542aa4b81973e13dc5c050958eca131c344939d212a1b6caf69449220d119e99e846728463056b418c15066a5baa60ad4cf022a54849338c152a525d32448c8910dab00fc36a5649ae7613dcb914a43ae0a1ca4b7e8a42ab3b4cf4b744a43ab3a290a233c765045617f4345939d0db6416423396e92bdb0ed4806844aa8ab2ddc2a18b88a67b0e1499e96c704554fc65d184f717114cf61718384a55b4ab44e2854313654ab62a2902b8a8e322236ed02b16fa15044b44385870a08ac95695ed27e2592436e52ad870a14cc11592ad27d252dca1152ad870a382e90385452d011b76a46861b0d634ab45288541126113f62a2854313510e1611587290e0e1ac434493e907b252741c883bd04065d04a2a83851c161d2c7b9815502c615dc27e933d15762f644c68ad70dba300255dc3331575382e08a86b128aa0e148a8822b293a0ef434482032e820f649f495ed0e52533c7b9816329b615dc27e951d2dda2f7452f81fb0566382aa2ac6b1045652741de83ab063e2e9e101962c95770cc44b04a95952a2ae43368aba952b19c433d8ba68d632a547b994552bce1ac40db9442a8ab17f436f4a95952a04547f195e72369383e7079455181d5e060218024ac93145407d9648aeff19c46b74a9584565dfc18f876506de0d241a383d915295dfe166916507b25dec7c3577d83a60542bbdc34906515dc637b85c8aed353344f056498ec6) (q (ReplayFast.packedGroup 6 0x260e8a68e0f2cd2260a657ccaf291e32ca8a5c67d0a860e549e950c3990651e466d42ed89121c4c17650a58cde2dd284fc74329ee218c843c6710cde2aba5b7c3330662253a49ecb3512790bb62d393eb0bbe0bb4264496d96de259ca3c896c97d70ccc198894692fb2b1c4be8beb206319c4b534f7b8f5e2bca6bbc7af134516d639485b4844304041104a4189ee4cba301ca410c05353e05b92ca9a771c448a546a18dd61a82094c45902510b2616882c8988f16dc6234d238a9a566268ec56b26a933a62d7917c99731c1c9c94c9d89264292635c53d22e917e61c385f890431c244104c178a8245723d8c67b0f610cf62a3833c8fb314f43ec464f8cde193a3d1c7430f451a863a386a097b702ccba1408b833e022a094c19f02512e3e27996ac9393272427b84f113692dee19a8b0496732c041988bde92c7258c19a8aaa9303232c4c04b35958e0cd44be4a9992f22a64a818fd312f72b1419a897a953316fc3a88331066625449a790c3129d25e653b8979066a2b0a53bc33106662532539cabb131a298e19a8ad6930f298c5688335130d298e198833312b5293e4d98fd3138929364f583331825291ea5c94aa83bf077c0c74a33840a55a2518d1692abe3bf2512c5c324e5287e5bb854712e9285e172934c93ff27fc62884ed188928564f5853b1a79284e6738541137d282eb318cf693ff13cc27c8cd293e30b94a5185ca93db3c3c8da49e9a70a14d429d89e493c70b8c4f185350a8227524f1d3cf2eb9277e4ef85450a6e25b24efcb7b0a7625a24eec9710a762e624cdcb7f0a7a2e724a0c9470a822ada49ecbdb2cd225f2495c92b13ae14e44d6492b8a76151c64e4917a99a5da42a38ca68b870eec1d491411e065afa25bd15120650a6e38387d3206621a437687110e26170c5c742938a6608ae25b84bf092645020b6c16d040e08ac9b4831f05ce3dcca2487fe845705b4103816d05260a6c1158115125624f448b8c170662282c3038621140d24f6149829b05c624ae44486212ed624ac19891da92770cc458542c7969e0ccc4b9416d8e520a6cb32816d058e045484f822a858f04540b6829b058e50fc149822b0e5228cc198833313c61534079851f03ba063c0aa933d13fe475c0a5893b25c213b48ac872f109a226c419893d03fa08e48e48a24927b2cb48e4939a9277101ca7842c7927605b4115829b127a0814394966503fe03cc0ee82c727f524f63098621022a1ca414d966502da0a4c1158a05066224f249dc6210c2605b4149829b04560454394966512760ccc49ed09f145905b614d816d2c9224f40b6c29b0e52599497a816d0c360a6c55346b193e20cd459c416da5ea0a6c6a782930ea208ac4cd89e901e60b8c10281ff0d620f6c4a089ff2cb60cbc7d7818d038205b469d499b8ea20cd41998b2d182208147cc831f12824b84173925f1e16037c074838911364c4c41996c313fd1ac678194948b63412c69e44bd93ba0ccc6014293822a0a4c3038621097a287408a84bd2c8a08ac2d882930c0e1884358899b27d20f6c50a8a1324fe285a2d8c6b10b6208aa49ec6210c26045450d47a58aa21e9225ec4bd0d634bd414944bd8526188478089df045624f4af5875926fa17f41dc93e90526181c310899b097a082ca8a82031e06345c27386b10c42045451849df93be0a4c3108f0093bf08ac49e93e90526188425e89df2dae298c29f8a4c93bf08ac49e82930c0e18844cd84bd0e261c1c431889b0e5e0f6c52f493d845624f42d8c5b10a3203ec3ac9192927b0a4c310829b0456181c4cd84bd15321d0c389893c933719ac54c93e913d912f611584bd126b0ee4b609273123303c42498f2c897b0a4c31086070456045425e8a9f122f15340ee80f3031e43dcba9851f27d20f6c103808323ae588a25ec2930c42181c49a8a9e85270a6c1499649053629cc1498a1f195229cc25e89de8527291c1498a73053608ac48b874318362464389899b01ea3e7c91989ff2a6e28924cdc9191282266c9704a47852629cc654493d98d62a14a8e42938e2629cc14d822b0e0e24f4523829301f648ccab789af26d6218c44d872f07b633a2523d505127b29cc25e89df0e0e291c53b8743053624f45398a4f0a82218c44d8713150a1cba54dc5372e6d29ce14d8a7304560f6cb948aa694e729cc14d95ed154d29ce08a829b287e08ac28f8a4714e603cc0ee854d185e063c87b975323ae2d4c54d93e9040e020a54dc22b0536348c54d8a770e8649fc59a8f6b20b529ce14d8707148e12f449a8a73127a2a6c53b872f0a8a1d0c8184ca9840e0b8a16fc27b05bd2cd652c860f1971282e59a8a0a949f2a243078d56897b0a6c11583b90406082c7819273097a04542fe8d170a0649442738a47149e54743a18a76897b14cc654868f0979345e1dc84bb1ef616bc8a04a7785362a843078d76949f08ac1dc820b04063c0c9398a47053617f42d593e91ef632a42739086948f0a6c1158a4f040e291a527d3e9040e532a512ca590c3632ca4ffca770c36347249ac29b0456045438389df1a2e081c9f494cb213e0f6c9d286211e0228a43a987f9144a24d44998a4d13fe01a49e29309236d24d638387530ff2326449a8a01149e0ae48db8069261109b68e7826ca74b0454115829b13be345c1ed909f040e4fa4a1f956f05fe532c38387532a3a) (ReplayFast.packedGroup 6 0x340fd87430e2605b42d8942905c6508c527cc49153240ca2d8c5b1001a07ec0b68a4f28461d0c7ce8c272abd3e7619989ea949f00342d894230e2607ec0b687430cda40cc1998a4e8b6303cc006871302da1cb444d884b156616c40aa832b236a0cbc13b808c8b6316c46894de7aa26476c0124d1399c6329466a8d308b6316c4690400d83f600346898ddb01f6344c91985490a2e12fc1df816d0e260e4490a87430f5e53145a98957142a40ca5a9c54901f60774a188b529bb703ec2a48517097e0f046b3d5d3092607fc87d4d1382da1c4c07d85490a2e12fc1c892152ba6125424987431e5a323607d95d30e02152428b84bf185640ac62485c3146531260b6942912ae40ca615c5490a2e03ec0ee95e9032a063c2e188d7806a517a006c0fb001a49cc0fd871302da1cb444d884b001a32a44488207114621843e187431ee60554a4590330ce219bc592894d15d6235c0e2910b0b0a4eac963802f015615742af89e3867222c2448c20709570ccc198895112aa3dcc0aa904b12a500360b68c2b180612aca23816d03f600346158891180612ac3a189e298835cc419449e382da278caaf44ab81f6153c64e84ab2cd612e41e084951e6912ae60187130e5a03ec64e854f093a3e5cafb813303fe12ac35181551a42226c42585b12c6930ae00681fb02da2244389816d0e86300ca469033184f19bc65b4891866622444f5400d801a0884171400d8aa203ec4da82e32bee00348688c26801b26d40b68713156600346904c279f3a2f061028f02801b154407d87130e5a226c42595f7072248542a880fb2bee1ca4b14916b1466055439385b1001926d6a7894950752011c24a802503fe0b8a4c9c729136a13cc4c94b6582da1d0c956955e93a71c4c396889d11361d0c383866f2d5e51e4aaf853f13a52cee59d84fb09e6323259dcc2709e230aa569cccf09e63102563c1dd2c112a6e9f4963d20b519366f38def0c9a376a531c66f27b128c654d8c850a723372513d02b246616d427989cb0a76342a4cbc7af205525fe4bf8d1309f631224bfc4f318d124f665284f1191d07ee3898b3b03f649ec49e89970e8605b4396889b040e2b4c4c68be914c659a24bec53712fd24b64968ad30e8625f4b3488892ed60a9c84a49978a2e2d924becbe517c20a9c51349498402318cb42493d8e2625240fd927b05ae2eec0b6872b11362cec49e949d07222fa45fa88331ace263249ec713177605b4395889b0e862634103897d158e19c449e497d8e2605b43958899107a2284439874322b215144be916905da25624bec16d05da265a16bc6890ec618e4103939f20ae597c16b4949a4f61a248de81fa8883105422041fb83f62f0459d87430e2605b4383872b1136228444c8873107a49ec518918925b225f453990330ce22b4c4a48ac50efe0bb41c8949d132d4b66103927aa2b32f8480b8a26946303ec5fb92d9040e212c3a1816d0e0e25f48ac8a30a5b3081c5619273877e3274a889328a2b3081c4c08f7302aa412cba24e0f82da2fdc5e0915902da1d0c7078a30a2b32934448c74f2b2d07ee93d8b3b02da4b640fd889123121c4c39688a110e6226c3a1820722b2081c444898124e60a9c4ac93e908f225e2448d1890e2605b43a1820711224cf65399032912318e456193e911214b6693d851981f614641dc84bb25b25442818c713204b05b49e54e0f8cda304a5f6c72d1136212c43380fb24664bfc5f649898e8640c2496c92d13120a9c4c24bb9865e5b443ff4b3b977215340ee87430e2605b43948b3b24f64094079818f23ae4af40ae8e0f23922b4c819853718014cbe6748f2c9c1f05b43898bb924f603cc2a681dd031e475c95e872902ba2cec81287431c1e2f642a19032a57b03cc2a681dd031e065428f8207029600d482d859d03723fea5a9c54d03ba145c9ab8b532d6d170e9b081ff0b852efe0ee854d032a01dc8e48fd90a2e4af49ab4b3b97720774389816d0e5a226c425887924f61b448128b3b177603cc5fa889b109620cc3a892e907222efc3478bfb8a9a063c0aa84490826454c6004bbf8ea2226c41992e90a9a063c0aa884b177e33545ec4b3b8a9a077459d851f01e606540c791d70296081c01a83b520b64fa42098c232b524aac5fd502597d21b462a681dd01ea145c812818f26ae475c1e18b530da149ee389816d0e5a226c9328c129e431c4c9e54bb999522ee2635c07d18d52ee60b68bb903f6304c601c71315652ee6389816d17722f049ee94f10722219c42592bb24f52ee69978c2f0e2605b4395889b109603d4997935707223c8493d8bb9180549eeab5973f17db2f446018bed24f62fe2997c51918162ee62a88729178e05743b48bb90d1e1d6a5e3d32f18252ee65dc847508f62f5a5dccbc717714cbe389930982da2aca97acf5717552466b4283bf123259aa550ca910ce62a822e0c5c119e124463389596917f24448b088bea5c30d6405a869d0d360cec86552cb85662c4a93fc2b7158d49ce3a18707125a28ac81889fca4a319c4ab250178b4e405a8f5c63902b903be2a8815d23d60ee4100820901dd476e0b0951923693f367e6933ea39f08d47535193a5e6573c0fc517d8a8255128bac02118752b4e338866b15a5457629d853913652bbe23d8aee958719c43378ac2a2b340ccb55867115a5383e335866f17ad))) (q (ReplayFast.packedGroup 6 0x5b400681fd02ea09b4255959b243922460b681fb001a07f40ba826d0956139c389872d11361fc40ee80f321ee582403394c50fd2157658584ed162d12ae255866d0e9112ae14987130e5a226c3a184ab206615742769565093e48544e5455dab3e33da255c333138a13b44e8429383ba4eba136c17509ce1d0c389816d01f60c04b358391242a09b45a989570526557c24ac7af29890a4e4cb8a2684db139c9b384950e0259ac0ff91e482eb139c389816d0e5a2294409889b0fe21d0c149820712321064198867114be557ca9182b320860cdc17189c902ea09b2149c71305264f2c64042ed8cda3c8a149c4e70e2603ec180966b294225fa0fec00d05da07f41498c31095619c4337953d09da2baa255c1fb001a0bb42738293099607f46188b6508cf0ccc1988b6f09da2542149c2ed001a07ec0b6874305261064a4983312abe0b8ca11429383fa0bb400684e70e2607ec0b6872d1136212c3a180fb185e22444e98b3b04060ee457f8293299640ca0fec2ed001a139c38981fb02da1cb444d8743285207f425584cb0aba278c23388c19a5228a22aec8670e86559446044cb83ba153407990f711ae063a255c74302da03ec6468549099507f6a14871302da1cb444d81fd243a12aa176c207001a1c4c0fd816d0e5a226c433855d26d60bb449d893d16ca0ccc84a88c189da23044d1493d8e8605b490e8c8c92770bb4615800d0e2605b4396889b10ce4bfc3a4ccf709da34822aec00d03f605b4394868d05da4cd48de855d0e9a1d222aec7130e5a226c43387430e0e1574276893b06665abcab2866d191d24ee6bb88c1ad42272a2aec7130e8652148198333243a26ea0fec71302da48740fe42ed801a1c4c0fd816d0e5a226c17693cb09571c1c96e83332d5e24f2176c00d0e2605b49e581fd92fe26d4640400d83f605b425581fd0aba0bb449d800d0a8a1d442bc87130e5a229440988a10efa226c3f8896113ee4de48cf931f226a2304970400d8aba07f449d82ed001a1c4c0fd816d0e5a2294409889b0fe209c64e28b0b1a0e1d343a8931f057205d4138493b85da07f4255800d0f5e1d34394874885db26a42ae81fd0956003438981fb02da1cb444d883305da293c2a5868f153629dc338866b0df62b8c5898f7907221d6c7b9821b02aa104c49d4a778e861c4c819920906662582527c71302da1cb444d87432996278c8199565149e222428f82d926f23aeca47862f12b10bb64d4855d03fa12ac00681fb05ae1ebc389816d0e5a226441e88a110e6226c419874313c6293c338866f15b22bac7bc82ed072252747bd4a4f8e261cb444d883320664824ab28a771296551c4a849e382da54f45b79032935315740fe871303f605b44f194c5149e26a49849662935305b400689a8949f1d0c38990331e42255a4f1c4ab0f5e07f400689e30e2605b4559846693c715740fe84ab001a1c4c0fd87af0e8605b4a148a4e8abb081c0fe800d0e2605b42ae89a90a8a2acc4f549a98e262acc67b455d83fa12ac0b6855d0f5e26a4336866b1ae526a6389872d11361d0c4d4455d83fa12ac006871303f605b4396889b0e8615749b589a9a0664994526455d82da1574346871302da1cb444d887910661d0c38389e302aa0cac1978337048626a419996af2aca4ee433681692d86323a4d4c76302da4d6c55989a913aa50e479249e38e2605b4396889b10961d0c38389e306665abcab28a7d8cda32da4f1cab3135233544ea455d8e261d0ca42903306662acc4dd41fd895600340fd81dd0a9a03cc0c781550aba4724ac487af03fa080c4f1893b0826280e347854d1bce0ebcb7249e3895603cc2ae81dd21ee1ebc8e480670e2607ec0b6872d11361fc43a689e30a6e1fa459049e38e9a157425581dd01e61ebc8e490f700ce003438981fb02da1cb444d87f10fd22c2a49dc71302da1cb444d884b0e8624ec8a994f524122c8249dc71302da1bec49d903283fb12ac0ee80f30aba1ebcac491c903f60034389816d0e5a229440981fd26960ca419b89e3140614dc58c952314f9280e580952314c9278ea62874324122cc22aec4ab0aba236e0ee80f321ee081c10588d98106025c8b2855fa5da0ca22aec4ab03ba03cc2a6818f02aa0034389816d0e5a226c4258ab3196e34f466a8cf6895707ec00684ab18921574a35904102da081c389872d11361c1c58589c5131233b22aec16d03f600342558c492082081c21987130e5a226c419874314e640ccb55867116163dcc0aa88d925d25b0c2af803312ba1574a7548d98e261cb4451886111361f0c46c8951161a4eac0e285852216038c963905511631164054833b13c5157e3898743206619c439688a110e6226c41992e92d860e44019949d12c2157450190171645157621987130e5a228c430889b10961f0c0e285852096442c96390550aba157c054833911b622c2820d04102da4564389816d0e863c844ab9447206545663899158a0831c4c0b6904122b32acca53509586662712820c71302da2acc67b8d210e261cb444d883325d20e446a987130e5a226c4258d3d163e3bfc0aa8413065e3e7613b844a989312ac2d882e29533154c0ae8f6b208116c603e8553040a53640ff9192895707ec00685b11532081ca11871302da1cb444d884b0e8612aca67903295332a641714c2798fe557a54cc2070b63) (q (ReplayFast.packedGroup 6 0x320c66685c119e205b466d8eff086a172a24fc5cb1a990af62a880f5001a330440095f707221c4c0b6872d1136219c2e58d6e84e32f8c0d2c4ed1fa505d660f800d8e2605b43a1800d02ea2364396889b034a0af424f95af097a09c443e866b2aca2aecaaf892d8a6e276a43ec00d11b2069415e849f02ea56bc25e82710e2605b4396889b0e8627dc8f8956484e31c4c0b6872d114a204c44d87f10e862dbc37d82712abd12f60068175093e0af40d2871311b205b4396889b10961fc425e820303ba154c079819500ce56240c7850d2b5e526c1d791f10fd22c2cad48b20897b0af4171449f91b20af40d294c502da24b4389872d157612f444d887d093e4c22496c2bd034a1c4c46c816d0e5a226c3f8817501e6154ca6282e305e607740ca80670fd22cc215ec207057a069438988d902da1cb444d84bd204a21f43358c1a90fb1d0cab289ea8fb3038c03744bd82ea0034389816d0e5a226c43396bd09790af60ba81a50d261ca41498f2a834b06940ba871311b205b40068743057a1f642b3887d28d629cc8198671165205b43898743206619c439688a51026228c430889b0f8610cc27b8f7302aa25840e285852756442c1ad81ab01c602ac19c88e52dcd21f615e85672b5e1c4c0b6874316de33b443e90330ce22c2a43ec54113891f6610381a4857b1a2c1039530834b23640ba800d057a05b40d285670fb219b4a2347d9ad7a1d0c7908957294e557a2b3c68b10f906960d282e2857b05d43d7816d001a05d446c85b104ba1c4c39688a51026228c430889b0f8610cc260892d0fb21d3c33689eb1aa613dc8b081c50b0a0d6c1af81ab152e246c19b8339057a069c22c879f06561e3442b81550ace4eac8859541006601ba3ecc92d0e2605b4396889b0e86559449e87d913c924f67908a4c925b5af40b6892d0cda33da496d6bd0e8624b419991972abd24b6b5e89c491af235c5f448d9927a05d446c92d9001a5af40b6894b0e261cb444d88a110e624b44a8c7210b562cca4a5c93d25b200340ba816d0e265af43d791890e8629cc819867115ad24f646c92d902ea0034101820b0e520b8c3d78f73293605846748c3b07a6191a49dc5452ab92366006817511b24b64b5e87430e2605b4396889b2062260c5ef48d9a5b205d41798c1291af15144be4891a7de485243ec50d0a96582481e81e51ea20e7a0fdc48b18d506962868ac682eb00340ba81a503fa07ec46b94cb0e861c4c0b6933c83fb077407990f7007e23620fdc175001a2a3c0d281fb14e62bf40b68743299e557a0fdc7630a1a21f20d2c2070e2606940b6872d1136219c00681750e862a3c0fd936b03fa235caaf833311222934b5089b291af2a3c95641fd83f605d40068a8f0e2606940b6872d1136212c43381dd01e64c6c87b815500ee12f446b87130e5a226c433816103fe4bfca4d8c3b03f9235eb508cd51a7912f697f8cf683f706940b6800d02ea1d0c99a88d7134a12f4aaf81fb14f912f6389872d1136212c43383331a3a26ccb5084bd13a9235e0068175266a2a3c0d2816d0e8652144488afd2abd22461998f2113751dc6b63815c84db4c4c32341a5840e069400681750e2605b468e93dd10ce212c136877125fe2f423b8d6a117f212f666a8155236909b697f8bde834b05d4547800c82eb00343a1816d02ea069413684bd0ee2524ca11955e8ee305b43b884fb164a557c29990288ee305b407d90290a66557ca1490df15b112f638984bd06660cc43968955113613ec27b886712962dbc07d90df25fe255a25ec98109f613dc4bb897b092203ecb1590df072248548a6426d85c606960ba800d0e8605b40d2826d097a508caaf866d0cde1dc41038ca48ee313dc1039484897b05b427380fb040e40a48ca853313a60e447ab8cb684db06940ba800d0e2605b413683330e5a226c4338771112226e44d396a1040e12f2448c33309ee3c8410389ba8ee305b427380fb040e46541c89215149909b6389826d1e42081cb7b426d89ce03ec8ca8391040e485460941a5801a05d40b68f9f034a081c389872d1136219c1368771093e07ec6524771a5fe338a136c4f70ee10696103874f0e2605b4396889b10f2212c4338175001a1ca40d2826d11224bfc65248919f3e5a841028d311a2607fc20a815529360cbc0108c3b04864e34677426d9f3e409467141a582ea13dc389800d1f3e409467b4175801a1d0c389816d02ea06941368a731122508ca67916891231d0c389816d0a0e03ec81491950eb21d5c29989d3112245a43388b25299625340e290550ba250ba136c2e3034b081c0d2816d04da224660189d3196d09b60d2817502da0ccc60189ea834b081c0b6800d1f3e06941368713261232da3b8c743290a309a136c7430e2619bc0fd955f0a7e2acc67141a5801a1c4c98481a483fb294c65982bf195d06963a881fd196e059c785889b109620cc69e80cb89164c0c9938cd5082a14a401980cb034a1dc20fecf9f19ed07ee3a1866f0a86557a0bac7430e2605b40ba8ac303f62f3c539916883f70b8c0bac207178d00360fd800d09ce07f40ba826d12322a6c4ff44ab83ba03cc87b818f23ae4af4b49426d83f600340fe81750e2605b4396889b0e8609b4255889108ce235c276849f13964944587449f8e8619b490a849f2065235e0fd800d03fa09b467b871303f6) (ReplayFast.packedGroup 6 0x1d0caa28207210d03be3ca80cb001a1d0c0b680ef01f6081c84390332a8a1bbc27384b721be46541c8880116b213ec5b848018e861c1c400896f156e2e5c20a833c90031c1c27d8f2916bd03be3a187292e7e3e7c77e95450ce219ac3378aaf01de2dd23cac0cb001a32a4351c2070971032e00680cb058f53f4a704175adea2ada065c743001a00bc0b680cb2a8a4fc40b6800d01961d0c017954509ce03ec25b919507224bd2065c0cb001a05b4163817509732fac4b142c7858e0ccc4b7896712e229044b442c796962d145a68a41168d05d6065800d005e05b407d81330a0e46541c88b57066625c490a92c30e1a0b1c1ed8a32826700340b68133066625ac4b78d6512e104ce0b6950317da383a065c2e3001a00bc099820503fe05d4a4d80211876032c138901d1701032e006816d0e62226c433883310964bfc5ee80ca82eb05b40b3817484e351645bf40cb82ce00340b6930901962dca0bacb7d0e62226c43388331096032c9328b7281974bfc5bf80cb173104ce07985512bee0e447cf800d02da454490a8baa81c74fc4aa2402f8cda19bc5b9400d805e04cc07182bd001a5372071c02f01c604cc006871302da1c1c396889d125603cc138874d0ea23504861402f805e00340ba86a30972261c59e82d923e21c4c0b6872d114a204c450877d113a1c1c3e9956f1e022484491931f226a0ae4a91845b066e0ce4b36832910163e0435382171b3112e6351813309720af4071854b0e2605d40b6872d1136212c017800d03ba03cc0c7958902aa080c59e83311a06536caaf8a03189e53d2351c4b90f5e038a25cc02f299e00bc00684b9130e1c4c0b6872d113a1c1ca6d87d28973038c01781fc84e349b436840e38266003413880e3122e0af4150ca130a7a15144f040e3805e0034138898702660a840ba8d5d057a1c4c0b6872d114a204c44d87c3086612e47b9815501c61a8c4f981c5221609941af46a38e2605b439688a51026557c3a289f3038a410c53f40e389ee1c4c0b6872d114a204c451886111361f0c470895b038a4eac2c2910b06be5a5c07188b0897326fc58295a114d112562928e8c857b03ec93942a18e2600340b682a10e5a2294409889b0f8609c40178495164a3dcc0aa82bd12b62bd421f910a857b19f415e89ac892b1c4c006816d05421cb4452881311361fc40178271130e2cf424a89e1150e4c3465344958e2605b439688a51026226c3e18f7313e6055415ec1c52216410c52b42a184e200340178ad11c2e261c389816d17fa40ca099c02f001a0af425c89870266279c150853b1a710a8624a816d2ca6557a099c02f001a12e415e8175130e1c4c0b6872d114a204c44d87f110ce125409985330d460a843ca9523056654e23cac93f0a8a29a2150c0fb0a2e0a8425f46a392b614ec58d4495892a50a225cc2bd0e2605d40b6872d114a204c017800d03ba03cc87b84b916562a447d78c4089730af4017849f85e607f215ec71302ea05b439688a5102600bc0068271057a279c5958d4d038a410c54841338e2604ca15ec9870e2605b4396889b093e530415e449f8cf62cf215ec16d249109c601782e2826705b409941778e5a226c44e8867104104ce3509032805f081c13882bd001a00bc0ba8ddb13e6340c6b7854506661ebc389816d0e5a226c6c18673249100be0ba800d04e20af409989f3005e15142a08ce6805f3574199871302da1cb4452881311361f0c0e2916106be5a5c19b8339065605540bb910b005e127c36182bf15222a84924449f88660974054806f0f2a1ddc3c6816d0e5a22843f182c31a0652940d3804d009208fa099c205001a05b40ba82710d260af42a780fb2d7a3e5c64e923303fe3c0c25c81330d46055424f8d5d0e261cb444d87c32216019c84d449f93c2273458f89d684e3081c138800d198109c6400800d198209c40b6800d057a1c4c396889b093e23641998a752abe1bcc4338d6f0d4a340a46cc867135a279c4df887d8cf2585a24fc207093e1704103887d1002330243ec3330e2605b4396889b10fa329c6588541249121f6199871302da1cb444d889d0e0e151ca3c92491a71127e389816d0e5a226c43389ad040e279c33c820503fe172c7818391072e58ac4cc4271840e00345ea8c0f0cf2127c1388a8f17c60e74389816d242d09c624f800d17aa303c389816d17de09c42e0c54901f657dcae985c3092608141e4449f801a2f5460786790e2605b4603903517c6127c5f7850701f646541c89216897b577444d449f801a05b43898c07206a2f8c33c84f10e56226c433820503fe172c7818391072e58ac5e242bd81e60af40ff82050aa601f40c9816123250af60068cc10e2605b4396889b057a00344198729093e19d425e87711b0512f633c866926d646f4b6385c1185a3f4469c449f840e12f40b6800d0e261cb444d8867093e3e7c43e44bd8e2605b439682bd001a30ac681889b10ce05b424fd6171add0af6103800d19820af47cf800d0e2605b4396889b10ce12f46a68ce70cf20e7424f44bd801a12f433c8d6e897b0af4006871302da12f47cf871302da1cb444d886710fb33c47cf820503fe471ca4d917519f10af6103800d19821c4c0b6872d113620cc15e800d10fa345411c8d4c90fb1c4c0b684bda06a35ba15ec2070e2605b4396889b1096219c00682bd19ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfd473543258e1223d20b9cc1f097205cc6c284e7064a0c7c1738fb51f2a079c7f0855f00b60d04b20859d20e60cba192cd5d1f323e5468184e91a5505ce6c2831f0ec23e5419285231c6a3ee42fe863b0d6e4dd476f82e71d1a0a54074804d02e6079c7f092830abe39b414e900d2ebe016c20782db1c62394c767825d0062066c9a44173863e1d841738fb926ea3a347ca8f990ace05cc4f94567863e1d841738fb906e23b140908e5305de2eca0b9c2a126ea3a342b380df0d6e360c0b984a5091234aa0b9d30f106e1f8c41c8da91b560ab41b3900d1cda35ac718804f02e6090455088aa8acf2e0c534821719f112e660f84b91b0a139c7cc831f0ec23e547da82e709fa157c25fc4bf189630fc2748c5a8abf0c7c0f38d6b250512fe25f93bf09d6345225fd3a919cd12e66c284b79f323e543b0831f09724a6c7a282e7027204fc1ba829d1b0631d425b831f09724a6c25f86230fb512fe18f84b91e8a148425f44b98ec20c7c25c879b05ce190c2e884fd244e31d227ec13524a512e663a84b90bfa14846c184bf85423e5423d8d1519ce353433983992aaa4f1a25ccfa70ec204fc18f813906ea0a743168f95096f081c16d809907d5127e645853b134510c69f69000875f0efc2a7868f2622114c01f934d040201fc04c84311efd0b1e4e2853b19c10a6e4a7854715d109b62a58763207a43bc9648ffa83fb15248dd876327064b247e3417982f2151c29c895282f3253429d8aec82eb24dc29b8932826703d45df40ef8e2259f42f940e3927214ec53d40cb8e2213c48b4402f886a10f471c400d805e00345d9402f801a038c07789df02f204cc1d780cb02ea1434017872903ba03ccac4932b0576052cbb7811704d905e6077800d01c6277c01781330d1e032c1da8f4100ce4fa407783af2a42416c209874d001a05b49fb872d11361fc443c8b510fd22afa099c0ef001a032c071802f11b653da077c00d075e038c017874302da07f4077820709722af424f40ef826600bc0fe800d075e1d0c0b693e92a42081c25c80ee82670a6c00683af026607f4071874302da05e425c849e853700341d7813303fa05d43a1816d02f212e481983db2a4107f61d780cb02ea1434017872903ba081c07981fd2b120a6cbb7802104db125c1368ce8853705d4065802f040e07f40ee80f30a9a063c00683af157a1434071874302da4fa41da905b2a42104c819872d0536226c42588792b520b1c5a8449faa8a2e2427c8b68875f1ca4065802f02ea1dc4071800d02da1c1c0bc85670972427c44d87430e0e1cb4a9085e7157e2ddc4ba949d082a0b5e1c8833c82f3081c017417582ea038c00689df02f105d60bc800d02ea14dc5cd417582da05e4299802f019612ac2738731114a204c450877d11361fc4103816705ae038c2bc800d168e2e140ba8ab085af05e4071802f0196003439482d702ba277a0bcc179005e1d0c006816d040e12e41d78abd096d0ebe0b6800d019600bc0718179040e0b5c3d784b90e86421c1d78c99169225ac5b68b5d09f24f621d7c743168e2de45b5896916b613cc531417981c600bc0658743001a05b439481dd0a9a03cc255818f032a139c28f815502ba081c55e95450e62226c10581611096080c79681790d1e280c1d7841305362fec8a982c786622ad214dd213168d05e6041809704b6157a0bac751233e0ae489a931f06b21a7434d80b5033a23bc86540e3805e032c3a1800d02da038c35182bd040e2a3c8438a1f096d04ce33590a481c73e7c368402f8196003401780e309fa0034065802f01c6277c24f829328a9038e299874d0ea205b43838517151e03ec25f839101c6277495d886912da48ccafc8b8f171614ec4b540e3951e30ac7e28b52805f00340178bab02da5572017c16d001a032c071802f02f205b400680cb01c600bc0ba829a805f00bc0998b88805f2eac017829b96ae07ee1998974805f07742a680f3005e063c3778b8902aa2ddcb5088651f1e3c5c2f34179969a0ccc198897105262ae20bac29305e500be2d2802f1e4504ce97a8bab073a2dda071c0cb0a2e152407d84bf07222a3c3a1800d02da038c6ed9233152a2d4c25c829a81c7145c2a480fb097e0e445478743005e0a6c5478c2b0b8212e2065c13301c6032c00682bd19521b72099c0cb001a05d40b6800d0196038c09982e3240e24444a04133826605d69f896bd01f648cc77e41338a661cc4099889b01f60884433920725760e44afb41338e9a565c4cd40e3819600343a1816d0e52038c15e8207058e04cc5c393e917021c3c819867102e904ce006816d0196038c10382c7057a10cc3a187290e62551444d88a3114a19c455e87c310c2204c5588aab11a6235455b8a99128e27ec0e2858506be0d6c22c81ab016e0abc19b881b0f1a05e40aa832a81c71e54099800d0e8605b40fd82710cda038a0fdc133001a1d0c0b681fa82f307149d587d902f11e5609980cb001a1d0c0b696bd01f648cc77e81fbaa8a19b45d54133819600340b68729058e04cc0fd827116fa2e1c9e5870f07b62e020fdc7311136219c0fd92ff173907ee398889b10ce1e540fd8b57066649944b841fb8d2631ac0fd86ef11222e623cad2ff16fd0b1e17184b88267032cb5e874f044204ca077cabd2065032e00682c701de032c00693f0819705b400680cb0f2a) (q (ReplayFast.packedGroup 6 0x40e2164c307116e3b7430182032e49054e18382cd05aa054c357911e82a7311c1a1412582a6489409f8765024a032c0a9876d23aa166a0a9c13f01960c7c9cb8765024a010c0a9816fa9ce17d489941538eda1b6c2cd868908d2083401183e4824b04fc18f93970086032c292929b244a50d425440cb863e04fc3b284b9063e0b9c0a9831f01963f842928c37027e1d941b78043024a37a40b7864d244e292a0b7c765063e0dd40f1836f040e05bc32286af276d04960f995bf0c5617ac9db820c81970c7c173813f05921b5c16881530bfa0c7c3b280e9024a0d0406584fd024e1af2065c12101951af618f8371068a0db234ec0431eaa1c1484485af04190d0609f82d11ee5032eaad81e706ce04e461b89910612513c5b38aad12ca2d845ae91e1066a032a092c13f05a203a416691650dae054c8bd8795024a0d0427e85c186ce0ca227ec31f0eca0dc40a885c10a490496baf81248683054c09f86d305920b44021864d1ea640341669165063e1b0c1a9834103ce04e43a843419c46054429285790d3a01341a08dbd09fa22d435e8def1b6a116c2af46bd9b62373c22d80ab0ef10d0635e834107ea36e47668e511daa397c22f90aa8d3b112c3cd869d1b9636cc6e288b521411e6e1fa8e888f2b04fc16882cd22ca472a3a8cc37244d1af61fa8e2c8c9b174448845c1836e58748bd455f814e3f9227ec28d052a377225bc4b7046a193225bce991d563aca0b7c16f276d054e18f82e7027e18dc3188153008612a6106802307d1113ea24960282a704fc91293b6827f054c18f813f1e763f8209fc15302e604fc25f8525089e05cc79d90a711b6025c04c8d810d7a1702150c20311c105ce18f86ce82a712dc0a982a102e50d2ea63916885430c7c7f092830abe0a741a582db013215dc9b2417382e6054c18f84b7027e0a8422784a905ce010c07484fd04061e6c3ca905d23221d423cdd55b133231c46258a4515c22b8c5b18c73066a1c6493147958b561d441bf80248ea312fc41096b302da32fc23a8d5a89fb12dc0a9831f09520db42278173027e35b444844a9889e04fc25f8173096e12a427e816d23221d4227ecd8109fa31ca254d61901d204fc0b99639089e12dc25f831f0e4612a436ec203068512a66b68edc889f0c7c17381730c92191c10582030db905ce09f83530e5205ca0a9c44f063e12dc3cd813f040e35b4324889102a6037c25487671e360f143a8950d1b091d464108c7489531adc6b68649054212fc77a8e1128561cac44d883318ea20841c884a91a05113e25b831f0f3604fc1038d6d0c9222440a88153040a07fc12e87db0abe35ac3ca8125201a09f4456844f0ea11f6e18f84b7027e35b4324889110be1f6a3cdc31f1e8a1e6c1038642896f234c18f88f5096e14947f09283053a0b6c04c906292232fcc1e548f591a6081c1e284b7216e149225bc4e7027e12da469c8d3027e31d4477c31f0c11234e18f88ef0e52234cb2746dd81d21b72477c13f06a605ca410ceef0da30fd46fc45ed8bda22ca09fc13f0da2208446dc31f02da1ca479d8fe118c9208609f964f0da20c7c3948039040623843234795863e3f8496f85251ad51b4618f813f02da1ca43ca88db11de1b440f38aa48da3081c18f86d1063e2082477c13f0e521e54323820b04060c7c470d62d00421b72368cfe125060a742cb946f05b50db66b586d106d9236e3ca8207063e04fc39485251fc24a0c14e82db05ce3dc404a88d98ffe0cba46ac6a31dc9234e292928305ce03a41038fe1053a0b6c04a8f710b9e51dc8aa4795863e04fc0b687292c9e1e540f38c649123079c2928c37063e3b723cac31f0f2a05440a9885f00862244941855f060e22c410680231eaa340481c48b183fe0d0a448c31f0f2a04fcb27882182da1ca45524751986e38f43a88eef28021e0a3cac13f2c9e0c7c39485251fc24a0c806829d05ce010c410820d215a008c3ca83e890430c7c39485250ece05b4b27825d1e360f146f68ed31c66182421e904c90034d7463b47db8e460d0a227c3c50702113a3ecc27327c11e5610682db004607dc04c91df2b6d1d4661b85251dde5a646fc46dd8bda0d0a368c151035e1aea367c7610973488c929438d98ae49ac62f402b8ec20d9c0158fb91ad500ae3218203041658b480684b90b9e17342e88735237e1c142aa838d0895001e0158029000d1a8e9af8c788d3b37446ea469b815a073234ac6952966112a304c60907fe0fcc6f246099bda0fd476944fd9c221adc32384fd1de9170681f8ef50d923aea1fcc3f91ac1159e8a082e689fb188c3048a9c827f04fc25c8c7b097213f434d8d0889fb0c7c7f084b909fa159c156952d224e34244fc8d2f05ce037c10385c08acf34242b3869b89d634ba2e0c489094a20dc3fa866b198e2d0c19a94c88acf34244fc854528e643146ba44fd9b0e12e618f8fe11e26148479d855e827f04fc63d95251ac5103e23a8cc2827f0c7c3b0813f0f361adc17384fd081e552c76f8def18be0fdc8c88ed4881f0c7c3b0813f05ce1e6c35b8f450bfa103c335847b26be3b7c6d68643040e362c25c82ad0d9e327c44644b9a05e0dd47ed8f711c25103e18f876105ce13f43cd8f4518f20c7c20792270ba2190a207c4f509de333a1fcc3f91a8d04fe3b0831f1f4e03a409c813f06ea0d240b2935a8683) (ReplayFast.packedGroup 6 0x76c0b980f3020d0496092814880bb0524015805d0d9e3e6401c82032c5a0b9c0108c3b027a191c99782cf28d2183431187da859f191c9908edc80bb0524015835300ba1b3c15d84630c923e6401c8f3b021607fc911962d05ce04f435192111fae109c1f88ed280bb052401580392dfe017404a8099127e0f9a0d7c50d187105260d7831f0056076c07986d109aa0522166cfd7059106be0d7831f1fc206bc0f382cf05aa0b340d78767063e00ac1b8850d02a2202488f42cf835e0c7c7f082cf04e617040d7831f005614340a893e3065d0b3e0d7831f1fc206bc18f802b059e1434b3342cf835e0c7c0158043059e0a741b382db06da3cc428680e902a24d94270869c86db4d2c3de87670a1a24cc19742cfa50606be0158f95035e0b3c0ff802b2c7209a48028564859f00ac0d78269035e00acb1c8561215a158a0d7c2cf063e0db43b2868b035e20041ba836f036212e48d884fd20d21b8227ec0bb089512e618f82e700560c7c167836d035e1d941ba81390242010c3fe836f11de3d247ba88cc896f12dc94e41af863e0b9c0d7836d05a20b3c34587651f3252d402191b10896193449b41af863e0b9c1b6831f05a200ac1f18f87035e1c840218695041a074c470815086db3e64167831f06da23641738647063e4dd4a778043236212e41bf8ba71fad12e6021831f089613f4103821b097113f63cd82c909fa04e4a9348d9863e0b9c015836d1f320c7c02188d91fae24e249fc721041a3d547878f749273010c1f088ad0c9242b410694ef03ee1e6cb7982c886db0c7c17382cf1f320db48d8900d0086112c1bf8fd707ce081ca80436d9f320b3c18f802b0e424034021836d03fe081c46d90f5010d0db6021900d0e421a543de891124e24c4c22596f309b63dac0a8868506d923be345876526e61b8234acf3101d21a7227ec44908961d5434986850d2a406a167c2cf005613f413448d58d6e235227ec02b059e58e4b0c90050ac603a40f98024859f00ac7ca831f05ce251c477893f0c8e3e6418f802b008646c407482cf2a0225048bb96f31e6620848c284fc859f0c7c01581ff004a44cc1ee82cf09a6138cbbe48ef863e0b9c01588ef0b56010c10188cc91df00ac7cc8947055a24fc18f864907c223bc92f893891df0f144774941aa0225024a3c31f05ce24fc7cc8947063e03dc323937529de252c074802b22ee292cb79882092971f6c3cd49479f3224fc18f802b01d203dc9389313119a3cc40f9864929de1e6c2668820927f00ac7ca8947013a24fc01582d1063e0b9c02183dd01d258b479695e71ee9251e18f970f127e0b548844941adfe0f9a49fc31f0eca0dbc01593b305ce03a41f1846b07ba1b7c79686448c47188c3088d7a927b124483347b180d21ec249cd55b0b6a319c4ce8c3315ca1c24b39493786fe41dc1f386db2a0124ce2cf85970ad65872490c33500d256c248bc56b0ad23e1a47ac5e32de523860fb96f29043434c164c82107f60b2246dc5b31199236610185ab1199234e34086e4919b2e8461d8024912346c496a918490bf16cca4c482185920fc41fe8df490031a2c372841f0dc11f6e3ed847508f629623edca8908ee29423cdc5b514910536baf814c80574da401546d1863e076c6fd42c985920fcc368479598ee30cc23c8c5c8daf05741e2402b9f3200aa35ec6a921aa49dc7dd46a38b6a31ea2cdcf53244a46122afc25b012e026c04f963289fb1a8c772816d100112e6806901a870b1d84a1343078ada0e12065ced3087a38ca015c02b024a032a0b9c31f0971032e01580cb060e05cc18f82bb06a612e491180391e76042c85387672a16149461b842708c6435c101837f2c59109e7798cc91c7a3aec74b8e7f033e116402f8287009a157a183c02b02e6192432382a1019500ae0158307205a03a407b80cb0d0213f40f181d30d961b1c21344fd80560c1c81680e901ee0c7c0658681272e109c35586a907d5109e1a0934b217e4cbc73a4307819600ac183831f0eca1a0427e81e303a60b9c02180e9084e0dbc2cd86450b9a1b1c330911323d9166e34086a92685109e18f868105a21b4c1a081f52696422c213962c89fb0c7c3b28681205a4e5c1ba8371008603a4369834103ea4d2cb1693b3084f109c8c243078c6e0c7c3b28681060e078c0e98fa702721cf437f86c72d521982183c637063e1a04183902d272e1b4c02180e902df4d2c1a0402b8056032c18f82e7008603a485f816f28ca435a0b7cf532d52199c0b7922489531c2cb394347863e0b9cb54977b11b1004e009866080570c7c01542a19ea617a48c2402b895200ac323820b054100ae06584a90b9a173c316834704ae082c101962d0056078c0e980a1084e423a015c4a90c5a23340158306868f0ca4aff8347002512a606586490c860c842d9871b05ce5aa4a3f977b28e90e161c68eda86db030cadc4341a17e1982183c3210ec20dd2164ceef07fe37ca0a9d61d0b3d04fe13b832e819704fc0658125863e1d9425c40cba05a032c18f813f0eca1b2c092836f059a510a092c13f063e032c09281e30272074c8a181e7186e010c3b2836702a63b741e7860282a71b2c1b38c370eca0f3c85694ef1dba0e14554412581d2010c065831f027e1d949cb966106e2049445b815106da054c1648c37060e56f42368596860f22dc61b87652d46))) (q (ReplayFast.packedGroup 6 0x2ddc4d98a5d198a4ab457d8713066a498a403caf3066a26aa1a3c807068e00ac0fd8b5914ea24b446081fd072224ac65e8a1e94eb26cc19a8afa918353dc4608a74868f00ac0fd834715da4edc31986972a421cb4450887315b32ddc65d8b2514b907a60eb81e8868f2d64a1441fb868e07ec309861b135f2cb400641fb868e26bc1028ad903fe19e40fd86230b6a0e5c2e5886b11421cb423b943e83f719e4956892d16760e742e5886b11421cb48f7871303f52cee4e2833317d126be1a38ad90cf229cc49689af143e1c4c59d4ad9868e2b640068b67166b2cd49964b67801a1dd4a904b358b421d9a56cc347001a1a048de8347255a29cc59a4347868e186c56c965096cb0ab457a4ad982da00ac1f78ad883fb14540fe459f80d2085c70d4347868e1c4c0158679265a1cb42d2889b10ce172c1ce859f089e07fc10286231a05167e1a38713265a16842cf876784a6461c57f96d1004205922cfc02b0ece1ef418f928303ce147cb54834928ee167a5b1c74515012d865bd89be868f0d1c33c901d089e07fc1028bb317621694996976722a12d7e8ba962c96bb0b9cb548bb896b725d419a8abe96b30c7c5a8d6a913ad2d361ce95dc969718cc3654b498b4a4cb25a3c413048619920d2c7110349129e1ce84a6950f1c1c406880f150e218a5a2c06925492cee21c969c966b19e44964b338a8e24b2597c0fb14052cb655387a12dd12b66b748a4f149505de38381770dda1bac92c42a38d02026c151897a956b0e7455a494d87322b6214dc29b0a8615144a64b2b840e5092592c6051f8112e62dc84b89637124c7e1436b8ece0daa58cc3332305077e2a681de8f8314ec3e04b0f816a4952586c4f722612c0e15b9672960319e43398cc495ff08cc958842895eb0c7c7f04af18d0e094c8b696d12252004a576c2d126d924b6350892c95d71d947db4a07873a0e5c6224371940a180450341bf83ae02742cb81bf0ece0dc40eb8f8695c7016c6e14ab98e0e2ae44314ae18ece17f40b6868111a65bc46db4ad989f24c02569c2dd15a351bc9b24ac783ba10c487b4ac38a8613e41ca8ab4953b2a7457d411d823a08b2556caad09da33fa535c0ab271128265048a6a957b12442839336957716b434186652e7a57fa55cc74516412ade3a18d2a956b1c1c53f889b0e561baca9a4a7f906629fa556caad0cd619d46484aa5a39650b49228aa4955b33fc2768d2685b7597c16d4aa1954213c427d8c5095432a8462f41e183c215349574aa5a7c60c22550c4f31a3508961128012953b19f433a8b40877b0ef41d59512825b1544a438f03025a009254cc25923552a560f3859c83d307a4363448181561202548ca5d28f22a020eac1d503ca1b1a543c6eb270129febb6886294fb0afca474a7b853a0b7253bc75b032a07743b4425584aa1852153c2a7157d298e5f48b0b138a56846764a6194de13b453c4a5f936619f44b04a5789f24c9a496c92d2065294e5378a97128a2974ace8a7894a317f435e8462949f1a0435486331b6d291631996b8946715c48ad49b993724b4a514c30f024e4ada513c61725fd28963448639273d091e8058246942746c496a86629407141c8ca49fb866647024f1d097029526e69ca8c21272a26e23edc70b0fb5021e1d3808693c303a4bc0426b856e09aa4c8c6771321194632892fe93bb3dbc4a995e693af0cbcb6895e6905b20b4a9d49d3820257dc1dd83a91e690b7e01f82de9393506cb0649bb882a43024dcc2b715a926d61599416935b1a3416586e0854318bc1504871863e4042153d67b10e20a9a4d4cd1f19e9269e33c8c84934b080c4d144a9941a12a44a1417582ea14ec2a28a60934745dc60a499b877258aa4cbcf032ba505be3de816e93230adc7ea49838bfa435c0b6498184a62ee2374c6e923891b463688c1c90831c2442046e7882a1b9a4bfc6610cc616e4214497d876245024afc07f017a257a4bdc6c70cc1256eb7c895a92e35ccc9e6496f9a5613b4681496d95a613b427c8c4c88cf1ca4351846709da2cd24b5cbf509da2fa2496c6ed0c190b1e163854512592596b1e844892c714a4a5e848b1995257e968941e92b732dc33e8b3090131d146a446958d2a202456a49579ede254c3ff48098d2a20224aac68b0766587a4a9c09b04b65b424a7c39d27161a924a5c54d1bcd251e396889b206651ec3398b409283539483991b4927f45947054939a36241dc32f493780f6009216ac2d5167e19cc5974933a44a1b6a081c1030c451aeeabe86ba91df0e9c34293c291c3027c9ff4795892e514a2edc5a30bb6470c2e2464d8c9a1e546b848d99a0e4f24681446788ce0cc4404c33312bd20063a28b9a8fb733ac6828479190d0f461c383d11c091e56339867919851b46368879519e91e6eaaf8baa8f2b0e541cc8cb48da30e5c1cc8c868d9f3bdc3ca46a396de25ea34ec6851e811a5619a83311315193633a86731969188e7818a248c1b1c247c145c182ca46d22b2d0491a7913f61ec80a08973109488c44278e121c2c6794375937a0cd4581436d86da19dc33a867315e10db61b68b2d0cfa32ca1b6c6790cf62bda1b3c34906550b5633b867b1ae10b3ea90872e82e7358c6a485591a5d052620484e480bb5484396402b829200ac3b3817280570c7c0a4802b00ba0496085856280bb04940a4805d0576) (q (ReplayFast.packedGroup 6 0xb347cf956b16a50b364888947056a0774460800d0d0a1ca42df958b12aa10944778f4b0b6a192415d82cc92ab0ad4460800d128e24440ee85972b161a142a985bf01e6063c0dc816f11720bd2488c9470a3e16fc460800d0a2e143415a81dd0d0a2554ac58910930b55ac0994973837215da4aacf532dc9251e460800d0d0a0ad43948f2a889f109401240e7ab16039c22748c1a6d20ad243bc4090bf5217e9408ab481cf0584073818e900f1a1421196e487a30f541e840ff81fe5622400cf032a911d1e32483d90c81113e99c91e904b200921b8cbad22110bd61b8951285e326ac65d42c18cf6183215ac5bf0582594415a82c1001a07ec2df82f514b229cc4eb82432d52096422788010e261cb43a3889b10ce201c43b82f1058d20063848bb5144225d44008b9b157e19cc15f853b1e3d113e15a82f5001a29645398c010e8a0b0415a8b570e26113a17ac2c10e5207ec15a800d0d0a548442f87690eb60bd443bca73128d217e15a82c12a421cb444d884b03f60034342885f22ce094c8c3898111c243248f481ff040a055433185a108263c8c4cb86731a0e454c6a3485f83f60ad400682c12a421cb444d88670b7e29cc3a389d72d52096417882c7100f201c55c444f984628dc4c68c010ce614ec93142f5a2ce094c1f688e12192198c14e844520e90bc62a5851718c627c2160c2c10e5207ec15a800d0d0a16fc2fe861b213a1aa42d9969f14a22d8c07183db0dbe39dc17a905312aa283c5108a3714c219ec90442c1856a003416087752a421cb444c8803114221cc44d884b114a0ad400681fb05821ebc342844f05e2459c129918713020fb447092ed26e25b440aa93e31e1e1ab415186630dfe48cc20992752ae6305c4ed8b1f13a11d3e19b916685e327a4425952103f60ad40068685183228dc5ab8c01042e2c9434b916704a6461c19b866302aa0bc420993f8889f1ca415a800d058216fc32282f5a2ce0fb447082a90d5a1b7a160c1fb056a00342df82c105ea48c43ab885e85eb0ad4a90872d1136219c17a874f238e256217ac9852a421cb44508873113627a42278807166e283c10b82f490bf275c9a58faf008e569a160c2b5001a07ec16090d508261ebc53982b5001a26bc4f4872d11362294419884b1026201c5948ae71642283c77f8a1f162e217c53148078cf64922227c80128f62afa160d5210e5a226c4338833114221cc4c2844f114a204c40382c111822cda160c9e910660ad40fd82c115ce2c845078a1f2032277c53142c190ce0b049bd8b62900f5484396889b10ce20cc4508873100e113ea9082b503f6113c4fe897310ed27f65648ac1159e27f450f9019158a277eb5e8b16930b1ebc0fd4973a20e4dec4ac48c193de2a7cad08d5890ef19ec51b937b0d422f0c4c292971809201e55f95210e5a2294409889b10ce28849bd904312e607145cf444f969e2aac9bd8a1087db094c705437184b20ca215ac5bf056a594415a816d03f64a4c015861b0c0217f42df87650d9648c488892f716c65484521837114aa21da15ac1fb00560ad4377871322a244044ef8b8919ca4fc4a3142b5a7963e64396889b1066201c15a8d5d1a0629146a242b58e5a226c433844f03f60ad43a783470b42171215ac72d1136201c15a88c1106616fc33983ed1a0e351c522d3e724510ad6227876505a24edc15a8a18935f1bb43758713157e2e8c4ba8b5b0cf6150430649478e8e27a449648c18d4240cca3589c52c0a33b23a3c7470e9a251a227c5bf16b2113a0fec3b303f9201e0fd8ce500550d1e12991672562477488440e381c61504a5442b58d5621c20fdc5bf068e23042df8807040a0d1c0fd82b5001a32b45bb89b317b207141999697066e2caa15ac5bf068e0ad43a789af16ee567c66049af856a1d3c80e85bf100e0d1c5768cba856b16fc0fd8a570b7e0d1c3368cc10b7e00ac403834714ba2ddc5808713056a1cb465d88a1042e21cc17a48078b7e0d1c40388c18c362972403c5bf068e07ec460880712f25be452b48c18b7e50a4a458a751259201e7cc85bf100e1e841a386a1118200ac1b687651489201e1a388071f3226ba403c74f203a201a4d7d521068e07ec65696f9268a32221a3c3470c26186c52989ae94b3094c24786b51c152956886837094a700ac7cc83470c365ba41ed8a52868f07ec1a3800d0cf2407452a8a5915b22bb62d9876695b3306419989ee94b319e452bd48b125929560fd83470cf2522c539892c868f07ec1a38f990cf2295c376872d1136219c2e5839d1a0e11e46764347868e295452c8b4b0055296633c901d2a422d246bc4a578cf24cb458a871327e1295601582b52a422cd24d5cd59148233f215ac6a905690d1e2278679143214cc3d0901d125a2cdc19a89ee85ef0c7cb5441fb83f60bdc0b686130c02186430d8a591472293c52a42f7868e00344d58a5703f61a1c10281ff0d421ca45ec8b77136629746628b010e260ccc15f92630f3a40747918fd5255a083c65d85a10d2e188c17b914694af26ac1a381fb001a1a1c8de876316ee29746518c890e261cb444d88a110661f8c4398a1f186a291465d8ad928fa3be250fc39914ad26ae1a381fb12f21a84b7c8b771366557c29d8ca2868f0d1c4d581fb16ee1c4c79185a10b4a1d9c6604347868e2c024d5cf99068e0db40fd86a11183) (ReplayFast.packedGroup 6 0x11fe362847e97871f343d68bbfa10213042b64bb3986e14949344ba786fe435a5ccc16b1c652a961a2831315492ad6189939115692e5ebbf8b30971f00ac0064b858a261cfa59cc75f1e212c5633b955295a3435c023820311b52b360938de895270c8cb144a338e36190a516c3232511277609382e693230c8c7cb48d38e362a4a38ac5ab0c5a1c6ca7490911f950bb662887150c0631bc6348c7518f6168c17648858c624cea3b5c62113211c9e2dc96068daf28146088a2d056e2b3233ac72d0e1e31ba003c00700a5196e05680568b8302eca104439816a072c241847d039a0ccc33a843905623cba1dbc7550cb50a66469956683d3101c948411f86625222046c08d272203b6460800c811b3eec1298026805f009c0fa8763005e46cca7d8a2513b900be3ac811f0c7218cc01380ed2dfe1d8c0178085011a2b8c37086c71a3a5d82046c0ed0f7a5bfc0fa808c823f1d640fa939f1b6e4eb47c2851f023d06fe6f585271b8d047e35587632d72047c09d92e52d36135c26e870482771aac7c381e906ce06e42cb411f95a2404c972908b110a04ec0df4107822a24b2076c1f513b900be01381f50d1600bc9a58019003a0edc01f844b08a641c43ab86e10fb202365ae831f1c1a3f8c2e0402783ea0a64013868b12224d2c017ce070c7216b49d64027970a0b8c076934b007e010cb548027031a0cac0468363062a46d2013c0ed0532041c5c282e32d52582c9a5803f008600e40238027003a006436b85330aa206049b4960b02be0554b54864b0c7a18cc2fe811f062a0fbc288814b0ae20f5c7b284e309b6028438280c50b420ab40178b8f246e20243068c2506622d0a017cd7515e654844ad872d2066226c4508b3922ae20cc42587e30916454c2958459005e09c471f8cef1df22a0a017d327005e4b5a08fc63d02be055431985fd09364e4408f872702961c1427385a10ed62bcc6ba85652a421cc444d884b12b6547459c9157281e14aa3b5c76b02e6256c58a476b92b62c542e2880919be1daa36bc1550d02011c00e917b2ea61b5ca78863d0ada070431985fd18fe05149c88571146616845cb8d752a4232045cc85658aca34825cccf7d1dda3bc421a8ca4972f31fc5c79237101205cc66f85c50ed7183443295570ed52e3ea90895b1e451b5e1eb81d8820f03b49a58039008e007414c81f5020e1d8c9d684112d721a042849738820f0b8c34080ed2696010c01f8039008e007414c86d7171e041c3d084110db61444bb04b8f828a104236bc0ed2c6e4d2a076c68929be0a6431c82e321ae07d41de82e3053218e434481f521ae4a9c1d583270dae1aac07687570dca0b7c91780fd031903b631c90d701da4a9a36bc6db0eae03b214ccfad0dae0b8c5c7815d05321e843224b8f8dae0b8c3408b8f12224d2a5c7cfad02b91b5e7d6815d0a9a1b5a5c5c4d71ebd0a6614c8b858a9a1d8c93e86d7a6960774ba9429985323eb434581f5275a2444704934a853307d49d686d70d5a0a6436f46d783ea4eb436b87571f5a05749a597530eca3e2c36f86ab03b11b5e7d682e31f6e1a0436b90d7170a4354b7f8b87a5aa1b6a5c2c6810cba1b6a5c0c4f12809193e2d28f170c9e213443486c524012dfe1da85ad1c0e4fa43478e0521d60264403844b007e4c725bec0f503ba43da270c0f52cfd0c0628a830082a71d8c0a944d989b213847aa473f8e3a1cfa1efc5e924490896922822507bd2dee22b843511512de604d8b78958b2dec15f82b715892dee58382b317c92de604a82dc84fb09f416c4af795ee49fc5f84b759282165c3fe8adc96df027c83c4b6d871e10a25b5c329053a382a532c7090e1629925b3c0c305b92d6e2a58ff895a739dc5694b278d1e3c6257bc2bf25952bbe577847508ee2c9a577caef15ed0f862b1822707c2278208ec2e70086080c08e92be952718b439d4a05940a0acc7d84a05940a0ae45494b5997922d4e2d78c328953296c2548a6c8b5f267457282b32ce5082655582e6823b1c0c2d7811c840308041048024823b1c9408e80248fdb1fb4b964b4f84e6004a5a5cfe30db215da4facb3f13ea59cc6614b49ac7a4644b724b358d063e6a596c94724312cae31d831c964b41748c885d495e71d1469e4aed83e60f7a567c3a708952b2635b8e111d7d2b1e01583db04d10b36ab582cc9583104c51f4ab9955218146bf4ab5868a2a9655287232ced2aae38f875d28821cf4093971494eb3ed4531c523005529863ae863d0e75295e1c7842e94ab1a1404c84232471294eaca84a694a345e48d543c9a1b60f2425d4a07998e0e7468446cf940e5612207c6cf1abe103c63b44498a9e11220b4c169209525ee89491e88acf1a044bd40e59a7e03944f7445183fe11442b34a45874e12e42128f9c90bf19cc2a1885e9423093c19449fda9e252541d4870315fd27c634391e3228d277e8f190d4935f1b1c9db46c18136027436044518a9e12e41d6842504ee11424aad70b2af50b3628a94f101ea3e7c56341f9856a255403e82cd0aa6230400681f9084610944ef82cb135d277e0fc8425084601f42a992a9049a26be0ff80fd2d4926ae30186bd8b661af24aac2cd1182003434282b50b7e244438b816f0d5a382a073c55301cd251e34283ad278524462a98079278123be2a9807927790b3615a82cd0526251a166c947056a)))) (q (q (ReplayFast.packedGroup 6 0x3a342198437087a3a2c744941320c649746df406f8242392202dc8290262125a000ce8f0002016c745838700de386405e8e8305160a147498e81253201d4838406f9d1e000402d8e8b00de374c0608e8305160a147498e810cba3daa037c05b1d16116409880a300de5b543c5406f826243b202dc4590262016c41488270f0a206440e878f00de3a0c05e80c1147a3862037c13105120a2c1428e871d263a040378e19086e07d41f38e89083e011c0a18dd3017e0e8c51d8e6287cf106c29383271cb10e8e04c837f080e00941f38f630be251fa0a1d0ff21cd01be09880b91ba601bc88b8e9080df3a4c09885fd083e3a24016843506f2401c32883a280b704c4051847d086e10d470c8e89017a3a0c145806e80033a3c22c80011c3202e405e80bb1d06002c6e98e630262028c02ac049105220943c2808b0006014a005c1310146120c6a7972b0d863a4c74885e92e69000674784590262028c02f80011c92012c0d483fa8003017c74784590262028c04c80970002398c05f90af1ba63a0c024802900b63c1c0d38e591d0e002c02a92db0f1610f44178e891a9e01beb958e93083e3a42005cdd300523a0c09880a321fe43b43c1878b0f1e20bc0378d4f0015016e014813101461e04412805508fa353c87f800b887a3a4c20f8e888003017c74784590262025c0a184c10ef2205404580490002002c6e980c11d06016c745843714d6107412e825f0c964594740405b8092374c02d8f528ef304c40518781104a11f421e84371d123a2c7a984072c96374a0a1ce8f033e017c22c81310146050c1fdc81b104a23d423e4143838204c40248dd300b623dc47c84d50b2d04c604c83ef02623a341fe83f107f6374c7448e91018202e405f837f083e3a0c70c8e6307ca3a4c36485830516050c747819f1ebe1de426d804b1c91050e0988e8d07fa374c0608e8307f63a441f88e89083e3a4c145845b07de02641bf83e5098202fc73185830172386402f80a3012a44fc724804b0336050c86583f3978e3902098c3ef013204c474883ff07e6374c74480c1017202fc1bf9063270e3a0c70c8e6307ce13542668e8f0d9a15fc0cf8e4900961de414591371d251de622c805f01461de447ac433086e15c4745413187de0264098841f07be17a474484d5099e28e48d88e491d1e030405c80bf1d1636e470e804b1d0638647318bcf0f1a20540459007050a192c8548e808263026474981311d12448c47a9062828705c47f395ca826304c4747845b01460fd46e980c1017202fc7418e191cc61b2421e8bcf0afe335a098c45b07de028c9c3968d1d123a2c1fa8065086a374c0a180c1017204c47318e831c3239245e7828b0096066c8014bcfa63204f47204bc782ce05ac570c7ff1cb12a56826825d04be41c47404a3da1da374a037c06f04be0c9c7404a3ba632390251ccdd307ea448c7444a23904a1f240578583039a0afc9a8492f8eba4a2a477d46726f5208615b94d68e770c84807802a8bd71c7c18b873b253e3ee22cac3fd25b512062a4967e887719dc8db91d11e3d0f362a881012bed0da631c8e091576435a196d373219e198a164c161027e536214fc24b0501058e0b180a102ca0cb20ebc69311de464a0eac3ed22ce0aacb1041a5804e3eea095c47715f502a63b18595034a02a47dc802b16ea3e9a054c1a5025602a463d41a58bd6165c0eb81d50da60a7c91d841106fe1d8c81e9415034907563b185950eb2165c372863303a9075e3b185950eb2165c0eb82e70ffa1d8c3728633144a0cbcb54846b100906960238207079904ae3b19415207a165c1f782c924460fbc1e2812b03490b261f78763282a40f42cb92230416208431581d588d6075440241a587de10ec1e282c8815302a454a802a81531d8c2ca875906d21b942a6903d0b2e24bc05487ed06525b44197945713ae3c3c17385cd2b6902a63b1903d03ea0a9412181a30bfa02a4a0a85970d2e075412d82070ac61d243288cc11a56069468143698b2e40f43b185950a9a1704a0a86c30af21b4c9b281d70056488c88a92e504ba081c1e28b6b022a0c547198ded1dc2032c01484590901075e9b286d30b2e40f43b19415152a28e2054c763207a50542cb80a90da64d945118a3b03ae2b841b48edc94771b4c51cd115040e28e41bf96da9473417c2084a238da61ca40159115040e0aa435786ab0c06003418a8edc81531d8c2ca87290eb2165c37280a907de00ac21d85cd07be4afc497c1d5001910ee1f785e90c8902a63b18595207a1d6437285fd282a10ec51280a914ba2a5c53790a3150102a605485eba0be165a054c7630b2a153481e87590dca068c2cb85c10d8615e405480b10bd6165c81e87630b2a15342e085790d8602a4058892e815337846dd8df70152375a21dc7630b2a153481e87590dca068c2fe85970b82505436185790056488c398889b114220cc3f1843b1446378411f8dbb1bee02a60548287009a017c22c8483104a3c1c40d8dc903524f8c6e04a238b2e1d8c2ca854d207a170436185790162288c2f5c2351c5217ac75c4a238b2e40f43b185950a9a170405886c30af224be74a8e1f0bd711645e3443baab628e451d892f147a288c9ec843b264d068e2f581a2978f120c41484978f0a43b2095c2c907be4d04926871d092e04ac2724bc58e06037211dd5c50475) (q (ReplayFast.packedGroup 6 0x44f48068e1882b3066c05c8e8d02ce43643e5878f21ba38640c18bc31cb104e608280b90382033e0278150817300541f7800109ce144409c813d024e398c6e98e490092100c2048e891d225a643c487850eee062c74781591cb201840678e8329de1b3405c889f1c323a1c01e81c3220a3a4a0c5d6990f1620bc3c387cf016a15fc22c88fb1152056e0b3814282b311a40dc856e819f5a643c187810f5200b40cd8049016a00046cd8d9d00c203348408fef0e32033c045881b1d1e116c22b8e931d16441489c83871d0e0bac0ac876f03da5e020acc37b06fa1bf2067d6990f021ea47f7878b105e1e1c3e7802d033600046cd8d9d050602440678e87087215fc74784692cf1033e0008339051e59540b3816b1c3209d47e74037888e056200ac0370836033c0ad83f50029056e0ad8e890287000421987fb087a386200ac037024e392400a851318a2056c74484c1039a03ec01b84c1027a374c0ad8e89005a02b40298783102e1e0406784e728ba037c1d08489094a20c441e8f531d16050c72c838d0982139c74795f523aa4e3c38691371eba577a0a1c8150f523fbc22e87192be9033e01b813d1ba600540ad8e8902ce033c88e8e18819f050c0b381c10002060c0c58e59019e01840cc8c79027a02d40008dd3009200b4b4c81c90f021e1c1a987cf039611cc40d811185060ac416e8e82819f1efc8d64015806e056c74480fb0a4a04e409e8e631ba6005436183f5005a02b4029878b105e133c4538e8e802b056c744803701f604f46e9802d0272398c05681271c92149426084e728ba037c1fa80530f021e0c3d488170222225c00a80cf054a16fc97783a50866129441c88a31e16103a1fac03702b6050c74442a58c92118c748403781f600dc9908e8c806f00dc2b680370e523a340ad8e8900021304926876107e20fd46e996990f021e1c3d4884509fe160c26f8e631c9206cc84081eb02fa396201bc72900023a3c24a82a5006e374a152ce8f1d1a15ec7468e8f0982056c744802d07ee125c73184ff0242210c72487a90549125e2be91ff23cd1256746815b1d1212546e983f7071912560ad8e890246392426183f118a111fe3448637286a1ce43ae846d11a6416220dc1391cc5056e02280fb1fae106c72c8465018e0344724815b0b562e84a3f871b186e12520adc1a106fe46c41f495bb1d16130474790810a4e1eac3db815a88cb0114a328fd6883703ec0228fd701a65192205c03b02a10fee26084c307ca11a474743f5800200da1c1c1231ba50a9684082858ffa396212fc1211cc5096e2348f4683f7112c8598ffe839b0de47a98e8a82870fd4098c13d1ba502f609a8e62817310f43c8881f10522254849825d04be3a4c74081f520e20a9412d8e8b0c965d6a02dc45b08b23a4cae88e8e801701240cf857f08b2018c14291211ffa2c3c3e78785039a0afc32d40038b0641fc8f340018262028c000805b1d1a02e46e981431c3202f405d8e831cc6160c0058e8903f60fec001838323ce3a1c3c38355033a59321fdc45b08ae3a4c74584d709ba110c962438383f6050c70c800b1d12010402d8e8d0172374c05d8e630b0602f474180010262028c00191e72da61e2c36186c90d9a20bc7498e9108fa43c421983830bc1000e00280031d2607ec260800b1d12050c70c80bb1cc602f405c8dd3000204c405184df083e3924a77819b1fb9000e002800303f613040a18e190176398c05e8e8300020a2c99284df1c910e8e024819d17b6288a0fdd46f0001002e02d8e8d0172374c0a18e190176398c2c180bd1d06000409883912d321e1c3c587cf105e353c5bd8e931d160e1c005808f0d360d4c1aa8e8725da4d647a991250bd210420a1c1431d120e8c04c8001012e07ec731922b1d0602e46e9805b1d1a04c4876904d0f021e2c12e825f102a20bc7408efb22ca3a4c325865d200e3a2a0a1c3a30132000404b81fb1cc648ac74180b91ba6016c746813121da41343c5825d04be20bc7408efb008e4d2c8b28e930ba219740a183f388ae3a2a1d1c43307f600020fdc0b91ba600a4000813123ce1e0c3c783f31d120e8c0fd43f38172374c014813123ce1e0c3c78095087a437498c83f28173025405c80bf1c32398c205816702e205ac5708e40881702e470c840b1d1210f402d8e8d017e398c2c18131014643743c987970f9e20bc23e808f21b1102e0608e83000204c404c837f080e56ec1f28b8b09ae3a4489b86cd0dbe31e21fdc4371d1610f4b2b8e88874710cc21b8377acae3a2a0fdc0a3012a4c641f9806c80b700040988099270e133c74483a31d22016c70c80b9017a374ca778e8322921b343c4837710ea3a2cb1e85d70c4e18a408a816d03f207ec55380710349016e04c800107463a449c38e89099e04c4051843d07f63a0c0608dd300b6106c749840b2c7a3a2cbb2962e8837116c23f440b9d1210f403380010262028c89b840b1d16115c23e85792a15102e232968b0d3a542a1fdc00100ce02641d18e91099e04c415686cd07f6102c91e80c487f7474c4598c790bea1b7a1d1c4cf081217b48e940018132025404b8e8f08b200042bf857b1cc63a3405f914f0186374c70c8e830746050c20483e70bda0faa1f3c40909a61334ac841438262028c74881430d9a47ca1d1c001012a025c04c8e8f0afe398c8a78e190af6) (ReplayFast.packedGroup 6 0x12da01bc0450002426200ac37f00163a3401480030af2000406380d101a6392472c804b00c2068400a8e190ff600dc1fd810d0f6620bc02a803b1ba5015601480010ff6002c74680030af202c41fe806c806f110c745845700020fbc20384051ba63a44058806d105220943c2881b00ae0a0c01b93da802b034472480d31cb20684030804b06fe002c74680030af2000402a83ef080e10146e98e91014a43b400a878102d61ea4731927921023a3c26081b308d244e40508e930506443a02ac0d11c92034c72c81a1018e002c74680030af20fec08687ad1ec21f343c390831cc604d46e983fd21d9002e001800b00aa01bc744804509660dfc2328fd72baa152c347909b2d6a16ac5d0406f80aa04f46e9803d08b2115c747968d1d15002e001800100521fec2a58fcf027a374c806827700de09fc7418e811d1e164c05b84591cc600f40058e8907fe12cc10e8e9080df161c2c5827e80ab147c001403d8052000c2bc81432d3241bc4544029800615e40b380291c3206240c18e631cb2066402a8e89016a072c3e687852d32374c01e813d1d1900f600180291c32000401e806f01064cd402a8e890312398c0c18e59033215e40b380b503961f343c296991ba61f4441787c909ce0fc42cb80890ae211f421a8e8a8113116c22b8e931d163d3473c94131d0e3a0432587e680df015474480291c32062473181831cb20664001857902ce02d40e587cd0f0a5a646e987d1105e1f2421987af00de3a342cb821507e211f422d8e931e9a39e47438e810fce192c7b5406f80aa3a240148e190312398c0c18e590332000c2bc8167016a072c3e687852d3204c202ac00100aa5c846e94055805238640c48e63030639640cc80030af2059c05a81cb0fa220bc3e687850a9a000402780550cb6111ca6f91a500da0b7ca778405281901b6219844307e611f202ac3ff07fa3a4474684b3043900a600181670af20224744808b1ba600a4731805507de0ff41bf8e8d2b6637fa02ac0a521da01543c38e8f0f9e5182014c08b01123a240228167000605f472c806f011e374c01480a50f1a1e048fe806d21da3a2c21983ef07fa0e0474691cd1ea5023e3cc8156802b00a405283ff002a43b421984370f163a2c41792cf246a115474986c50905022e05e800301123a24000813d0382165c203913f0815022604480a5014e02f46e9408981123a3409e8167223a374a044c0891c92022c1c18e59000615e41fb90ed0f0e1f3c841825e811705f473180891c9200c40b380030af20004045843300da1e4c3e781cb033e06747478e8708d25b14b80408b82fa398c0188167000615e4000843d00da1e343c988150f9e072c047819f033a3a3c74384690ae241ec8828e8b253a5d62044c0890982130c7478469000600c40b38579087a01b43c987cf11f642c4731408982ce02243c990dc8113059c00185791ec21f3c84088fb1cb205f47314015a1da029488d400381723a3404585831cc60484724801502523a2404580b91d1a160c731808900063a3c234811109823d1a044c3ef0122022422d845708de11cc02d8e931d163a0c20284071d2253bc6e991170f121ddc54a82c3216a3862045c0031d1e04a474480b9002a000404581211c9204e422d84571d263a2c202840708023a4402d8e8329de1b3454488b70d5a05b4545413980063a3c04581390982096a09cc08b0223000c74781b302523a24022801500020dfc20384691ba602c405082832bca3964069817d274e0954012408b82523a2400a84071cc6000c74781291d1202e4746801507de374c079808b1c3201540a881bd178d022e05a80011f9e1fec21984431d16019422b847d1052209c3c2881d23ce015c004841d201a09dc94e8e83220a0e8c7434055816a00a487687830f1e01b48fe843306ed000e0948e8901723a3400a83ef0af61164001816700aa39240918dd30162022c731819f274243943e687d10f0a20bc876847d080a386421982df29dd022e03780558006059c05c8e8d02523a2400a83ef0352130c0888dd300aa1ea4045810d1cc6001442a411182523a242038014800702e474681291d1200540018e6302423924045815900ab130c1f78055080a3a42045c7a924f20a1202ac0b108b215ec3c088251086015c241862109fd000e05c81291d12005400181c1080e0542001c19f016a116405c8e8d0af604a4744801507de00040918dd300920154453847d0d8610cc8428e1900be00a487680030f020d4c088808a80ab067c05a8829105601543c287cf21da015c34d8e19055e070a094c0b91d1a00541f781391d1e15ec22c81c91cc604a472481231ba65a6442c878b02ce20bc0a188a8825311642bd84c3025202d442b885b10561f4423e815b11f5072614281391d1e02e474681211c9249e47b087872d32056609a8dd2827304e473181350272398c0908e491ba65a643c087a90ffa2efc72c413982723d94724413982b204e472c818b81a64e6209cc1590286005409c8dd301723a342c180b507de03ec0c584c121021ecc4178847081a0f6c24284ff1d221b0c542418b82b2062c05c8e8d0b06420c70c80b5260a11a489d8e8706aa070e8068e82831705640a180150272374c05c8e8d0b0602d41f787cb0fa21e3c417847d090a116c22b86c3081a3a4c7458e910d9a3a0c3dc925704ba))) (q (ReplayFast.packedGroup 6 0x66631586bc832b18c4674871483175b0c67641898cde496a0c1c72d113622843f8877d02fb221c17c913482e30c645a3833c82d70eac948415b85960a7a0acc15d004e0da20abce451d763a5c6fc8e3d1dd239fc0b8904e82a7086c5934143863e00020a0d375014904ee31c922c82731d8453194f882530e6496041138b4a2102088c5ad2be5040e1dc8982819f0ee406740f98c764812067c62f21ad031e55a88c0817b18dc8f54029822203e401480c70b2e18ac089850d017a0faa063c0cf022600a407c8111018e0f7a05ec09f013200ac9714029840e04e408981030a2e02f4344918d2a6600a43b1812925a2050488a86e4820704e428b80bd0a4200a428681130d1204ec37f85d5028200346508cdf29fe0e44273815d040e1a54a7981028283044c015413b8d1204ec05e81390a2e044c8c687048277044c01586890b5600a43b182070dca1d6c5e6876c827303e40888596826339845cc8e70822703e4088859c8207469c68440f9840e00a409881030d121d8c5a580f90c56044c36086e08227044c37040f9820604c45a580f8826304e4081946f220a1d8c088901e820704c448b8102826300a409d81410ad615a4344876320b217343ec813116d505062b4802902761d8c34488050dc104ee390949d0b5618ac05e868907b60f1c9369563095d04e601586890c7236da098d2bf0aed04a63b186890db502f60888f1d017a520c191847e817b1dc40888f1d0a9600a43448763073e081c80680bd0dc904460148129026218e4088854b02ba081c05e4111822204c434485d10ec652dc2c8858901521b84014854d0a9218e409481390b82488c10386d9085a0c540068cc718f6342445a83fd1c6d04e608881310d1218ac2e88763296e16442c480a90dc24904014854d0b8204a4103912d0db210b409c800d2dbe0b9a09ccdb9198d044608881318ec61a2409890570dca16442c6820706d63e2a098c6890ec6380c344876301521b6a094c6890c6e1d8ca1a81291c0602a2094c59129d9044631c802a80531d8c5ad8028821b2924aad8c3315ca26745e480690566363c2d740cf8d12507a014c0cf144a1d8c73380290b5a444c1f54103944a00aa07cc689273d033e07c8029019e18e47a940f9819e16b434485d5246a36da067c5ad0d1200a486a91850d561b4c86385d48163473c6f1402980521a2401586391b6e2894284813a805302c431c80290a1a15c40549184818f14342cb40b18b5a4afc34494df0ec61d9c2ea8abb005e03e419592ed23ee1b92014c2030b5a082c46692bf00561a24a6f87630eb61d9c04285490ad6161c4a08589236a054c4f68bbd016203e47bb87051c160d442fe80c70e1a090c2688103009e29cc0148bcb17d213e471b40298e0e1cb444d88a1113a1fc43f180290cfa560c548402980522afa063c68929be18e401585ad257e15ac8da80b1230a1b4c3b1875b0c562bb42e88767010a15240678d7f018e04345a18d0913f22aa463d839500d20acc713410d95aa2d545e48be7131628d41ca859e818f16b43b18bbd018e382a081c0c7065103e601586890ec61d6ca6f85ad0ece15242ea8f7702ca3f8c37240c7819e031c66340cf8c6e142a063c68929be16b43b1875b0ece2bec2a48c8914ba0964105802f257e23340158c3516ee32ec5ec943d208a547a05ec68b0ba218acad3803f12bd02e66128d63038a27e205ac5c303fe040a058d3332c4902b60e380b706bd029e0b6921480ff0ebc1df868f0a9e145c07c8b1b1292114c03f94030891029610b800081231c7caa7408fa04e2a5a045c31f2046493a044d6510e6101be85f82a280db1d74926405ba5ca2daa02bc077050101566f782351d65014e0ff820505ce03a438f834280974dd40004049ae224c52022c16d2bc100f6af78aca80770f6c08e4015802a0f4c7964037863e00da00ac407002a00e401bc021003e58b200ac511002900a6507921b166d005618a8117093200a427283d721ae008400f83db007200dc344919d20b21d8c17280151dd500de10383db21ae1adc24c801f240a0b9468b80371afe384418f82d913722b2475e8eb71c861284682860b14d900de18f800c8053050486b83db240a1bfc17e84dd25e21754b5985970eb21a441728035032a536c18f800d04fa35fc4dc8ac909521f6c30589f4802b06e45e28024801701241fb80ad0f760052004c631125d000600082e680073cec1e74001800200a400580091d12000c72480d10286048c6e9803b007a386422c84571f9e3a3c745812109be0e1cb0386ba800703a408280371cb20684022804b1ba6398c0048e890052000c2bc8001028602d40298e19006205ac87c40539f9e1fec2a581fb070e22b2025c00b019d01160048e890052000c000804b1d1e163c0a181351ba600ec0228e18809700dc72c800b1d1a49e47b0878702b20024b4c8e88808b3f3c78d87fa806f002474480371d1e011409a8dd308b200f2022c0370016165c00140378052062a00ac02d23cd002600480371ba500260048e19002a23d401dc00b1d1a0ff4876878b105e1e1c3e780a50052000c2bc847d08b2116c22b8e8f1d263a2c9cc8a951cb23a0c841805b1cc500260058e8d005200047e787fb088610cc7458457006e374c05883fd00aa20a44138785103a014c02b8009201a09dc20e94ef083e) (q (ReplayFast.packedGroup 6 0x28bc52042999182517433d825d154e186c0fc892d06623c246048a4117ad01e62a986852dca114c03c844e81c7059c15a8115066a19ec496945d1f320cd433d82b5022a24b42a0853b01c617cc39640e39136229440980e317ee09461bd90428403080415a8679022a094414c833516650a6610089e50cf20ad429f8a73020d09461008961056a045433c8547020e232c52095fd0d4508065988a971aa6304c4f581c50566410cad1892081d74764936824d076203ac100424d81ca07fc19f40e581f6141c8ca80dd09224344072837f0791092e4ec80dd25d61412072c01d008e2af206ec4912c5612444248f9f22020ea406e8f992052152425a80e5049a092c12897171eb5094628183f4849b045c012424b8a060f6c12580dd0d0e0ea48808f4907e215c41eb824d0d7e197a125d1010752037481480e5096a12444248503004a045c1fa83a90922212488080dd2052039401281170a923e647cf85032e2e4b3c129868721d225fc3f695d11e91039634385bb04a20fc206ec0dd07520ee424888491f3e4404afe832903ea09cc12583f307b639f407287570e1a1c747cc800d1afe27241eb8405053238446ba96650bb50fd6203814a87e70e9401240dd8a06101c06e81b1037651b40a840dd880e0ea40ff849110923e7c281910121f639f48a08025022e5ac40a580dd0b824ddc193926e80a3014431f88d487e319848fd866487a353bc3048a4a879f284417143c78b46181416043bf9a7634ba1d2c1f528123dd20f2c1e521c50e16884832a83cb11a489286351e9d071e7a9844a82eb1a9437b82c2814b0c8405240e5803e00642de93d4814b1d843a080a50c7a00aa052c1750ec21d04015863b038e0394811924d014a2a5c910886d10723e641d240a5870a3ed49ba80e503ca02945d141e58ec21d04015863b070a3ed49ba80e503ca1d841c28fb5038e0394811924d244221b40a08839172a47147cc8b88874b29e454691c514dd07965d580a5152d071e0e380e520461d843a085fd077e00ac7cc83a50c76168c0f28c1b1a0e1ba42e243bf874a16fc7d68b5c874b1d843a0802b0c7635ca0f2c1751ac1071e0728761070a49347da8b9326ea0294553417585ce05d40f38fe1074a071c839935a81cb0b9c072838501f633f2072c761070a49346928761070a1d042fe9023005618f431d80e503c90e963b082e700861d04015863d070a493494180e905b605d487895cc86030e74aaa82c283cb00ac2448d7d1ad2356433981e510da20e41618b8d197507962e592ff073a35e49498cba81cb13a429e91c5106e20c4419886b1f1e21746be8d690ce6172c97f85c5073a35e43798cbb2a7e55b4072417583ce165a094c129106d01fe0f29286808b0ebc4b78045074a34ac0228175001a4e4403f816d12d64cc44e84045808a1d220bac0450e920efc0158ce500fe03b4b0c80df1a56334c64b8a5309163442022c045079e13e46288175078e0efc0148aad00fe05b43838207156e0b6c233830113a2325c97d967285b72bd4941829d05b50f3e6698045877e00a41e38aad02ea01fc2768b1d008a13b44e28335040e15721e3c96f079e0efc54d83c70cd61d0c38884ed02ea0f444c943cf879e334a1e8c02b00fe05b45dd833320650f3e1df84f9153631421e3c3bf005225b454d83bf005255bc0ba807f155a0f1c27689c1040e2c1c19a8044878f00a44e78c9300521c1c1038aa7162659cc1568af515ed05d60ba83bf97220ebe07d8f99256e0032180d0330e222c5a0bac4e7043903be2df898505e501fe03f80a7a7224da4006407f858e01fc07784e702ea1c4427983af0602029c1c880fb26a50c06495830113310ebe279853b074a24ac629830181f60c021d2c16d0e224f2a0bac07f01de1d340b683a50b4a274429d85e71e4501fe273807f074605d44e389cb0a72246424f41758746151c29d8c8b1232342a03fc07f01de139c27684f3077e151c29d83af095a282c63e8ce527d200a446b817519b229f466e43af875e30a449a8c9a877f0efc4ca89d5126a26da1dfc539077e12b450589a119ca4fa401488d702ea26f453e89c0877f0ebc4c7893520550ebe48c8a1480ff03bc49583a509da13cc1d7853b13ce01fc4df43af98a62a6c69c43a5939a14ec68643a393a2151466940ef93d22a84a2e83a328ba55acb9f94f11a6603bc1c880a729550e8e29f853509f613c4628956b19150e865258c79056e4a8a1cfd6a90fb10e5639d968687071dec77c4381aa9635521becf6914662ce21bdc3310cf61fc4b65924886ef058485f868506524054330436b8d120da60ac953082d305a48d143558cf22d321a5c1150e590cf6477952280a70c5c029431989f236ba024d49d0806012208ec561023908769c8821c85fb14e460642eb8e222e02165c54b14a90b0e2a184a6856315444e9421586620852152c2e903f10a7e29b912a851f14dc9e842858aa21382008c6b3002109fe0b6834a84eb13e48a5425f8e1629fa12dc2ab135909563ab8870846b13b4489421d8a9a12aa10dd3910995085633b91708413082c4d241fb8ec625c20e6c5b907a1072e2a1894e8393147401541c78a4259020e1c9ab08c506a61038c68832b4e440fc40498d120654a4e8715076201220d0c76307da1ab44d6419f862e08220ced0d50d5216cc7c68fa50bf1) (ReplayFast.packedGroup 6 0x3a9471d827722c909ae492800904960d4c0068409123e0184032806308361bb437b834b1136212c48e8f05005209aca2e86970a5e194c338820711b9106e204891f00ca018c32b8697123a09ae004824b06a6003439185ab0c565cbc2fd8c4704d61f6436f440980ca018c2d38655123a19c41b5c20711cd09ae004816d00ca018c7b5906d1d49092e4798009018e2474125826b1249092e468802904960dac202c00900c2243448a8b1f120d0dae00480292416247c48a8f0d07b623f2135c8f30012092c135834b24c21cbc3968607123e00240b685fd118200ac4648ad10206231c27688c484d70024388870f123e23cc01583db120d092e479824b06d6249444d884b0eca09ac8e5942d2c720c4cb0c934b073e3ebc13c87fd268d09ae004806100ca2304484915304d50dae49280090416080c103802b0e52017c03187650d1245ec1b584c70c724b341fb816d2e4e38921fbc0290b5a04447038554849723cc1fb80091182247410388e711361fc433b824b11a10fde55a88f284d73e64481424b80be018c135417ba5fe46bc8b1400987ee23cc0bd88e711a2106c159833300be018c13387f70f8a45842048929080a0c8c12589250012050448f424b80be23a447680291ed2002412588ea880b0acc494832302f60fdc36182d9083636846d184050a762432204c41b066605ec494840907ee018402f80630e3e107436182b9042a0b643fa881106b20cdc18b93e51cb5107620d83331252102402f8063083a2a9c15982670fee1f1478988be883b24a438f841b0666017c0318317237251046ec891f0bfa107433d85a32af2171220ec05f00c6232415982670fe61fd43f08811047a586c1ac441b8812230a125c91f0bfa168c921417b925210241fb806100ca017c48688c311e614ec199824b120a454c42987c702f6037c7d3424b9252106c48a875f0812230c1fb88f306662434030806500be15241258907091a1f040e092868837102446183f708360ccc479441b92520fdc030806500be243447981c50f82122c4c8890488171c249da44058662017c031840488133eb449444058cee4dfa200c2b311a1064e07e819287ff081c48e43fba17e08ca0e4c1c901490dc6958868704a60dc21fbc92907eb298c05243f393ba5c521ddc3bb1afe0fd438f81ff2ab2010c18b83f287eb0fd41dd8d7f2ab2010c38f820d269643347ba940b1f5a3c3a1fac3bb1afe5564021871f062e080c1f9d2f9061e0346068834287774e4408a83bb0e5a09a4a1543bb87e60eec44d87f107ea2a7c4f78b37056624821fac8a510260fd41f983bb0e5235a454f89ef166e32ec8219523038a0cdc6ac8ff72e362a6c014864719d10fd655a83f312b204544f78b370cf624b429d8d3e87e74e441038115156a35a456c89ef256e57f44c08cfd127635e21e4c981256d0eee55a8c1887731a3c7048f2a867f00ac14cca452c0d02362df88c1056a03b40fc80e3067e0ee414c867901120ad407181f907762b7c1cb92c31646023457743bb8532022407195c887730dec833964721a25854129868722ce461c80a866286f71c0c2498afe867f07e419f8cad03f20cfc67680e32b26517407680890b7e19e46a8831906f62b7a18cc61906310dee2da877518b10cfe071833f06f6290430d861914950dee07181f9186a0cfc27b8619161a0e6439886f71136219c2e3433f83f203b415a88c101120dec19f861907710cfe07180ed011216fc2da8adb067e1dd461e43b98cf213ec1cb87311136219c16240e38112038c1dc8b2881c70ad407680e303f227f41e482b501c607e404483f30aa20eec080953a87770eeca7843f382aa2c7c59043c985e20ee40448b168773038c07681f913fa0ad2071c2f101c60a6430d83c9073a0ee41f942398e2208e4276917e87e7517404484192c6228021e4c08907722c2a1d4c3a901d9038e17880e2877303b415a83a9918207521bdc1d515d1038e0fc80ed056a230404491510e5a226c071835506f50bc614c833f07b60bc21bdc1d516150cfe33c901c85e30cfc0fc85bf2dd20bc219fc7a505690a6646080ed03f20ad404480e383aa2bea064c6191299022606481950111032604481f9019219ec12e8f9914e627a408340898192038c064867b0e0e0a6419f837b197602241d4889d15d6306419894791a7d0ea65658f9f1a490dee0468089819219ec2df965101120e4425e87310e5a139c7d5939122a102262df96510192040419f85510cf60974a4f893d09ce20b4a5680892496055444d8331018e212c600904b17e90cfe14c80c90aa209746568d59011a3584309810108ee317c3d28d1b105a1c440aa94ad1a6e1cb4b4e848d113610d4a8b42998cf64072071d5fd056903261e483b901c60a641988bf517d2302c064855918010a6612e837b056a03b419f83a9034a0a621e4c8c104ba16fcb1c934b23950ee612e85bf07720f24189963b1f7d0f2607183b906f60cc41e4939124050f261dc837b07920454398889b10ce0cc451b937b07b630621e4c72926420ee408a873106f60cc45e5889b28ba19ec9598be886f704541bd43b984ba0ad407683b9034a0cfa1dcc8c1053207e41d48331181623045ec861314822fa21d4c61306f7517433d892c867f2304a2e867b03f20cfc80e8c6112590cfe33d8331203a16fc6028be117a6))))) (q (q (q (ReplayFast.packedGroup 6 0x315c31c8207164200c469b81110b5a435c670945d1c0e0e4455d84f71946009c397867d13b6226c19a825e8183081c59080311a6e2a040648c570c42498415b88a10fc611e411e8ca327d234fc10b948f173635140c18ab5180100c654085e7020a351c0188c01057e498444d88a50fe2204c060820716425a248e88886818300c454081051a8e188460082bf0bce498445087e30482013c3be889b10ce1ca40648c571a7a19cc060969d1e464bfca618ce1072216846a286970a2a15248dd822b08221d1c24981f521f900c60948031173504a60948d3d0416032462b82030c46338454081051a8e1884b0c831301be54b408e8afd046a3442094ca81020a351c31085e70ce62304b0c834b1e46037c44d85a510ce20cc6a2929319463e640ba8ce0820b2a040148d3d0c36179c39480c918ae04a460080c10e5a338444d81fd10ce328c33c810482532a040148d3d0c36179c460834b1136219c97f81051a8a19e49498ca2820b032462b91c725fe34fc5278d448193041469e812907de00ac60080c119c20324afe8b9a8193041469e8a810252352431280c90e62226c43383ef05d21c4c152808d056a328c7e98d0f19c204cc590410582523524082871305d22a0431280c90e6222843f183ef0056081c600800d1642547c0c18d3f0332351a082cb9b150204a46a4862501921cc44528813113220f445087e311361fc41f7802b040e300459082b32d1208f419b820f0ac60c549c88d110612276c08289210992328c15e8ce0825304a438d8885045e14840a1422f82521c6c1178323167108be0948f8d0287351c23d8d368253050c09483ef0c8608bc11c8b9a845f34f418d822e8253050c69e8d3f15021d7411c8b9b1e26362428d945d1a22338409493c684732a0469f821705d204c20a1c3ef0286351c3ae86890c6e42e45924143950234fc23d8d371e26050a064c0c91a9213e427d84f319c234dc5478d10833b067469e422f9802067605f899119c103264c88ce109ea13ac69b8a2d1a21030606080c8817f030405f80c99a9203246518679073a08e418c901d1a22315c0cac3db1a7d02fe05f819518ad02fe05f819b8c7a512a0cac0bf150203041cc861d032a066c41b886b2762172c2e38d450cf2168c651819d1a7d066e9e385131a2106563ae8f8d1f7234fc0a1cb9b042e04c6191804a819310cc06080bf0d86242c0fc8115032a276c54080c90f5e34da064c009066613dc0e28731258e228c452886110261614056835f08b206ac15780930f3e0324b6640c1893a2bf406081311a9204540fc40c181823524098c49d058e348ca2e40c1817e1274a2e85330bce1cb444d88670ec646cc97f8d44817f127405f8d4901820b1c0ca8afc8183351c05f8d490c2619cc0988ca30182276c199892c8263351c54082bf017e3524309867314820e742f98177258648547ea83311a7e351434b848f1641030605f81951a9102fe2df80c1026202fca6d40c19a8e2a0430b8673093a03046a28fad13b60b1c1999669064a223462b957f0d320c8c71a8d3e81830304098cfad13b503062df80bf82ce0c8c5ae408b98022a04159825d05b2351c0458d370646368c6d080652042276a032c677038a5a9c032408b95020c8c7898b3917361c6c02cc1411a7d00c654082e900b2352439d8031042e34fa035c31f0095016602c82e91f9a050a02cc2e9118234f4103820300562a0410b8d3f0c5e4fa465180591a6e11e46a387650d12131c3d083d92e4e185202cc02b0e260ba44608d3d1502085c69f93e907b63444101820b0c4600a46708afd1a8e12242768621011500c6190873b0095001615d90a7012e025404c80a3018202fc02c82e7027a048c002825d252a07d48b2934b174e2782002ce711caa3b742c18e33000a059c3ff8130800b066c03588fb000a00c43e68ed30f5a5c24830421584f24d2a0bdcd4b1506085c5ce40f1939200a4ae34065901a4c7a031c70b21e5018619a83c680bf14dc21d40098012017c44d806106961c3c48f8711022a1cc448395fd120a13dc2c0891480c3234402f889b02f60024905891f00c223c43898f0b0e5a186c3128925123a23f41ed8029019e2e42030c00900be226cb3d88f080bf03c403280610fe21f0c125805f00c60854135824b11be458445d42159f3e1012078c06500c21fc40bd824b00be018c2a487dd01e2085447340f18496017c03188e32b0e2a9a032c17b04a65b44030820522ce07fc1b282e700ca1544b1082c929220aac117880080cb01840ff836505ce0814781817b22ce002410382530d0e1f0c433836b0042019438285b3123e0ffc300800902f608140ff8f030e0a16cc48f870f0b4203c2032c17b0dfe0bec03283f086d705ec12996d102ca461a1b2c17b02022602078c205001205ec0ff85c7265a3c0c4008391120203c49944065849600240fc88bd21f645844874061920a212c030806522a62432135c3310802099a0bdc92304d600240b6817a84d7248c004824b06a600340b6806104d621ec43f889d10a20d2c398891d0dde1c3c022891f06ca240478b890c86cb139c00493e906ca23f427c890484d700241258353001a019402f806304d619ac48e86550dda0d2c44d87f1042a0daa135c409123e09ac492891d0012092c1a9800d0e4605b4032805f00c616ac315972f14ae) (q (ReplayFast.packedGroup 6 0x2c37586ed045e4e4418a84670746014c1608d20819f04543988125008a0d2c38787111a4a16cc0058d2d0e1a0074067870500b234847cc8673283257c458b8089066224b429d82cd13a104f633b8cc4824f13ec676412584d20f6c00e411d8b0209a2005c00b022a1cc41a5870f0e2204740228d25149e007208ec01d06961c3c1ed83ba821f0d34114831080170454398800b008a139c1a5870f0e222a845c88d250c661aa43d08c472b85002eafe800a821b354c0448b2880170454398834b0e1e1ca499083db24cd0026004800a820f00240d340d9801259b200bc009002d03560048fe881a3002498540cb80123fc2049c00908990246004809280a716ac317805321ae4bc4b2187232b1e024418185fb07b25972048c5ab0c5e014c391964321ae3dcc187822705ce010c08740538e46101c1d595330b56100c79680d9029d00ee01d80530b561c8c1ea85f70471014e2d5862f27d20fbc2df87231dca17ec08583d907aa37b422d80531dba100cb2190d71da63e04215802d26de5b8476c4053808a15c48c24051a7ea41ac6f88ad6803b0c54b1b8051000a007410780530bfa292c01580910c8a081c63d867511421f8c11e8ae705662f2a048c00500a207cc04887230bca1c1478180d50e46014400e80050bfa07cc2f287051e060244628820f00a6292c01580cb215a18ac1d0823d18f61f9438892468197001402881a30122014c2fe801d040e27c46348c5118f627fc3888ab318e902460288053000a0244103864503fe08142f28ff481230b9c0288659008607cc0dd8fc880a3158c9c8800500a6032c092872301220b9c07b80e906ba1b7400286492dfe3d9c0288d010eb5032e173801d00a603ec2928c37060d0246029800505ce081c021864503fe1c8c068944480a7014c38f802b01220b643ae94410e7a49045144091803a024463480050bfa292c01582e905ce010c9a5820d215a0ca40f68001066e2aac32183a10bae3a64371828d0fae4024122824925fe21bc409954c8123047401591b905b200741d0801d1e2615b41c68eae80a3007401589771496556c33486890d1631a43848051020e2d62028c01d131d0016093805101224e4418a801d00560b9c0748005022a118c103932f05b202140864005862a0b9c07480432bfa08b4391801d024e31e402880912722292c01580051dba37b409e825d03fe081c45780cb1d620afc5e492711fea2eea065d00d1c66032c826422d824e01440488315003a292c015826928d2001409e8205040e0b9cafe82ed176603a485f868715da2b4ca77413d85b20e847584127824e09a40288091062a00acafe813d1dba097c61b413d862a0b9c07495fd00a202449c8801d1496556c01581150c062f246218207265e1c2c5a9412780a202449c88315003a292caad802b0e460b9cafe804301d2049c08a92711792310c385813d0b5e30cc99790ad2dfe158ca74413d803a4e4408a899d2bfa310c2a2802b17920ccc18a82e701be556c103960718d2277c62a8c73091619b46a18fed18665a541f08c36824f57f418a82e70e4601440488edd024e07fc10388af1da64c8c86a87232bfa0c5417388af008608b461b804504da1b42093c051062a3b7417380e9008657f43918091045a49c461b8029215a5bfca74405180a2049c18a8a28824f0c5409381f305ce010c07489e107120d72093c051062a0fca028c24b062a0b9c391871f0e4a1bfc18a801d149600ac09e80fb024e53bc2928309053a09ac16c827d040e2d3c028426b8e461c94015825f8ec6050a125c723248a0c14194422d8ac609a40f98b5e824b19140148646803b00741bf8e0d06fe007c00d83151f2e3cb41e5401d824a0e2c1c48387003a00840118315272244cc7fa835d0e3e48941f58099214e0b9c3048645040e46144ab4125862a04920e3c3e707c906ee46685ab041904960dd90a7013204941f241bb8c1206ec11681c71eba17bc83284db21c63e5c1738121024e165c3a841c7845a071c322422da6c61d74a208fb907d21354266822c837718240dd8643038f04741f441bb849618249a085fd26c600ac3168f5d0bc617bcad69671288a06ec26d88b31ea63fac7d6925f13220264a80945d0faa0b9c36b80432696049c7e78667244e36e40e384bf12f25572125c60926c6191c32485ab0bde08e6ad68f2c845f0b6c015422b91c244ea0fec12906dd06767d08a02832b4bb402d414387d64894499809f01325202099c42516fd04a61cf8328820b0fdc93e4037803200da071cbb903ea2332064c75d289903060e2908c8117182c58a40598062352402c8a75180200c46a480590e3e032462b831714c20d4c0458b21040e067202cca81173600c46a480c918ae0c8c71a8058817f148c05240318192315c018870f032a4512018c0311a6e2a040648c57018234f4044861b01c62c84396889b10ce04146a3867324423c8c69f85a10dee1c8c38281ff17823384a2e80bf09ee3004a84924e820b00c469e808916422a0430d886725fe35140648c57020a08140948ca30f4219e480e8d3e825307fc34384510a9e0ecc50b4105806234f40448b210192315c0718a810c36338405f835518020cfc65140c1806234dc38380c918ae081c1058203164203046a3820900420414a6d8d4502da19c4396889b2d4e543c4ed41058192) (ReplayFast.packedGroup 6 0x228444c88a300b220cc4258873100621840568a3716ae2fa44c68c1918164c9c98180e1042e05a41cd83930bbe1be42d48016815b517402481270056053c1038a730e8a5514a90872d114a204c44d8833027a192c2df82c5264e4c0c1cd8393020e03044a28a8d153e233c51080e1277602b40e28339067611c482a80d504c20b842d4821903e1041ea90872d114a204c451886111421f8c55f88e5166e283c4b08b290cfe3be49dd80ad0b0a0abc08340bd829e081c015804902ee04ac09280bd0c5600a452f805d114a204c13a82df0cfa11d4594412b82ee053c103802b009204ac05e862b005229cca458a8704ea0b1456189b305bf32b452e95a115f50b16015814f040e29cc53780c1161509d65ec8475181504ae0bb814f0406082c09e820700561ca40248647037645440958bd908ee308a095c72d113620cc09582751a0d04ae0c1812a84eb2d04662833104e905de0a7820b027a1a0c2d682070056012486b8005235244bc16c812500a246143868da50d2e3f546838c2316822ed451884f92411053e394804903860ad430c808d0612053c32481f916020c1c1e2831903ba03cc87b8e7b058a0b7c4358eb511420d5c39681770e26515218cc6cf00910c5e33989a686231c4c5ab43098092070c30c802b00b20c1c5f484f9143e20e4451920d16ad0c1e0e182b50202070c04682b500560034020c5171fb22df4142888b0e0641f4020866504b2265a182c0270651070e0158c130056003439481c306062eac389872d11361fc41828307066e0ca45988243004e221c6b943078e261cb445288131662548c54b4305805600340ea830380622eaa0e1c5fd03850be631d86830ba90bb612986870652382c47082ab12fd0b6e168961304a641d40c3832e81435b14194832b04ae057c05042c7a2122ffa160c4770091040e30f810285770e74bb882c28207040c02442a981f648ca152c6390d12381c9f483b519d216b436a83b728a10a7e18a8b5c84df1a34319939f1b6e1abc15441058eca04120d0d16704a6050e97681952e59036600f8259281231b2047c2b5182500c617482b51826036417482b5149a27ac018808f1662050c54b408f996e151c2eb82e9011e175c174800d0e261d3cb749037038a06846a9408f801a1ca46b9966523f22a1c047403185d20ad452680d90bae00343898729006209bc6b996650e5a2294409808f8e9e023a137c03105d20ad44f58a4d01b2175c389800d0e9e5ba414f903680630ba415a89eb149a03642eb8713166200c413788a510262a5c821829f838a1ebc6a9426f8e265ba439640318e521c1c6b996650cee1cb444d819b0061036617482b5001a03642fe829f13d609bcb2885b305d23eec354969f1aa600c40e296011a4258fca83426f85d2003406c829f04de1dd4b28426f85d20ad44f58cb70a8e2934006829f0e0e2cc44ad826f0ff22bcc3a9426f80d2248413782b904863eec6b9429f85d20ad46b440d98e260ba415a872d114a204c450877d1136212c006864b053e246c52689eb1ad20d641af833706721d3c0e2832b1662354c0aa82a51ae644d422d95db01b10a9634090d5237a104c018915319ed0a7e17482b5001a2a5c6b482bf056635cc3ba8b3080d7085c035429d88ae10d41bc96d882131a3419782d105025b44084902c851300a4a6f89d684d7146400e423bab1a0072098cc811351030e06181ea81c735bc34c8d72816f058497688e1256a08ea024c131016e01243af83230a421cf438d8c6e80ef35ac195404980560122032d4371f4e278407b85b701c501265e5826b016e1c6c442804900ca317c13580b70e3631e403b8a93040a43d423c92f3186901de525804918d231e415f870900ca02dcaad8ae706622a4ca2e843a809301941a980b72ab60124549820718f251746228ae707421c2c198843a80cb317c1a9826b016e556c4cf807718d20124103839518f22b9c1d080650646368203bc1c500ee150452580b70e36556c144828da5ce204c2054289910a31e2135c13118dd047e384867b023d01de19980768263175c00e8a4b16d2085c00e8131016d01de0158bca80e301c403b91672d8a461c95881a982c242fa05bc1a904d602dc015801d17960cc40ea8ae6835302dc63d802b003a25dc15a81a884d731ec09ec02b003a003205bc01d18f62e3c63d826b016e00742da40b784d631ec340801d0279024614480b7012109e658a82f91c2909b6310818284d700ac5e58c7b1496081c00e826b18f200a40ae80050c5603045734005803a00ac35e800484d7292c3108207003a2b9c5b48713030504f6634813d0119097e7f186d92476278a093c4f9024d092e14f94bd199d091e3a2957083371d1429d8862828b36340a28d92800b001400690d70b5a1a2449c40c1aa420acc0cd920b028622944ba80c11745066e6378d5913de13eca0b4143aa3e411490541398d12558c5c34049809218dc09c4049833e18dc3ae90b90092066c0a1404980923e32122c6b92c210176005805c84730edc370422d805618e43654229848e1b8a10ed5fd0119069e299945d234a449a0d1c51f0439053e00e80ed0d02007409ed4df0569049654e867d0279033e005889b0e0e218c029c74500b1002e08a8731024a011400593910791002e092811506961c4458b8731019e27fc5c8870f1a4a))) (q (ReplayFast.packedGroup 6 0xba42df872902a658e4189963b041a4d2c910800103ee08a475086410e463e640a58697022e5a4474f822f0831052e08a8ea10bd23a8a093c10f006a2304b0c80df022a4e444ae8f99160e151456382351625043e093810f006a2304005889b10ce045417485bf2c720c4cb1d820d24424bfc00081ed052a088c3ef880b08b61a9a093c10f006a230408a800b113622843f1886705d216fcb1c8aa7062658ec10692ff26f6058c00081ed04461f7c405869e821f00d446081150016226c044867b1066219c087961901be4bfc6c19293198a3e6415d8d06821f00d404488c1001622843be8b6527bd042e3898abe81eb002c16740ef83360162076c36d019d00d601a80ed056a16fc18a8b50806b03b415a800b114a204c44d8867022a00d4afe8be925fe26fc582825114d103b601a85bf01da03bc2a681dd2722053c0fc851f01e6086c87b9753021e588c04140ef81122c2a076c21d00833e7c07a85bf03ba145c14282cd16fa01040778430811b05540b083271582454a01ac0350b7e049c9c880ed011a07e42a687dd00b2042c1b685371259049e2df82b5062a0b9c07b934b13ad00d62df8035022a002c44d886727225bfc97f8e0d01b2261a01ac2b5011a16fc0fc815301e6147c0ee821b21ee00d40a5810f807e083426c8596821705b43ee9674816f0eac2d6868304063cb407e83f1016e0ef2070c55105523f7c4aa80230b760382047c08f02360c542b1801d0a22042c0a8408f811e047410c81c1011e046c08a8261288a043c113812704ce14440a94267a0da3b72130c315011d0866134808e8383023c08d87250a0e460424881b31dd5023e0e0808f03ce076e15a8302811f070404782b5029e0aa406e81db16e63e6410041db9f3200c2047c1c1056a354c0e081db011e0c7c10c82b519ee1c4c27b872f113620cc02c90232451086615a8baa83b70ad41a98302838307740ed93910382053c1788c128383076c9c8814f03ba0bc40068f9f038209d4138871304ce0984407889d04321cb2133c267001909d60ed9391029e0774178800d03825bbc452881304c2099e19881d5166109861ad835f066e1d3c1828a0484330f6c5214127824e0f6c024414185d205046bf420f866207c4aa141fd81f6359a0f8c2d50f5e48da0a2c1451b29078e0b0825307f608cc33180570b66589a0ebc66929be19320ddc31f03f904b61e0812c82ef1c2479c4169840e1a4c14082ad06520cdc0568d75184a16c45b5870913f2007419982a906b23424406854510ce02aca7f94111b0902b601580ad0aa60b240ff81d6815b0c7c05640ab984a27e4554870900b2202429d80ab0a961f746c386730e9e3db2055cc251ac602e44fc80590a7620245548333051a361c325869304a6459c4c091870eea305c19b81551afe2ae4429883b06b6412c2d185c7101a34bc1c887c3262e442c68491532aea02ac14e40ad82d200ac92f83a7006e05943499187065e4d6c13b84530896549c21080ac82d30d9c1a481ad040e0c7c09492de82c70a2c14a823c82bb3b4476685271cbd055eb9f8153803a001209ec2570c2904ae6c38a271b09045e3de90ad24e221da083d639062642b4a2240e7913a002a070c1f507e1030608b84e31f6502b60f181d32212058a027c2a10b35005e5c1896913122ac2002c0ad029e04f400b8005009e06642e8859b11220f741f395fa817b29cc13c404f829e04f400287290182191a002c0ad002e053c101820b027a081c0158729000a038439688a1114a1f8c40980bd01ce308c2d6820b0406435c341802b05b225f4ba7804916820acca919043048208f419b81c1009e083c4cb87690eb6154425883fd010a055a073c049029e00ac09e80ad002e00142d6974f21ae1a0cab18f2d017a081c105820301c21cb44be80e70306265c57740e791421df444d87f100922b5c2d6974f21ae09e423b897902c23e8a05ec2070416080c51b80e101a902b609e814f009217f4312861f000a2a9a00bc0ad002e053c09e8729017a039c32340bd841602f2073c14f027a0306105820311b60a8205ed0d321ad02b605e80e7029e04f40cc805d113620cc014872902ba1b0c02480591fa202b205ec0e7029e04f40cc80290e520574162401781ce005c0a78203041604f4103872901c21cb444d8833018205740cc8029017a0b12060c14f040e082c10180e10e5a226c419801700560b6405e80c11d622b1450440c18e52053c103813d002e082c01582030092174432381bb2c5a10940a981270181039e00b802b00920c445f484f90e56226c41980bc81830b6429280511d5902f602484f9283a0162039caaf12ce56845b84017829e081c09e820b0406038401582e5009202f400b805101821cb444d88a1113222943f887e30efa20f4409807314e60d6406a823d01ce05f46838bb52a3e0bbc6be81bb099234b2073cb0b157e085c1778b370376132458b40d5954e060c50740738e52081c105820301c21cb4452881311361fc402882e50d06154c1dc8a7703ba019c039818f01ce060c06a8a0e81cf2d04198968923a2099a070d5210376454206ac5ad0f3a060c55f8217166e039c0af9128818347bc51b831115ae308c44d88a10ed61fc43be869708f609e499c8c0b129629ca00bc433029e04f4015872900921b0c0ae819900525484093872d1136) (q (ReplayFast.packedGroup 6 0xec3838ced00ba226c4508873014e0b8c00b810b025b1a240b1855522f5042e58e88d90df6218c1ba85dd16c1033e55a800d801a002c44d80e7007a05b438382070416080c06786690eb21a242e985cf04fa053c0288eb11b4a0b94431934d28b9033e006803d040e039c0858533025a533c0a680ce829f00f410380e7029b0b8c539412d8a66081c0a9800d0016226c3838553054a536c8f88a7310c504768f88862821700f4073810b02a6080c006974b0411042e39490bc8207522c06740e7807a00a4073868f014e47c40a993e9076a3d040338ce5001a0144005810311361fc43f4810b1845044618a8da282072cf45a0948f166d039e01e820700b200f401480e70016040c44d8b3d15f62d0443c84152556140459b40e781ce003461c81530a124ae4a37846912e60782081c0e7007a00a4081833102224da4611411182060cc401d80e7056e4da4085c03d183e523c2808c18820700f407394cf019e055c57e40e7a99e0164073915d019e01648ae80e7007a533ca6d802902da00ec081870720661c4ca1f897516062dda081c10b02f240ca073c03d14e6054c06ac20b0406041a05ac6990ed5029e103803d806a029c4f5803d006a2cc46b780b501ce124405396530e0e016406a8085196e5bfc034841502a610bc717850305ca0b5c25d40d5820a035405a803d0552040c0a741058a760162073c0e702a5040e005889d006a594c3838b970fa5039e02280d5016a00f405396ff006a594c0b682a9285245f40428059085e35bc5988d53196e1454b6440d5816a00f405380351f32453205ac03d014e00d405a810313d502d606a803d014e00d4b29816d0e0e04444f58b31016a3e44073879a816b00d405380d5007a02d40a981051ae600bc4eb4111814e00d45054105806a27aca2e80352ca61c1c082800b1136218c563914c820b517401a965302da1e6c081c3351661035601e80d4816b00f40538035016a04145cb8102820b2a948a64103808a00d4b29816d1416551206ac035172d02d601e80a702da011401a94070e562274b29870713d635bc5988cf7066a19c42a287d2807b029c0b6803513d600f405a8cf70a8a054c06a80451a421c44395889b10665b0c06f851f256e003418f80372506079c0a640d5807a0474006803503860c7c1e9925e816b00f405a8152807b0ebc0b680351aa633dc27b8731113620cc02c922901be4adc816800c8077062c01d8579007a0b8c0b687071e022a8c50789450ce2262419a960511361c4c0058a20807b054c096818b0e5200f406a8aa702b2041206ac03d03362884389818b141e04b401d87070cee040c4c1872d113603541548a6f10961a0c5bf8413084601645b191532d4e05544a28fbd0709040e096803b076a035623c8a5c807b066c51087130316283c096803b0af228dc0888aa701aa181c0818983153e5174537839109ee0f6c01e8a78822328dc0c58a0f025a16b4341803b0e521c1c0ac919d0222381c0428945072229bc52e81c502e201a427b81448337062c507812d0b5a1a0c3948707022a002c55a889b114228dc3f8877d02fa2a9c0ac919d0c72381c0428945072229746cb81708317081c09641759e06266a0b1c2a50009040e0818182807700d454b803b02c600340a982070b5a2a3449a8029154e28dc5108a6f0e2603542fe860713064ff454f8391016e0f6c4a2877f14f1058e0a9812d040e082c1018a8d020f00dc4d1831f020e08ba096c035152d00ee01a8a97025a586406f8f990016226c4198315022a054c1038203007646640a58a7128ba062a0a5c029045d04b651b8035152e2a340148aa7040e04b42808a9e825b1c3c00588a10efa045450780d529622a8a083c3d32c59031e2998e7d28b900d601a8107025a052c1bd80c702c5052e09685bf0296053ca4a82b482c700340a5d5fd025b04b415a83a9006904b608a800b1136219c419814b02ea058c09680350d0e031c0a5800b1136212c08a81071602066c8c381550d4255944d981e3189e01620cdc12d0296045408385bf18462f6442f808f12d505d6b37817482c7041c0a5800b1136219c08a92ff0016226c433811510fa33020a5c10719124e4408a812d020e0c5c005889b10ce17142d092ff113a00d438380590ece2a94a3c89bf06662f8a096c00b1136219c44e8115006a1c1c55a86a1272204b40a58679238e058ca2e8b3b0fa5058e0a9826f0775052e0968107191104b69c881150016226c43392ff156a041c43e815307de1b0c005889b10662f6447f8cc1255a26cc0488cad149e4adc13480df2d86325a048c333114a204c451886109ee07142c2835b06be11640d58090824f0eb4096410f8d261dd412984b91425041e0fc81150016226c433803525fe4adc06f81ff020e054c1548117008a226c419810f00b1045e1ed9198821f4c0c681410782a600d414c81f88113152c21287b4806b043c08b803501122cf434088c10016226c43381150b7e054cb0c963922f605bc06f85330d522cdc56391c7162e256c11a82a91615022608b810f006a2304005889b10ce04542df867b0112054cb0c96392dfe08349a591c70b9607dc1c881271af2041c31981232aa1049e340929307e1045e01a88c10016226c433811525fd043e01a88c10016226c433811525fe049c08780351182002c44d8867022a) (ReplayFast.packedGroup 6 0x461c00781a915e100be129825d0c960ab413d823d0482459c1b08f371d41005e002800b03aa001a005d391000f0014025820b002e080c0a980730c46081c053829b012201ac017800d000e16b495f8ab505b250ac042800b113620cc01d8a7300a22bec58b855d1616498c974843d1b21029e0488007000a012c1038ab5001622843be889b0fe2045405e803a812301ac017804b040e001c00b820300e62ad416c820b02a6188c005889d0e0e222417f87d300a20442039c007156a012c1038017000e01ac539810280d700bc0258017040e0492025c04b005e00343948641006a001c005889b022a1c1c035809100e60b6436b914d1b4a218a039c00d000e00bc002868700e502460178017000e0034002866906da01ce8b38253069a1c9c009406b802e00d4815402f800e00bc1e48004808b048c566402f805e005c02580e7000e01140a9404b956a001a022c2031c1a00de01082092dfd00be0028681002e001c0a980292dfe00bc1f885bb1c19005e00b87af02a6005c0038005006e4adc10280e903fe113c51f89e104ee2b3a01bc0170d86054c1548433000e002c44d884b07de00340028035054a33dc48d89eb021a024460982692c7200dc067934b147d00f6b0c87652dc5005e0a98007000a0a640a982a9000a1a14003800b113a045400680350e52011485d82d900a2005c50586411b4a00f200bc005008a054c00b8006808b00140a982a9000e002c44d884b113a0454383945d00b21d1401e85ad16fe4afc209804500963e441fc824a80972ca41758b16808b279417589d0807b00d43838d7316623e444f540178b5a4afc54d400f813e04f2003c00f040e0034a908153000a00ec00b8007176225d45ab8abf0c1e482c1598183113622945da87f1102600a4152892100e5001e00b800f040e0034a9080050076001c01480510062306459b826d1af900c63078217208e482a003c00f040e005c539800d000a4dd4101820b0b5a54840a983ef0c9600ec01a80c702ea00c430782172416000445082e50fc608f411f8051015e1b0c8ce82a50c724a846cf8e21000e40cc3c18265087e1dca018ca73001a00ec60c89ef166e356493389b4802f0014007820b0d06054c00b80371d51005e00782030416081c0a98107001e080c1058207000a054c006803b0e0e031c01b831f004a08240258133024a016402e87451136227400b821712ea2e8cb538abe802f042c6be400f801a00ec01a8bab1ad201ac018400d801a00d400b81c307b6003401a80170386011401e800f014e147c10d40a7801a005c01e8005006a070c0228a4f03b60f6c1174045801e00f400680050f420114086400f807a003401a80170386001401d8729055202d405b81312dde226c450884b0efa033c007869721aa029a067d45d082601642b28962816f003400b80b7006a070c67286f1060502de00280b5002215dc04d81b9000a003400b80112526076c07981de816b003401a801707b6070a053d651016902262d980970136095c4bd403d802e00142d9848f0d6a00f412983471c1500f6002848f0d6a094c2d9801722ce382c1b88766802f029c0068017011200f41b680b7156a0b6401a86d7019d011601a804481cf00d41008cb6819f00d49c8831504024534a468da3191e4e8c65240b7814e00f400b822f001a00f40538089272200d48a6902b01d900f60448017001a001401e8a4f02a500f639185b30e0a435420984870016226c425803500b2291c01e4089802e00142d987230e0a121c005889b1096003401a81530552022486a8a4f0826517405b408982a60aa40028685014e005c2d987230e0a003406780890f7a126a067c153055251740028685002e16cc3918705090e002c44d884b001a00d439480590aca14ac0aa942d1e560a7a05bc03d00b102d65988b151ae5029e0a983d52c0d023e38292b129a608ca022ccb708f235ca01ec5650a51005e047800d801a0014341872902a6081c9f495eb2522140400b803d016e1da42aa875a807b080c002820b0d06054c0b59762802f0014341815302d6081c9f485b307e2095c10582030a02009400680370d0605ac94893e904060b6405b8245010a58b4172851f15c6005cbb984fc802f1a0c0f4400d800a054c9f487a0800b00347cc803d040e00f400b80cf001a039c0b68005298e1cb444d883302a60f6c02280a705c62d8405a8391264e016205ac2e316c24fa404282030c5e51740b692910eaa0c7c8168e330abe037c750823504c62c42053c03d019e005c0738005298e054c1ed804527d205b4396889b28ba003405394cb04fe053c6814005814e039c171874302a602d40028b41066a27da05ac0a723e2039c1718743007a005ca2e816d27d20f6c0229545016a0cd44f28479136502d657d84791651001606780e728ba05b4002943f0169001601e80170b56033c07380051c0e533c1ed945d02da0114aa240b5a3e240ca00bc03d040e005c00680cf01ce51740b6803b05c6029c02e889b113a04743a580b5025a1ac205ac2e30e9605b402e889b0e0e05340b6805d113a0b8c05a411da8ba1c1c08e814f9066517481686f52a524a3a0a6c9f71ac226245a0412d967a1c1c7c889f2816b548438380b502172cdc7c889ee816b02d415340a781ce0b8c00680cf025a00f200bc00d019e039ca2e803d02da)))) (q (q (ReplayFast.packedGroup 6 0x4bf20b3c06b02b711e4025414f800e19dc035404982660124048414d829a28745d78617174905360a6860b0c0a2ea20a6caa70bfe286a0a4c04b0ab201420a1c70b02e104de245864e80931844024412589de012208bc6790601043e3b296dc802b18e400a410d8b5a0be2082c19f0bd503d6305882081cf14e437340e58eca00ac8b981bb07b24422061c105006902be0079166815300ac05c40a7872e0122007c0e5001a030c10381570cda1c243a180a9066e042400782210175003e06195fd01ce030c072820702ae003400780a902121a340a183cd065e0e4402c810d02aa483c4498865014e346405740e78186003c084868d1f3e050a072c0c301ca0aa408740e5818657f4084868d03aa0682061c0c30152517400781090d1a081c0ab805901ca382c176815b001a019c2d280e681cb4e4407240e780ba04c44dd40e5801e030c084868d02862ee495b40c381520cdc08480590e8a081c0ab8cb90b620394061800c81cb003c34680e5050201d4b68832f0212081c0ab85b11e1e4f8c0aa80a900b23eec19685670d8e1bfc33184130dbe19140a4810d01ce14c4055c84d10d202aa072c27b029d003e0728253001a1d0c19380a9001e0cdc084820702ae1c2433680bb250a03b2072c253001a0c9c12180a9001e03d4103928502ae016406385a50096017420a818910f621fc41a88511dfe0144072803b0262122c17e857b094503d6054810904a600343a1833701ea081c0ab81250e1202ea07ac20705520424006874302ae32e4061c66d0177012c03789fb006902a6346802902ae02a49b685fd283e1a5c05d824304a6194400640bb8d1a537c3b1825b02122ee495b8e0a815302a41a782d30212016a054c68d29be1d8c12d8029021202a41a840878d5e50ea007c1090362003c8fa800f0d1a021c01494df01530c5495b839f28ad021e0d8800f02124e44061400f810e042400781b10d1a0c541a88add02fe056a007c0a9010e06c4084868d03d602ec09b8281064e003a043c0a903620424346902103d602ec14081ff20ea0c9c10382e715ba497c7cb815701be007408b8087029a0174006803b01ea294a054c7630d1a4c1c2c4859101521b82084c2d10eca04240068167135e05a40d8916e82d304240068167135e074c1b941678212003450c82d10eca1a34370809904a904269db82d10eca1a3434b86e50bfa08b40ab8109048619420a0c47500910016002814082c700141074159800a07c20abc0051ae9054e00281d6829f00140b440ab800a02aa095c0050255053600281a681e30014078413d800a0efa05cc005017104ce0028d7e82630014503412d800a2022092c005139104760028694822b00142074111800a1b42086c00502e5042e00282d4820f00144dc4103800a48da07ec0051c2103d6002947281db0014a5f40e7800a3342070c00529fd033e00294d0818f001469a40c5800a249a05ec005184102de0028c86816b001457c40af800a3252053c005195502860028942812b00144d84091800a2aa203cc005161101ce0028b3e80df0014612406b800a361a02ec005198d01460028d2e809700146b14047800a2eda01dc0051a1100d600289f88067001452d4031800a2832017c0051469009e0028a6c802f00144e1400d800a3612005c00505e6538c6ba400796860016003800502a6002c34180170a9a2cd41058203001a04cc1da88071f7a03f40508de6801b001c00580050e52081c0ac85ad0d06003401380990ae23812013c00500161a0c0a98729000e081c0ac80170a9a082c04194d9039a3cb200bc00502a6002c3948007040e056434180171bfa0ed44038fbd058e1da200bc729000e0014005820702b2016400b868302a6139c070802709ee00142d6800d00761ca4b768d591722358415b92bf00624fc2013c729000e0014005820702b2016400b868302a6139c0708026802f00343948007000a002c103815901ea226c419803b0e8a005c981815728ba33f45858d070c1e0adc018870f2a560cc45c48ab517d1005e06f802f001600343948007000a081c0ac80f5113620cc34181530b5a0fbc3258035002e4c9c20980331c0a1154b70402f805e011c173832b06c6003a023c047000d00be003802f008f05843948007000a002c103815902a6055c7968ced026654ba017c00500161ca4003820702b2063c2a98551004f54bc676401781be1ca400380050016081c0ac85ad0d06003499383911306017444d884b22a6055401387691bfa003c0c6803f0106025404c82e7065638148da82fb16d9003e173831515b9002e003800f002e002c9b482d88017002c013d369000d002e01a8017001a1ca4b32805d11421f8c320800f0016054c1f7800702ce0014325803b0dae377c74287bd2dfe090401383291c163a6c47082ab050607bc12490fd0fd642fc3c2803f21da38aa013d34b1f5e011c715911d1d69005e007800b000e001400b802f0d021ef401383291c16238497682ab054601bc4bf85bb008e01e2017c0050d02001cad28a190f7a5bfc013977b07e20cbc38186ff0302061caf180c50d8e4d0a00bc00f000e001400b8a19004e0ca41978361030a0b9a00bc00f000e009c0058b6a801f002c0038005001e0b6c0ea400f800a094c343800702ce003401d87292cca190402e88a10fc6005c5d6802f00ae) (q (ReplayFast.packedGroup 6 0x104c22284430dfe524417387690d0e01242c9858f09ca2592024c68702ae030c02481470b2e155c055852c809351c47734039802a094c5b54033803e4bb400a8a7b20e9007e8b3801580ae081c0ab80e1002a21a400f403180ae008e01a833300dd007e0958090802b030c035803502ee01ba008c011011a0b8c0d78011011a0b8c0178759001a006c344868f0eaa019c013870b00461d0c001850d03ba01ac01d805d0b32150c441855700b23e3c17e4011802a004455a8091008e005e18f80048023004403580c30022005408e810705b2005c013870b025a053c00f4027800600ea00fc1330122030c08e88810efa1fd43058007016e01bc0be8156802f04cc07080cf01fa1adc6d388810efa01ac003808b012100564a880110186000c0ab8cb90216005c00680e1003e0474440801510d6289c048401f802e50dc390801f0e0a16dc4f0902c803f126400f40178022042c0018cb90b662e8402c8745014e090cb54831f020e001c061811d1e3d005655380732a8602f2008c0150d02005c390943712a2435435483db0b663eec382801d0d7a00ac5d096a904b2095c09788db0022278401f81c709b6097c8f28238802f005401380170056030450c4017800e005401380590e8a16b400b868100064afc01882a5233a0e4401d803502860172018c1330122012403780b9008e0acc1c19042804f055c09980590e8a02da00bc133002a1a04061800300521ebc0ac828902ae32e402c85a30e8a005c9f3811d2dfe1c5cb6d860d007217f430185090821005e3a280c3002e2204455886b107200c401383c700f100c62d185c5091618141618032802f168c0188605002e122c0e580b5066a025200bc017066a01e200ac003002a00a43d780f1010e0f6c06e8132810f055c061802b022204740504015802a25443de801f9ee6007c4a98164802b021c001813301ba037c00a8f73041200dc10180d701a6383449f8f3f243d037e006809101be19c400340df823a0384054803b006a001c037966920a1037607080b702ad021e070802b0eca03740ab8087016e04ca043c02b0eca0374043808501c9021e01586330eca1a2c9ce8087021e1f6430a40dd800600a493e82a50aa90306001802902761552050c00d01c2044a001c0a100060932050c00301425af407d819c800703ec4c880a124da466c08a80030ba22cba001c0fb1406141c1e180fb24da02848c587570006037439083e3018215cc0d995c081831a24ab184910182139206ec0fb23161d5c0508138803f007c1d240a18a320f6c4c885031f56037406f8f99023900c6050803081bf26442818fab0186055c09985a30552037408180df23b201641c887451081037e2818fab1322055c09985a30552037408184911f32037c1c8962a81bf172443788130122001c03780b92085031eaae800c81430cd405040b78186024400380610069029eb689474811b006c341802e8113081c00340718eb200ba02fc01b0416015c017868305c6080ca8783d3034500be9b48067004601bc033804100d60ae402c802f007614dc38587450875010602b8369003500be2a8801b04165454135851902020ec4101802b1bcd006e02c87450082006c063936900ce055c33d870900de0cc4aa1809080470cc4037401b80ae008c017813300360832017c04126d21e9c3b48057034a0b8a011c041043e244200dc04100be00ec02c874526d21e9c3b4805705c6019c0ab867b0e12006c00f802318da096451f82f502aa104c04680a7109a0cc4434937b005d017e9b48041043e015c171805f092245e40388947165a007c528405f8552010410f8b4926d201043d3876900ae0b8c00880891f76435412c84252356076407f4041a6d20104005805d00b214e43a2809100ce055c384805702c601ba020d4df00d6019c7cd806f05720cc402c874502ae1c24020805f0075010602b8040814f14dc793400b8eaa015c342800a80fb10a48814071a95e251c8d58a9906ee31b2033c00700af050499a93690a9a019c0af816100fa0c9c053800d0d0e015c1a6807120ea2d9cba990bf00261c8c149808e80af1a1c8fa88b900ad029e033814126d201f4193805902be05541038157016e47d495480df026e03ac02e8051091a193c05381010b85037e0a0933500d502de103815700ce058402c815502824cd41498167026e01aa03ec141016e01f42438fd880fb02dc194814100ce01640aa820702ae090c129800d0b4a037c127869300fa049c7a040b780ce01640aa8141040e055c8b38329001a090c2d280b70526037e0b9887f10a23c5c02e40b7891600ea033c14102da3f640a082930282077409f814126d215340c8818f01be05c48da80670282081c0a9805902ae01c4197800d048616940b9887b10fe20d4411828f016e14e42204173831201720b8c2070262055a09fc14103a205042a6813f032105b6380913302820cbc12782770a9a064a0b3c2b1003905061038157028216c402e8167001e1dd41e7800d0b4a01641958161040a0ca49388243119a06240a4884f00a105ae025847900b904de02e803b026204da0a0c14100b105a6007832a8283050400680af02cf16c40b3805c80af015cae64141828216c402e41418096081c0ab8167001e05a42a882c9056205020b4c1330076122c21981310cda0cac0488155247e) (ReplayFast.packedGroup 6 0xd42012c523000900660028e350015003600682170031008e002809b003e0b9c8da8fad0ffd007e1fa8004803752ec5d14015800a005400e8e35000a005419b871f061a0c2c08d888f013e558200bc0051656007200ac0050016148c00282e700860cdc19481f50656034c0058015254e18ec8bb951b0e81005600282e7066e0cac069832903ea010c0128015002e1ccc8994017800a0cdc00b82e706525aa4094800b28b658fc195873f1e86475c35b801b2d1e392c51094ef1d623b9476c813508be024c738401b800a0cdc195873f23ae3d0c19481290016516cb1f800f029a513c00d8aa7152e17fc0028d251ab213a44c88a668037000411b8e4c802f0b9c19481f50656034c021838700490056002800b0e82103417383370652010c10a875b0656034c0c2801f02c9003e00580050ebe3da47d68fa7001e1d6c074863b00860854053401185222a7a007c005001e00447d3852116e900460e48004801f3c4c002400d94f21564546400b800a0c8c002800b170a00141738043001600ac00e8ddf001a1c6c1f591910132429c02d83d0801b44cc3f788b329ce0274bbc975480170014015801d00161cdc39a82e70086144c07488b30686027c0fa8e0a80170014015801d00160c8c7d6801080170014015801d06463e9c7d680e90016081c79685cf0b9a1e54006800f009e24fa006c0051f4e00ac00e8b752349002e0028fa7005600740058b75000a0c8c1be875f25123e9c98381fb2dfe0792005c00506463e9c07480f71f5a00ac00e800f1c1607d41a180051f4e0c8c00e802b1f5a003c70580f7042a003438086ff00163cf2008c0110e3a01b403281190c8646d478790e080230b9c091812123ae01da007c0971e7e429c0a8400d805600740ca81288017001439986e1000a1c741ef40079322001600380050a32002c01480ed000e0af4002400b800a001c15e8005000e146402e82c100d5001e005800d001e001a006c25d00360054005800f000a000c154801d003600340058157023a001c33d8051002204940254011800a000c09e800d00b205243a2801b0186055c384886300a220fc262400d801a1a4c00282a90a9e000c84d807b03f9003600d800b023a030c00282a902ae03ecaeb84810722008c00680110a2e153c00b4023800a03ec64e82a90036000c16583e4802f1a2c3b1903d00fe5a2c91c4015806a001c02e800b00de055c38480532ce60acc048401188c63d5a005cf99000b002c00280150122004430b8157002e0354015401781220014008860b0266002c015861702ae4fa40b54011802a004400b803b012200540038031000a1b0c0058051045e12240258b1509d24fcc4464017800a0054005802b0046005c1ed93e900ba052c0ad4017804e011c04880170015008e013804701220054003800502ae008c07a8132804700540ab80070062002c015805f006a0cd40638015000e002c015805f006a0cd40ab86970122001415b85b3006647a4011805d0de61ec2019c2f70015008e0ab86970062008c8f481311eb1009e55a800a802b024401d801500ba001410381570c2e002c9f381170916016200ac0ad00150016048806b002a009c0198047001600ac00283d92e1d00ce0138033000a011a019c00b00560f649d9402f8a4e0162013c00b00560424b0c80372e3a0d1401e402187ae15ca00ac31f0017009c035803b001600d403783330e16002c0618027002a041c029843b000d002e9c8802f0016015c04680210036082c49f80f303ba025c04190f6806300cc01d4027801e00c43d78007007203840378031004e1a2ca2e8023007602443858863101a410c01780b8807351740378031004e008c003803b01221c2c15980391f76016412187451e3d00e6048800700de00c4013868b026600e40ab8ff3008202e201cc03b0e16001c0118e09007200d4077880c8073382409d80910152410a019c53700b1009e08e8553004d00c6018811d0122008c02e806f000e00ec01a80690022021402880330052012c05c84e9208620340a2966880670174034806f056600ec011815702622d14abb87f90de6018a018c071004f010400d875524f9008e01180270cfa001a013c05d004e055c33d80070047008c084800e804f009c1038010804f009c00686710111008e011806a804f008c035813b003a06642cd40238ce6055c10386c3029d0086046805705c5007e0da81ad02a10066b8f8d24801f016400f81550032003400a800f040e055c1948243004200c402e866d01cd008602b8023002a1ebc10381570e12007c0aa805701860064006866d001e0ca412185a5231e008420b80e10f4610cc12e804b0186091c3a987c70ab600d403780c5017202ec8858b1929aa0a5c8af4021891a122c0138050803f05a400a4019815e005602b8015003e461c00c80d30086008200cc015003241d4129801f292e459c34382e705f62dbc881838f2c0d006600a8057003226041734021a30e094ca4b940b0d0e42fc0098f0f2e91006600a801f04a6525c34380570066006401080390102026403e4039802a1a1c00f916704a601d4b62842308d6198a019c25300ae00cc06c84b9126d00ce8b382fb011e00fc85f401f8066007c9768057040e0054129868700725cb401f80d9097200948c383ed14b2036c06980d700b20554155866323d2))) (q (ReplayFast.packedGroup 5 0x18d41344009800a3eb4002800b0006001c1038a6505ce0044006819f154e2ad400a8009152e19cc010801f146d00864c08f00803f5d1c78a400b800a000c00e8b2b000a00640018ab5033e0b640068aa7000e007438f800f2ab23e4c18e852304d207cc004830f024239b4732800b0572362a008c00d00060074007945d0a8214fcb1482a9126100360078a8c80172fa45fa84e91455002651b81c51289000e002800b01920014004800b0006008c4c8801f0a4638d435c92ed11c20d447d482dd0d7e06dc17396d11eea03a44f083d31a4a00a400d800d0021006e00296a9254e0432006c00f070223642748ead18320afc6be4009800a002c06480050032000c00d8d250012002c01180150042007c4c885231d8a00342748ea717d20afc67d4021800a0064001801b0012008c1188001009a002c0078b9f0422084c05f800f1aae005460282bf1d4e589c5bc8b6f05ba2d9c16c82731d9615d40518e6904ba3a7422d954b1c023b1a00dc0090046006411880010016000c0078d59000a3e2428795811f2a0054006840d0161003600a8b67039d002600c8a9f0007002c00280230bae08c4000800f001213047ca8f8900063ea401085d7002a02740cb81b9037a06cc5bc86bf1cba393c7348ea71d960334059828708b6032a001c0050012143c7ca871d00460f4c00186b906a20b9c7a481b71eea010c9ea4003800a175c004800d0a1e560407c928d1f2a000c0118231000200540078ecb1d8a3b1c1eb840d224611846f18ec1005a15ec676817b073a1654058821720760edc5b8400d800a3e2401183d70d7d002600285d700460094a2d800908d61afa004c005004a029401185d70462000400a800f2c7a003411584690aea3d1c7658ec51d86431c0cb8e69052a176422f8ec100123b242068de2801b00142eb80252c7a02940118015001a475c35c8e5d1d8600bc763400d804e009401185d70462000400a80290bb200347628e4f09863b1a006c005004608c400082952c7a029400788e106a2431c0cb81b7036201640ae800d1db63b8476b8e6f081a117c00481be801b003400d40299cae3b8c2618ede804f00142eb80270a4600140118015001e0294a2d86bf1a3623842368030804f00140118015001e009c01280a500521ae40188d1a804f001401385230053001400a800f014a08ac68d84691e8e073a013c00f004a346c013857f0b063b6a013c005014a008c00a80291d96009c7394029800a516c05280230bae08c400080150bb200a4206845b005600c6763857b1d8900ae00280a500464bb41a882dd032e06c49eb8e4701a23732014c023002a3b2473880278362) (q (ReplayFast.packedGroup 3 0x446a98c0b067a2ca2000c0050002002c0038003003a005400880191a4a3f242918ec509d233f2008c00500061c7c187801113ba08ea008c3bb000500060028003033e1c7c2eb800d020a1d540009559008603a485f82250616004415596a900250046001801d068205bc8d0801a801b005c0014001800a175c001801d0e3e2cacaac80432e1a22c40028003003a175c004800d2ab2010c595831d2722067c35b800f000e517455a871f002a0b64856830f000201140918d8b00aa0adc0718da3023e01844c6400d800a000c003801d002a2cac002819f2ade2ad42139391184627dc60d89fa80170014001801d2b02) (ReplayFast.packedGroup 1 0x14191800500061c7caac804301d222c40028003001a55640218001001e002455a8015215a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41181 : (runProg 6 (evenMask 217) (s41181,get4 s41181 0) p41181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h40 h63 h64 h69 h76 h82 h84 h90 h93 h94 h99 h104 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41181 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3550,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z897 82),(R Z5064 u84 84),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1838,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1838,Z1838⟩,⟨Z2668,Z6888,Z2668,Z2668⟩⟩,⟨⟨(R Z295 u69 69),Z3810,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1126 u94 94),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u40 Z2054 40),Z5711,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u126 Z2800 126),(R Z7568 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4551 u63 63) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1377,Z5271,Z1377,Z1377⟩,⟨Z2269,Z5784,Z2269,Z2269⟩,(R u121 Z2956 121)⟩,⟨⟨Z682,Z4984,Z682,Z682⟩,⟨(R u65 Z1692 65),Z5468,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u40 Z2465 40),Z5869,(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,(R (R (R Z5101 u63 63) u84 84) u127 127),Z942,Z942⟩,⟨Z1898,Z5650,Z1898,Z1898⟩,⟨Z2684,Z6969,Z2684,Z2684⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3862,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z1167 71),(R Z5187 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,(R Z5730 u109 109),Z2151,Z2151⟩,⟨Z2848,(R Z7650 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4717 u63 63) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u90 Z1433 90),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u76 Z2287 76),(R (R Z5806 u63 63) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z716 7),Z5002,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,Z5492,Z1734,Z1734⟩,⟨Z2507,(R Z6493 u28 28),Z2507,Z2507⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z996 u18 18) u28 28),(R Z5132 u84 84),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨Z1949,Z5669,Z1949,Z1949⟩,⟨(R Z2714 u84 84),(R Z7097 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4117 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1201,Z5235,Z1201,Z1201⟩,⟨Z2189,(R (R Z5749 u63 63) u127 127),Z2189,Z2189⟩,⟨(R Z2877 u127 127),(R Z7733 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4918 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1578 u63 63),(R (R Z5311 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 Z2364 62),(R Z5832 u109 109),(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R Z3123 u122 122)⟩,⟨⟨Z758,Z5018,Z758,Z758⟩,⟨Z1756,Z5591,Z1756,Z1756⟩,⟨Z2572,Z6760,Z2572,Z2572⟩,Z3451⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3762,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1080,(R (R Z5149 u84 84) u109 109),Z1080,Z1080⟩,⟨(R u7 Z1997 7),Z5693,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2767 u125 125),(R Z7360 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z447,Z4237,Z447,Z447⟩,⟨(R u57 Z1250 57),Z5254,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2234,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2234,Z2234⟩,⟨(R Z2928 u104 104),(R Z7766 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4936 u63 63) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1637,Z5447,Z1637,Z1637⟩,⟨Z2412,(R (R Z5851 u63 63) u127 127),Z2412,Z2412⟩,(R u126 Z3303 126)⟩,⟨⟨Z800,Z5038,Z800,Z800⟩,⟨(R u99 Z1805 99),Z5612,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2640,Z6835,Z2640,Z2640⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3611,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z909 82),(R Z5069 u84 84),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u99 Z1852 99),Z5635,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2672,Z6892,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z306 7),Z3824,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R Z5175 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R (R Z5716 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2809 126),(R Z7589 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z512,(R Z4627 u109 109),Z512,Z512⟩,⟨(R Z1388 u89 89),Z5275,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2273,(R (R Z5788 u63 63) u127 127),Z2273,Z2273⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z689,Z4988,Z689,Z689⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5472 u63 63) u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2484,Z6029,Z2484,Z2484⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z961,(R Z5118 u84 84),Z961,Z961⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z5655 u109 109),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2691,Z6988,Z2691,Z2691⟩⟩,⟨⟨(R u7 Z337 7),Z3868,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2162,Z5735,Z2162,Z2162⟩,⟨Z2852,(R Z7689 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4731 u63 63) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R Z5297 u63 63) u127 127),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2316,Z5812,Z2316,Z2316⟩,Z3071⟩,⟨⟨(R u7 Z723 7),Z5006,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1740,Z5496,Z1740,Z1740⟩,⟨(R u57 Z2522 57),(R Z6553 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3733,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u29 29),(R Z5136 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1971 u104 104),Z5674,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2718 u84 84),(R Z7217 u28 28),(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4167 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1210,(R Z5239 u109 109),Z1210,Z1210⟩,⟨(R Z2213 u35 35),Z5754,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u40 Z2888 40),(R Z7739 u28 28),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u76 Z593 76),Z4924,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1582 93),Z5434,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u126 Z2386 126),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u62 Z3182 62)⟩,⟨⟨(R Z779 u12 12),Z5022,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1761,Z5596,Z1761,Z1761⟩,⟨(R Z2585 u18 18),Z6775,(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3469⟩⟩,⟨⟨⟨Z267,Z3778,Z267,Z267⟩,⟨(R Z1098 u18 18),(R Z5153 u84 84),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5697 u63 63) u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2772,(R Z7444 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4343,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1341,Z5258,Z1341,Z1341⟩,⟨Z2243,Z5771,Z2243,Z2243⟩,⟨(R u57 Z2936 57),Z7792,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z653,Z4956,Z653,Z653⟩,⟨Z1649,(R (R Z5453 u63 63) u127 127),Z1649,Z1649⟩,⟨Z2432,(R (R Z5856 u63 63) u127 127),Z2432,Z2432⟩,(R Z3315 u127 127)⟩,⟨⟨Z804,Z5044,Z804,Z804⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5616 u63 63) u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u99 Z2645 99),(R Z6844 u28 28),(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3617,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z919,(R Z5089 u84 84),Z919,Z919⟩,⟨(R Z1870 u104 104),Z5640,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2676,Z6898,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z316 7),Z3830,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R Z5179 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),Z5721,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2816 126),(R Z7595 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z518 u12 12),Z4663,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1393 u89 89),Z5281,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u76 Z2277 76),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z702 u94 94),Z4992,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1712,Z5477,Z1712,Z1712⟩,⟨Z2493,Z6059,Z2493,Z2493⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5123 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R (R Z1923 u69 69) u109 109),Z5660,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨Z2697,(R Z6997 u28 28),Z2697,Z2697⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z3876,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1191,Z5212,Z1191,Z1191⟩,⟨Z2173,Z5739,Z2173,Z2173⟩,⟨Z2858,(R Z7695 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u76 Z581 76),(R Z4910 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 Z1515 62),(R (R Z5302 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2321,(R Z5817 u109 109),Z2321,Z2321⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u71 Z739 71),Z5010,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,(R (R Z5502 u63 63) u127 127),Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z6716,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3428⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3739,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1056,(R Z5141 u84 84),Z1056,Z1056⟩,⟨Z1975,(R (R Z5679 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2741,(R Z7249 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1223,Z5243,Z1223,Z1223⟩,⟨Z2221,Z5759,Z2221,Z2221⟩,⟨Z2909,(R Z7745 u28 28),Z2909,Z2909⟩⟩,⟨⟨(R u76 Z597 76),Z4928,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1604 u127 127),Z5439,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2393 126),Z5841,(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R u62 Z3193 62)⟩,⟨⟨Z788,(R (R Z5028 u63 63) u127 127),Z788,Z788⟩,⟨(R u99 Z1792 99),Z5602,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u82 Z2602 82),Z6806,(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3475⟩⟩,⟨⟨⟨Z287,Z3784,Z287,Z287⟩,⟨(R Z1102 u18 18),(R Z5158 u84 84),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u40 Z2035 40),Z5702,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u62 Z2781 62),(R Z7451 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4367 u63 63) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1363 u28 28),Z5262,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2248,Z5775,Z2248,Z2248⟩,⟨(R u57 Z2941 57),Z7837,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z663,Z4960,Z663,Z663⟩,⟨(R Z1655 u94 94),Z5457,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2450 u109 109) u127 127),Z5860,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3322⟩,⟨⟨(R Z833 u18 18),Z5051,(R Z833 u18 18),(R Z833 u18 18)⟩,⟨(R u40 Z1829 40),Z5622,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u99 Z2651 99),Z6857,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,(R Z5095 u84 84),Z932,Z932⟩,⟨Z1888,(R (R Z5646 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2680,(R Z6961 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z322 71),Z3858,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R Z5183 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2125 121),(R Z5725 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2826,(R Z7633 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u76 Z526 76),Z4683,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u76 Z1426 76),(R Z5286 u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2283 76),Z5800,(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z707 7),Z4998,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,(R Z5482 u109 109),Z1726,Z1726⟩,⟨Z2503,Z6407,Z2503,Z2503⟩,Z3382⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3713,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z980,(R Z5127 u84 84),Z980,Z980⟩,⟨(R u40 Z1935 40),(R Z5664 u109 109),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2704,Z7023,Z2704,Z2704⟩⟩,⟨⟨(R u71 Z361 71),Z3881,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1197,Z5216,Z1197,Z1197⟩,⟨(R Z2185 u122 122),Z5744,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2873 u127 127),Z7727,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4914 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1558,Z5307,Z1558,Z1558⟩,⟨(R u62 Z2356 62),(R Z5824 u109 109),(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R Z3118 u122 122)⟩,⟨⟨(R u71 Z746 71),Z5014,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1752,Z5587,Z1752,Z1752⟩,⟨(R u121 Z2550 121),Z6725,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3445⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3756,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u93 Z1067 93),(R Z5145 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5688,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2757,(R Z7322 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z428 65),Z4217,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1230 u84 84),Z5247,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2228,(R Z5763 u109 109),Z2228,Z2228⟩,⟨Z2922,(R Z7757 u28 28),Z2922,Z2922⟩⟩,⟨⟨Z621,Z4932,Z621,Z621⟩,⟨(R (R Z1628 u28 28) u64 64),Z5443,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2402,(R (R Z5846 u63 63) u127 127),Z2402,Z2402⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z795 76),(R Z5033 u109 109),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u99 Z1797 99),(R (R Z5607 u63 63) u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2620,Z6817,Z2620,Z2620⟩,Z3501⟩⟩,⟨⟨⟨Z291,Z3803,Z291,Z291⟩,⟨(R u82 Z1109 82),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u40 Z2044 40),(R (R Z5706 u63 63) u127 127),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u62 Z2789 62),Z7465,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u76 Z481 76),Z4485,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1373,Z5266,Z1373,Z1373⟩,⟨Z2256,Z5779,Z2256,Z2256⟩,(R u57 Z2946 57)⟩,⟨⟨Z676,Z4980,Z676,Z676⟩,⟨(R u1 Z1666 1),Z5464,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,(R (R Z5865 u63 63) u127 127),Z2454,Z2454⟩,Z3328⟩,⟨⟨(R u65 Z849 65),(R (R Z5056 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,(R Z5626 u109 109),Z1834,Z1834⟩,⟨(R u99 Z2659 99),Z6879,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 (R u82 Z899 82) 90),(R Z5066 u84 84),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u99 Z1846 99),Z5632,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2669,Z6889,Z2669,Z2669⟩⟩,⟨⟨(R Z296 u69 69),Z3811,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1129,(R Z5172 u84 84),Z1129,Z1129⟩,⟨(R u40 Z2055 40),Z5713,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u126 Z2803 126),(R Z7578 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u90 Z486 90),Z4567,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1384,Z5272,Z1384,Z1384⟩,⟨Z2270,(R (R Z5785 u63 63) u127 127),Z2270,Z2270⟩,(R u121 Z2961 121)⟩,⟨⟨Z683,Z4985,Z683,Z683⟩,⟨(R u65 Z1694 65),Z5469,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u40 Z2472 40),(R (R Z5870 u63 63) u127 127),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3677,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,(R Z5115 u84 84),Z943,Z943⟩,⟨Z1900,(R (R Z5651 u63 63) u127 127),Z1900,Z1900⟩,⟨Z2685,Z6976,Z2685,Z2685⟩⟩,⟨⟨Z334,Z3863,Z334,Z334⟩,⟨(R u71 Z1169 71),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2157,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2157,Z2157⟩,⟨(R Z2849 u63 63),(R Z7651 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4719 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5293,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u76 Z2288 76),Z5808,(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z719 7),Z5003,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,(R (R Z5493 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u57 Z2509 57),(R Z6495 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3390⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3725,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1023,(R Z5133 u84 84),Z1023,Z1023⟩,⟨Z1957,Z5670,Z1957,Z1957⟩,⟨(R Z2715 u84 84),Z7127,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4119 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1205,Z5236,Z1205,Z1205⟩,⟨Z2196,Z5750,Z2196,Z2196⟩,⟨Z2878,(R Z7735 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z590 76),(R Z4919 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5312 u63 63) u127 127),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u62 Z2365 62),(R Z5833 u109 109),(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z768,Z5019,Z768,Z768⟩,⟨Z1758,Z5593,Z1758,Z1758⟩,⟨Z2581,Z6764,Z2581,Z2581⟩,Z3452⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3763,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1084,(R Z5150 u84 84),Z1084,Z1084⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5694,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R Z2769 u125 125),(R Z7413 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z458,Z4243,Z458,Z458⟩,⟨(R u57 Z1251 57),Z5255,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u99 Z2235 99),Z5768,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R Z2929 u104 104),(R Z7767 u28 28),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u93 Z637 93),Z4953,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1638,Z5450,Z1638,Z1638⟩,⟨Z2423,(R (R Z5852 u63 63) u127 127),Z2423,Z2423⟩,(R u126 Z3304 126)⟩,⟨⟨(R u76 Z801 76),Z5039,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u99 Z1808 99),Z5613,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u99 Z2642 99),(R Z6839 u28 28),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z5070 u84 84),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u99 Z1853 99),(R (R Z5637 u63 63) u127 127),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2673,Z6893,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z309 7),Z3825,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R Z5176 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R Z5717 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2812 126),(R Z7591 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4645 u63 63) u109 109) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1389 u89 89),(R (R Z5276 u63 63) u127 127),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2274,(R Z5790 u109 109),Z2274,Z2274⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z696,Z4989,Z696,Z696⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5473 u109 109),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2486,Z6031,Z2486,Z2486⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3692,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5120 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1920 u69 69),Z5656,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2693,Z6990,Z2693,Z2693⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z3873,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u71 Z1175 71),Z5209,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,Z5736,Z2164,Z2164⟩,⟨Z2854,(R Z7691 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u76 Z578 76),(R Z4904 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5299,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2318,(R (R Z5813 u63 63) u127 127),Z2318,Z2318⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z725 7),Z5007,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1741,(R (R Z5498 u63 63) u127 127),Z1741,Z1741⟩,⟨(R u121 Z2535 121),(R Z6555 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3735,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1051 93),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1972 u104 104),Z5676,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2719,Z7225,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z392 1),(R Z4177 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,Z5240,Z1212,Z1212⟩,⟨Z2216,Z5755,Z2216,Z2216⟩,⟨(R u40 Z2890 40),(R Z7740 u28 28),(R u40 Z2890 40),(R u40 Z2890 40)⟩⟩,⟨⟨(R u76 Z594 76),Z4925,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1585,Z5436,Z1585,Z1585⟩,⟨(R u126 Z2388 126),Z5838,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u62 Z3183 62)⟩,⟨⟨(R Z780 u12 12),Z5023,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1762,(R (R Z5597 u63 63) u127 127),Z1762,Z1762⟩,⟨(R Z2586 u18 18),Z6780,(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3470⟩⟩,⟨⟨⟨Z268,Z3780,Z268,Z268⟩,⟨(R Z1099 u18 18),(R Z5154 u84 84),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5699,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u62 Z2774 62),(R Z7445 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u76 Z470 76),Z4347,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1353,Z5259,Z1353,Z1353⟩,⟨Z2244,Z5772,Z2244,Z2244⟩,⟨(R u57 Z2938 57),Z7804,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z654,Z4957,Z654,Z654⟩,⟨Z1652,Z5454,Z1652,Z1652⟩,⟨Z2434,Z5857,Z2434,Z2434⟩,Z3317⟩,⟨⟨Z808,(R (R Z5046 u63 63) u127 127),Z808,Z808⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5618,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2646,(R Z6845 u28 28),Z2646,Z2646⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z922,(R Z5091 u84 84),Z922,Z922⟩,⟨Z1871,(R (R Z5642 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2677,Z6899,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z317 7),Z3835,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z5180 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z5722,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z2818 126),(R Z7596 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z519,Z4667,Z519,Z519⟩,⟨(R u90 Z1421 90),Z5282,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u76 Z2278 76),Z5796,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z703 u94 94),Z4993,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1714,Z5478,Z1714,Z1714⟩,⟨Z2499,(R Z6063 u28 28),Z2499,Z2499⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z969 u67 67),(R Z5124 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1924,Z5661,Z1924,Z1924⟩,⟨Z2698,(R Z6999 u28 28),Z2698,Z2698⟩⟩,⟨⟨(R u7 Z342 7),Z3877,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1193,Z5213,Z1193,Z1193⟩,⟨Z2177,Z5740,Z2177,Z2177⟩,⟨Z2863,(R Z7696 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u76 Z582 76),(R Z4911 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 Z1516 62),Z5303,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2348,(R Z5819 u109 109),Z2348,Z2348⟩,Z3102⟩,⟨⟨(R u71 Z740 71),(R (R Z5011 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1749,(R (R Z5505 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u121 Z2544 121),Z6718,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3430⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3741,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1058 93),(R Z5142 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1976 u104 104),(R Z5683 u109 109),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2743,(R Z7253 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z418 65),Z4193,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,Z5244,Z1224,Z1224⟩,⟨(R u99 Z2223 99),(R (R Z5760 u63 63) u127 127),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2911,(R Z7746 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u76 Z598 76),(R Z4929 u109 109),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1606,Z5440,Z1606,Z1606⟩,⟨(R u126 Z2394 126),(R (R Z5842 u63 63) u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u76 Z790 76),(R Z5029 u109 109),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u99 Z1793 99),Z5603,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u82 Z2605 82),(R Z6808 u28 28),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3479⟩⟩,⟨⟨⟨Z288,Z3789,Z288,Z288⟩,⟨(R u82 Z1103 82),(R Z5160 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u40 Z2038 40),Z5703,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u62 Z2783 62),(R Z7452 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z4467 u63 63) u127 127),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R Z1364 u28 28),Z5263,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2250,Z5776,Z2250,Z2250⟩,⟨(R u57 Z2942 57),Z7849,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z666,Z4961,Z666,Z666⟩,⟨(R Z1656 u94 94),Z5458,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5861 u63 63) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3323⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z5053 u63 63) u127 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u40 Z1830 40),Z5623,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u99 Z2655 99),Z6859,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,(R Z5096 u84 84),Z935,Z935⟩,⟨Z1893,Z5647,Z1893,Z1893⟩,⟨Z2681,Z6963,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z330 71),Z3859,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R Z5184 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2131 u109 109),(R Z5726 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2828,Z7641,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4689 u63 63) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1427,(R Z5288 u109 109),Z1427,Z1427⟩,⟨(R u76 Z2284 76),(R (R Z5801 u63 63) u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z710 7),Z4999,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1727,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1727,Z1727⟩,⟨(R Z2504 u104 104),(R Z6409 u28 28),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,(R Z5128 u84 84),Z989,Z989⟩,⟨(R u40 Z1936 40),Z5665,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2706,Z7025,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z362 71),Z4055,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1198,Z5218,Z1198,Z1198⟩,⟨(R Z2186 u122 122),(R (R Z5746 u63 63) u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2874,Z7728,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z586 76),(R Z4915 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1559,Z5308,Z1559,Z1559⟩,⟨(R u62 Z2358 62),(R Z5825 u109 109),(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u71 Z748 71),Z5015,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1753,Z5588,Z1753,Z1753⟩,⟨(R u121 Z2551 121),Z6727,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3446⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3757,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1072 u69 69),(R Z5146 u84 84),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5689,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2758,(R Z7343 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u65 Z431 65),(R Z4221 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1231 u84 84),Z5248,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u99 Z2230 99),(R Z5764 u109 109),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z2925 u104 104),(R Z7763 u28 28),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R Z625 u29 29),Z4933,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5444,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2405,Z5848,Z2405,Z2405⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u99 Z1799 99),Z5608,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2634 u35 35),(R Z6819 u28 28),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3503⟩⟩,⟨⟨⟨Z292,Z3805,Z292,Z292⟩,⟨(R u82 Z1114 82),(R (R Z5165 u84 84) u109 109),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u40 Z2047 40),(R (R Z5707 u63 63) u127 127),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u62 Z2790 62),Z7466,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4487,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1374,(R (R Z5267 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2259,Z5780,Z2259,Z2259⟩,(R u57 Z2947 57)⟩,⟨⟨Z677,Z4981,Z677,Z677⟩,⟨(R u1 Z1668 1),(R Z5465 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u40 Z2459 40),Z5866,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3333⟩,⟨⟨(R u65 Z853 65),(R Z5058 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z1835 40),(R Z5627 u109 109),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2661,Z6884,Z2661,Z2661⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3609,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z5067 u84 84),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u99 Z1847 99),Z5633,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2670,Z6890,Z2670,Z2670⟩⟩,⟨⟨(R Z298 u69 69),Z3822,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1132 7),(R Z5173 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 Z2056 40),Z5714,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u126 Z2806 126),Z7586,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z493,(R (R Z4587 u63 63) u127 127),Z493,Z493⟩,⟨Z1385,Z5273,Z1385,Z1385⟩,⟨Z2271,Z5786,Z2271,Z2271⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨Z685,Z4986,Z685,Z685⟩,⟨(R u65 Z1695 65),Z5470,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2477 u64 64),(R (R Z5871 u63 63) u127 127),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3353⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3689,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z954,(R Z5116 u84 84),Z954,Z954⟩,⟨Z1903,(R (R Z5652 u63 63) u127 127),Z1903,Z1903⟩,⟨Z2686,Z6980,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z335 7),Z3864,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z5190 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2159,Z5732,Z2159,Z2159⟩,⟨(R Z2850 u63 63),Z7676,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4727 u63 63) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1439 76),Z5294,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2289,(R (R Z5810 u63 63) u127 127),Z2289,Z2289⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z720 7),(R Z5004 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1736,Z5494,Z1736,Z1736⟩,⟨(R u57 Z2512 57),Z6527,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1044 u29 29),(R Z5134 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1959,(R (R Z5671 u63 63) u127 127),Z1959,Z1959⟩,⟨(R Z2716 u84 84),Z7168,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4151 u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1206,Z5237,Z1206,Z1206⟩,⟨(R Z2210 u35 35),(R (R Z5751 u63 63) u127 127),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u40 Z2884 40),(R Z7737 u28 28),(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u76 Z591 76),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u93 Z1580 93),Z5432,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u62 Z2367 62),(R (R (R Z5834 u63 63) u109 109) u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z774,(R (R Z5020 u63 63) u127 127),Z774,Z774⟩,⟨Z1759,Z5594,Z1759,Z1759⟩,⟨(R Z2582 u18 18),Z6766,(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3456⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3775,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1092,(R Z5151 u84 84),Z1092,Z1092⟩,⟨(R u71 Z2018 71),Z5695,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2770 u125 125),(R Z7434 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4249 u63 63) u127 127),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5256,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2238,Z5769,Z2238,Z2238⟩,⟨(R Z2930 u104 104),(R Z7768 u28 28),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z4954,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1639,Z5451,Z1639,Z1639⟩,⟨(R Z2426 u63 63),Z5854,(R Z2426 u63 63),(R Z2426 u63 63)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u76 Z802 76),(R (R Z5041 u63 63) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5614,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2643,(R Z6840 u28 28),Z2643,Z2643⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u82 Z913 82) u84 84),(R Z5071 u84 84),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u99 Z1854 99),Z5638,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2674,Z6895,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z314 7),Z3827,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z5718,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2813 126),(R Z7593 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4647 u63 63) u109 109) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1390 u89 89),Z5278,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u76 Z2275 76),(R Z5792 u109 109),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3018⟩,⟨⟨(R Z699 u94 94),(R (R Z4990 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1703 65),Z5474,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2487,Z6043,Z2487,Z2487⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3694,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5121 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R Z1921 u69 69) u109 109),Z5657,(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨Z2694,(R Z6993 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z339 7),Z3874,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,Z5210,Z1182,Z1182⟩,⟨Z2167,(R (R Z5737 u63 63) u127 127),Z2167,Z2167⟩,⟨Z2855,(R Z7693 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z579 76),(R Z4908 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5300,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2319,(R (R Z5815 u63 63) u127 127),Z2319,Z2319⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z733 71),Z5008,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,Z5499,Z1743,Z1743⟩,⟨(R u121 Z2538 121),(R Z6565 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3737,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1053,(R Z5138 u84 84),Z1053,Z1053⟩,⟨(R Z1973 u104 104),Z5677,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2735,(R Z7238 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u1 Z398 1),(R Z4179 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1217,Z5241,Z1217,Z1217⟩,⟨(R u99 Z2217 99),Z5757,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u40 Z2897 40),(R Z7742 u28 28),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R u76 Z595 76),Z4926,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1590 93),Z5437,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 Z2390 126),Z5839,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u62 Z3191 62)⟩,⟨⟨(R Z783 u12 12),Z5025,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1763,(R Z5600 u109 109),Z1763,Z1763⟩,⟨(R u82 Z2590 82),(R Z6783 u28 28),(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3471⟩⟩,⟨⟨⟨Z269,Z3782,Z269,Z269⟩,⟨Z1100,(R Z5155 u84 84),Z1100,Z1100⟩,⟨(R u71 Z2023 71),Z5700,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2777 62),(R Z7449 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u90 Z472 90),Z4359,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1355,(R Z5260 u109 109),Z1355,Z1355⟩,⟨Z2245,(R (R Z5773 u63 63) u127 127),Z2245,Z2245⟩,⟨(R u57 Z2939 57),Z7812,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z655,(R Z4958 u109 109),Z655,Z655⟩,⟨(R Z1653 u94 94),Z5455,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2448 u109 109) u127 127),Z5858,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3318⟩,⟨⟨Z811,Z5048,Z811,Z811⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5619,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u99 Z2647 99),(R Z6846 u28 28),(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,(R Z5092 u84 84),Z924,Z924⟩,⟨Z1879,Z5643,Z1879,Z1879⟩,⟨Z2678,Z6900,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z320 71),Z3840,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5181 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z5723,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2821,Z7627,Z2821,Z2821⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4671 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5283,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2279,Z5798,Z2279,Z2279⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z704 u94 94),(R Z4994 u109 109),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1723,(R (R Z5480 u63 63) u127 127),Z1723,Z1723⟩,⟨(R Z2501 u104 104),Z6087,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z976,(R Z5125 u84 84),Z976,Z976⟩,⟨(R u40 Z1925 40),(R (R Z5662 u63 63) u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2700,(R Z7000 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z3878,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1194,(R Z5214 u109 109),Z1194,Z1194⟩,⟨Z2180,Z5741,Z2180,Z2180⟩,⟨Z2864,Z7710,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z583 76),(R Z4912 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u62 Z1520 62),Z5304,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2351 62),(R Z5821 u109 109),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3105⟩,⟨⟨(R u71 Z742 71),Z5012,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1750,(R (R Z5507 u63 63) u127 127),Z1750,Z1750⟩,⟨(R u121 Z2547 121),(R Z6721 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3441⟩⟩,⟨⟨⟨Z164,Z3750,Z164,Z164⟩,⟨(R u93 Z1060 93),(R Z5143 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1977,(R Z5685 u109 109),Z1977,Z1977⟩,⟨Z2744,(R Z7255 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u65 Z422 65),Z4195,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1228,Z5245,Z1228,Z1228⟩,⟨(R u99 Z2224 99),(R Z5761 u109 109),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2913,(R Z7747 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z599,Z4930,Z599,Z599⟩,⟨Z1614,Z5441,Z1614,Z1614⟩,⟨(R Z2396 u109 109),Z5843,(R Z2396 u109 109),(R Z2396 u109 109)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u76 Z791 76),(R Z5030 u109 109),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u99 Z1794 99),Z5604,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R Z2607 u122 122),Z6812,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3498⟩⟩,⟨⟨⟨Z289,Z3799,Z289,Z289⟩,⟨Z1105,(R Z5161 u84 84),Z1105,Z1105⟩,⟨(R u40 Z2041 40),(R (R Z5704 u63 63) u127 127),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u62 Z2786 62),Z7457,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u76 Z479 76),Z4469,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1365 u28 28),Z5264,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2253,Z5777,Z2253,Z2253⟩,⟨(R u57 Z2943 57),Z7851,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z667,(R (R Z4965 u63 63) u127 127),Z667,Z667⟩,⟨(R Z1658 u94 94),Z5461,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2452 u127 127),(R (R Z5862 u63 63) u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3324⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5054,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u40 Z1831 40),(R (R Z5624 u63 63) u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u99 Z2656 99),Z6861,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z938,(R Z5097 u84 84),Z938,Z938⟩,⟨Z1894,Z5648,Z1894,Z1894⟩,⟨Z2682,Z6965,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z331 71),Z3860,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R Z5185 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,(R Z5728 u109 109),Z2136,Z2136⟩,⟨Z2829,(R Z7643 u28 28),Z2829,Z2829⟩⟩,⟨⟨Z535,(R (R Z4691 u63 63) u127 127),Z535,Z535⟩,⟨(R u76 Z1430 76),(R Z5289 u109 109),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2285,Z5804,Z2285,Z2285⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z713 7),Z5000,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,Z5488,Z1729,Z1729⟩,⟨(R Z2505 u104 104),(R Z6411 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z992 u18 18) u28 28),(R (R Z5130 u84 84) u109 109),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R u40 Z1937 40),Z5667,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2709,Z7032,Z2709,Z2709⟩⟩,⟨⟨(R u71 Z363 71),Z4099,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1199,Z5219,Z1199,Z1199⟩,⟨(R Z2187 u122 122),Z5747,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2875 u127 127),Z7729,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4916 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1574 u29 29),(R (R Z5309 u63 63) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u62 Z2360 62),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u71 Z749 71),Z5016,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,Z5589,Z1754,Z1754⟩,⟨Z2556,Z6748,Z2556,Z2556⟩,Z3447⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3759,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1076,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z5691,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2761,(R Z7353 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R Z436 u89 89),(R Z4223 u109 109),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1233 u84 84),Z5249,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u99 Z2232 99),(R Z5765 u109 109),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2926,(R Z7764 u28 28),Z2926,Z2926⟩⟩,⟨⟨Z626,Z4934,Z626,Z626⟩,⟨(R Z1630 u64 64),Z5445,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2406,(R (R Z5849 u63 63) u127 127),Z2406,Z2406⟩,(R u126 Z3301 126)⟩,⟨⟨(R u76 Z797 76),Z5036,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u99 Z1802 99),Z5610,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2635,Z6828,Z2635,Z2635⟩,Z3505⟩⟩,⟨⟨⟨Z293,Z3806,Z293,Z293⟩,⟨(R u82 Z1115 82),(R (R Z5166 u84 84) u109 109),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u40 Z2052 40),(R Z5709 u109 109),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u62 Z2792 62),Z7483,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4511 u63 63) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1375,Z5268,Z1375,Z1375⟩,⟨(R Z2264 u12 12),(R (R Z5782 u63 63) u127 127),(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R u57 Z2948 57)⟩,⟨⟨Z679,Z4982,Z679,Z679⟩,⟨(R u1 Z1669 1),Z5466,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2461,(R (R Z5867 u63 63) u127 127),Z2461,Z2461⟩,Z3335⟩,⟨⟨(R u65 Z856 65),(R Z5060 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 Z1836 40),(R Z5628 u109 109),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2666,Z6885,Z2666,Z2666⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3610,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z5068 u84 84),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u99 Z1848 99),Z5634,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2671,(R Z6891 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z304 7),Z3823,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R Z5174 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z5715,Z2083,Z2083⟩,⟨(R u126 Z2807 126),(R Z7588 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z505,(R (R Z4619 u63 63) u127 127),Z505,Z505⟩,⟨Z1386,Z5274,Z1386,Z1386⟩,⟨(R u76 Z2272 76),(R (R Z5787 u63 63) u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z687,Z4987,Z687,Z687⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5471,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2481,(R (R Z5872 u63 63) u127 127),Z2481,Z2481⟩,Z3355⟩⟩,⟨⟨⟨Z35,Z3690,Z35,Z35⟩,⟨Z958,(R Z5117 u84 84),Z958,Z958⟩,⟨Z1909,Z5654,Z1909,Z1909⟩,⟨Z2689,Z6984,Z2689,Z2689⟩⟩,⟨⟨(R u7 Z336 7),Z3866,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2161,Z5734,Z2161,Z2161⟩,⟨(R Z2851 u63 63),(R Z7688 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4729 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u93 Z1487 93),Z5295,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2310,Z5811,Z2310,Z2310⟩,(R Z3069 u127 127)⟩,⟨⟨(R u7 Z722 7),Z5005,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1739,Z5495,Z1739,Z1739⟩,⟨(R u57 Z2518 57),Z6529,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3415⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3732,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1046,(R Z5135 u84 84),Z1046,Z1046⟩,⟨Z1969,Z5673,Z1969,Z1969⟩,⟨(R Z2717 u84 84),(R Z7192 u28 28),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨Z387,(R Z4155 u84 84),Z387,Z387⟩,⟨Z1207,Z5238,Z1207,Z1207⟩,⟨Z2212,(R (R Z5752 u63 63) u127 127),Z2212,Z2212⟩,⟨Z2885,(R Z7738 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z592 76),Z4922,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u93 Z1581 93),Z5433,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u62 Z2368 62),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R u62 Z3181 62)⟩,⟨⟨Z778,(R Z5021 u109 109),Z778,Z778⟩,⟨Z1760,Z5595,Z1760,Z1760⟩,⟨(R Z2584 u18 18),(R Z6769 u28 28),(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3458⟩⟩,⟨⟨⟨Z247,Z3776,Z247,Z247⟩,⟨(R Z1097 u18 18),(R Z5152 u84 84),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u71 Z2019 71),Z5696,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2771 u125 125),Z7440,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4251 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5257 u63 63) u127 127),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2242,Z5770,Z2242,Z2242⟩,⟨(R u57 Z2935 57),Z7791,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z652,Z4955,Z652,Z652⟩,⟨Z1640,Z5452,Z1640,Z1640⟩,⟨(R Z2427 u63 63),Z5855,(R Z2427 u63 63),(R Z2427 u63 63)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z803 76),Z5043,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5615,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2644,(R Z6842 u28 28),Z2644,Z2644⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3616,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R (R (R Z5072 u63 63) u84 84) u127 127),Z917,Z917⟩,⟨Z1860,Z5639,Z1860,Z1860⟩,⟨Z2675,Z6897,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z315 7),Z3829,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R Z5178 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2099 57),Z5719,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z2815 126),(R Z7594 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z517 u12 12),Z4651,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1391 u89 89),Z5279,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2276,(R Z5794 u109 109),Z2276,Z2276⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z701 u94 94),Z4991,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1704 65),Z5475,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2490,Z6057,Z2490,Z2490⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5122 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z1922 u69 69) u109 109),Z5659,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2695,(R Z6995 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z340 7),Z3875,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1187,Z5211,Z1187,Z1187⟩,⟨Z2171,Z5738,Z2171,Z2171⟩,⟨Z2857,(R Z7694 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u76 Z580 76),(R Z4909 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5301,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2320,(R (R Z5816 u63 63) u127 127),Z2320,Z2320⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z736 71),Z5009,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1744,Z5500,Z1744,Z1744⟩,⟨(R u121 Z2541 121),Z6713,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3427⟩⟩,⟨⟨⟨Z141,Z3738,Z141,Z141⟩,⟨(R u93 Z1054 93),(R Z5139 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1974 u104 104),Z5678,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2740,(R Z7248 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4185 u63 63) u84 84) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1222,Z5242,Z1222,Z1222⟩,⟨(R u99 Z2220 99),Z5758,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R Z2900 u64 64),(R Z7744 u28 28),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u76 Z596 76),Z4927,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u93 Z1591 93),Z5438,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 Z2391 126),Z5840,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u76 Z785 76),Z5026,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1764,Z5601,Z1764,Z1764⟩,⟨(R u82 Z2599 82),Z6792,(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3472⟩⟩,⟨⟨⟨Z270,Z3783,Z270,Z270⟩,⟨(R Z1101 u18 18),(R (R (R Z5156 u63 63) u84 84) u127 127),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u40 Z2032 40),(R (R Z5701 u63 63) u127 127),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u62 Z2780 62),(R Z7450 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z473,(R (R Z4365 u63 63) u127 127),Z473,Z473⟩,⟨Z1358,Z5261,Z1358,Z1358⟩,⟨Z2247,Z5774,Z2247,Z2247⟩,⟨(R u57 Z2940 57),Z7813,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z656,Z4959,Z656,Z656⟩,⟨(R Z1654 u94 94),(R Z5456 u109 109),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2449 u109 109),(R (R Z5859 u63 63) u127 127),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3319⟩,⟨⟨(R u1 Z823 1),(R (R Z5050 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,Z5621,Z1818,Z1818⟩,⟨(R u99 Z2649 99),(R Z6847 u28 28),(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,(R Z5093 u84 84),Z926,Z926⟩,⟨Z1885,Z5644,Z1885,Z1885⟩,⟨Z2679,Z6942,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z321 71),Z3854,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2123 121),(R (R Z5724 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2825,Z7628,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z523 76),Z4681,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u90 Z1424 90),(R (R Z5284 u63 63) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u76 Z2281 76),Z5799,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u57 Z3033 57)⟩,⟨⟨Z705,Z4995,Z705,Z705⟩,⟨Z1724,(R Z5481 u109 109),Z1724,Z1724⟩,⟨(R Z2502 u104 104),Z6095,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z977,(R (R (R Z5126 u63 63) u84 84) u127 127),Z977,Z977⟩,⟨(R u40 Z1928 40),Z5663,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2703,Z7012,Z2703,Z2703⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z3879,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1195,Z5215,Z1195,Z1195⟩,⟨(R Z2183 u122 122),(R (R Z5742 u63 63) u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2872 u127 127),Z7711,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4913 u84 84) u109 109),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1553,(R (R Z5306 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u62 Z2354 62),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3117⟩,⟨⟨(R u71 Z745 71),(R Z5013 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1751,(R (R Z5508 u63 63) u127 127),Z1751,Z1751⟩,⟨(R u121 Z2548 121),Z6723,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3443⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3754,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1064 93),(R Z5144 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2745,(R Z7256 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z424 65),Z4209,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1229 u84 84),(R (R Z5246 u63 63) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u99 Z2226 99),(R Z5762 u109 109),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z2917,(R Z7756 u28 28),Z2917,Z2917⟩⟩,⟨⟨(R Z620 u29 29),Z4931,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1620,(R (R Z5442 u63 63) u127 127),Z1620,Z1620⟩,⟨Z2401,Z5844,Z2401,Z2401⟩,(R u126 Z3202 126)⟩,⟨⟨Z794,(R Z5032 u109 109),Z794,Z794⟩,⟨(R u99 Z1796 99),Z5605,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2613,Z6814,Z2613,Z2613⟩,Z3500⟩⟩,⟨⟨⟨Z290,Z3801,Z290,Z290⟩,⟨(R u82 Z1108 82),(R Z5162 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u40 Z2042 40),Z5705,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u62 Z2787 62),Z7464,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4477,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1372,Z5265,Z1372,Z1372⟩,⟨Z2254,(R (R Z5778 u63 63) u127 127),Z2254,Z2254⟩,(R u57 Z2945 57)⟩,⟨⟨Z675,Z4979,Z675,Z675⟩,⟨Z1659,(R (R Z5463 u63 63) u127 127),Z1659,Z1659⟩,⟨(R (R Z2453 u109 109) u127 127),Z5863,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3326⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5055 u63 63) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1833,(R Z5625 u109 109),Z1833,Z1833⟩,⟨(R u99 Z2658 99),Z6878,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R Z5099 u84 84),Z940,Z940⟩,⟨Z1897,(R (R Z5649 u63 63) u127 127),Z1897,Z1897⟩,⟨Z2683,Z6967,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z332 71),Z3861,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2147,(R Z5729 u109 109),Z2147,Z2147⟩,⟨(R Z2847 u63 63),(R Z7648 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4707 u63 63) u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5290 u109 109),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u76 Z2286 76),Z5805,(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z714 7),(R (R Z5001 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1732,Z5489,Z1732,Z1732⟩,⟨(R Z2506 u104 104),Z6443,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3386⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3718,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z994 u18 18) u28 28),(R Z5131 u84 84),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R u40 Z1940 40),Z5668,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2713,Z7079,Z2713,Z2713⟩⟩,⟨⟨(R u71 Z365 71),Z4111,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1200,(R (R Z5221 u63 63) u127 127),Z1200,Z1200⟩,⟨(R Z2188 u122 122),Z5748,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2876 u127 127),Z7732,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4917 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1577 u29 29) u63 63),Z5310,(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R u62 Z2362 62),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R Z3121 u122 122)⟩,⟨⟨(R u71 Z751 71),Z5017,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,(R Z5590 u109 109),Z1755,Z1755⟩,⟨Z2560,Z6749,Z2560,Z2560⟩,Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3760,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5148 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2766 u125 125),(R Z7354 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z440,Z4227,Z440,Z440⟩,⟨(R Z1234 u84 84),Z5251,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u99 Z2233 99),(R Z5766 u109 109),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R Z2927 u104 104),(R Z7765 u28 28),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u93 Z628 93),Z4935,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5446 u109 109),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2408,Z5850,Z2408,Z2408⟩,(R u126 Z3302 126)⟩,⟨⟨Z799,Z5037,Z799,Z799⟩,⟨(R u99 Z1803 99),Z5611,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R Z2637 u35 35),(R Z6829 u28 28),(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3506⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3808,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u82 Z1121 82),(R (R Z5168 u84 84) u109 109),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u40 Z2053 40),Z5710,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2795,Z7484,Z2795,Z2795⟩⟩,⟨⟨Z484,(R (R Z4549 u63 63) u127 127),Z484,Z484⟩,⟨Z1376,Z5270,Z1376,Z1376⟩,⟨(R Z2267 u12 12),Z5783,(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R u121 Z2955 121)⟩,⟨⟨Z680,(R Z4983 u109 109),Z680,Z680⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5467,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u40 Z2463 40),(R (R Z5868 u63 63) u127 127),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3337⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z5063 u84 84),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u40 Z1837 40),(R Z5630 u109 109),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2667,Z6886,Z2667,Z2667⟩,Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41181 ok41181)
