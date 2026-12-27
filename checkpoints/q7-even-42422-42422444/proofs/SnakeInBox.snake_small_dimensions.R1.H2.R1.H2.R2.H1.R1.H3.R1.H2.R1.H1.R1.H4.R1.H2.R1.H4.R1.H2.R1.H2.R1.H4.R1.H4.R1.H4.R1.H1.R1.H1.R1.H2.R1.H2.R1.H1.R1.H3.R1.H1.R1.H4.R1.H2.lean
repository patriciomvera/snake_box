import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s31596 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441021) (lf 90117) (lf 90117)) (node (lf 88859811084653856798556166) (lf 1008923970718318632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162629) (lf 9150621008329054142554) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194667) (lf 7453367393773962166294) (lf 7584194667) (lf 7584194667))) (node (node (lf 9664798854) (lf 1080963975456096310) (lf 9664798854) (lf 9664798854)) (node (lf 7449485359) (lf 9150638997438796218412) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898670224) (lf 6051198663690790535176) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974931) (lf 828759099465662500) (lf 974931) (lf 974931))) (node (node (lf 7674638256168252833928) (lf 1053967666459263076) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639143) (lf 8634040099078023069754) (lf 12416639143) (lf 12416639143)) (node (lf 999919527894007962) (lf 7674755336560062316552) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293455) (lf 1044946177512521798) (lf 3293455) (lf 3293455))) (node (node (lf 10478164998019837231116) (lf 125351037042712) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 14161633475) (lf 1117010363385823304) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418382426180) (lf 7674737324360576057356) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3244363))) (node (node (node (lf 1204359) (lf 117657073008664) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1117021358502264872) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 9150639029324633423974) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177901) (lf 6493992588950267789338) (lf 16175177901) (lf 16175177901))) (node (node (lf 774698310208405636) (lf 981890281211904064) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695672361) (lf 1053942375476953142) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832672917) (lf 5903651732698609958920) (lf 14832672917) (lf 14832672917)) (node (lf 7986798679) (lf 1044931881713664038) (lf 7986798679) (lf 7986798679))) (node (node (lf 1243006692703223812) (lf 4832165912) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11585104750433446281242) (lf 9150666026733141884986) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 53332690034719) (lf 7674512144379207122956) (lf 53332690034719) (lf 53332690034719)) (lf 3277089)) (node (node (lf 1302679) (lf 1117010363385823256) (lf 1302679) (lf 1302679)) (node (lf 1026932878448541828) (lf 1080990361923141704) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 6125039689778361270292) (lf 1892455) (lf 1892455)) (lf 3277151))) (node (node (node (lf 4630683653) (lf 119855827861544) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695816810634) (lf 9150449846254446313516) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731143) (lf 101165808132128) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090799) (lf 6493992592248802672672) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302673) (lf 125353654517832) (lf 1302673) (lf 1302673)) (node (lf 1080969475564880044) (lf 9150593966940080570422) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122060220809414) (lf 828752500516749320) (lf 122060220809414) (lf 122060220809414)) (node (lf 958557) (lf 7305793452179133595690) (lf 958557) (lf 958557))) (node (node (lf 963857191810515078) (lf 1080958476085461016) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1581215) (lf 8265105220901695832128) (lf 1581215) (lf 1581215)) (node (lf 14967038111) (lf 6493947545257412608012) (lf 14967038111) (lf 14967038111)) (lf 3391789)) (node (node (lf 123158188531856) (lf 94562832187432) (lf 123158188531856) (lf 123158188531856)) (node (lf 4899528773) (lf 8855446073854818779212) (lf 4899528773) (lf 4899528773)) (node (lf 1071984270166999238) (lf 7674755343157132083220) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3391851))) (node (node (node (lf 581639) (lf 918828891312324652) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 8265105209906579554348) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843418129) (lf 999913474740699216) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074449) (lf 909828290536620064) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214731785) (lf 1117004867103031372) (lf 2214731785) (lf 2214731785)) (node (lf 12416606373) (lf 8486367067296275890234) (lf 12416606373) (lf 12416606373)) (node (lf 52232909840411) (lf 7453277314084833198088) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 936857586492899398) (lf 3482023) (lf 3482023))) (node (node (lf 6107389979) (lf 1008908577555300376) (lf 6107389979) (lf 6107389979)) (node (lf 12953460897) (lf 9150639008433912496192) (lf 12953460897) (lf 12953460897)) (node (lf 123709823778976) (lf 828752500785184780) (lf 123709823778976) (lf 123709823778976)) (lf 3350935)) (node (node (lf 8338730055520019054755) (lf 1116998268757737512) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206509478091) (lf 8412724221582542372950) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076604459) (lf 828752501456273430) (lf 61030076604459) (lf 61030076604459)) (lf 3359091)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 1117010363385823272) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301387) (lf 8855464099248444571744) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584194661) (lf 1044943975268007958) (lf 7584194661) (lf 7584194661))) (node (node (lf 352267) (lf 918836587893719098) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 8855274924974350483510) (lf 11879702699) (lf 11879702699)) (node (lf 1761491) (lf 8191020976244990836744) (lf 1761491) (lf 1761491)) (node (lf 811091) (lf 909828290805055524) (lf 811091) (lf 811091))) (node (node (lf 5570256915) (lf 1080990363466727526) (lf 5570256915) (lf 5570256915)) (node (lf 12282388631) (lf 8486484160886587736122) (lf 12282388631) (lf 12282388631)) (node (lf 761947) (lf 1044957168468213768) (lf 761947) (lf 761947)) (lf 3227927)) (node (node (lf 2214846487) (lf 136347495497752) (lf 2214846487) (lf 2214846487)) (node (lf 42336097181763) (lf 1053962166686400584) (lf 42336097181763) (lf 42336097181763)) (node (lf 128108474425541) (lf 5903633724897170210836) (lf 128108474425541) (lf 128108474425541)) (lf 3457357))) (node (node (node (lf 1335435) (lf 125353654517784) (lf 1335435) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 8855256905078282829868) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132620) (lf 666609718516678668) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855504637150434525356) (lf 6494019610548032061466) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 253969) (lf 112159246352456) (lf 253969) (lf 253969)) (node (lf 91880723694654925561987088) (lf 8855355989767643299894) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 120960373522580) (lf 7305604282303086018568) (lf 120960373522580) (lf 120960373522580)) (node (lf 206716307161204) (lf 936849888703545382) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 30238650343447) (lf 123151745089560) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550758555) (lf 1008911876090298432) (lf 12550758555) (lf 12550758555)) (node (lf 12913153249393756454942) (lf 5903633720499123699724) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3227943)) (node (node (lf 4362346521) (lf 1035951066443415576) (lf 4362346521) (lf 4362346521)) (node (lf 98531217785703672605851654) (lf 1117024657037197384) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400242012121219110) (lf 7305631310497920057364) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 125353654517800) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 1008900880974020652) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 1071944680097038368) (lf 14966989007) (lf 14966989007)) (node (lf 16040943847) (lf 828753601639006240) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433739) (lf 131950455947336) (lf 1433739) (lf 1433739)) (node (lf 1080969475564863632) (lf 9150611981338590085174) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 999917328870719638) (lf 1044925282630533128) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020074998952721350716) (lf 909828291610361904) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 18143619768341) (lf 918834384642424856) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499311) (lf 8265123235300205346880) (lf 1499311) (lf 1499311)) (node (lf 6510338081) (lf 7674539165976971395084) (lf 6510338081) (lf 6510338081)) (lf 3244337)) (node (node (lf 2886000675) (lf 1008906378532012072) (lf 2886000675) (lf 2886000675)) (node (lf 4899528713) (lf 9150611993433217990732) (lf 4899528713) (lf 4899528713)) (node (lf 1071983720075411622) (lf 828747003898052630) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539307))) (node (node (node (lf 1630343) (lf 1053936880133685292) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 8634058105779951190060) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298487312) (lf 5682227753418909384712) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507057856689) (lf 7674728328156437577760) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5436088337) (lf 1080981567373705302) (lf 5436088337) (lf 5436088337)) (node (lf 12349489316) (lf 963872580610621498) (lf 12349489316) (lf 12349489316)) (node (lf 104576584816600607743361050) (lf 891813890416492552) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211529) (lf 127556906319946) (lf 3211529) (lf 3211529))) (node (node (lf 120409073868947) (lf 963875879145439256) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 1008918473160097864) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 1044926382410612748) (lf 7181492323) (lf 7181492323)) (lf 3473729)) (node (node (lf 10773096719422698307588) (lf 123151745351720) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 120410416439491) (lf 9150611998930776129622) (lf 120410416439491) (lf 120410416439491)) (node (lf 109412288167125515646877738) (lf 7305658333195195957270) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 9328459800) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 1026943867054456872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 9150639026026098540640) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 6272613645666841002010) (lf 7315693613) (lf 7315693613))) (node (node (lf 1400971) (lf 1035930178205564986) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 8855301946572114755638) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 6124994647185017716744) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 7674737337554715590692) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 1080992562758418538) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 8855446063959214129210) (lf 16711622839) (lf 16711622839)) (node (lf 15101305051) (lf 6051198665889813790732) (lf 15101305051) (lf 15101305051)) (lf 3195163)) (node (node (lf 6375596055) (lf 1026932871938015256) (lf 6375596055) (lf 6375596055)) (node (lf 97926681079912863791333380) (lf 1035951066443415624) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132901) (lf 5903651739295679725588) (lf 130307766132901) (lf 130307766132901)) (lf 3244369))) (node (node (node (lf 1597603) (lf 94567328481320) (lf 1597603) (lf 1597603)) (node (lf 129204361732267) (lf 8043618180232095678508) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465227) (lf 792716005641420822) (lf 5436465227) (lf 5436465227)) (node (lf 61030076833871) (lf 7453277323980437848090) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 385035) (lf 117653516124171) (lf 385035) (lf 385035)) (node (lf 106114751783085) (lf 8634040096878999814198) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376054807) (lf 828750301493461000) (lf 6376054807) (lf 6376054807)) (node (lf 16712007864) (lf 1044943976341749798) (lf 16712007864) (lf 16712007864))) (node (node (lf 84022336846697872777953286) (lf 131948911853592) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 499771) (lf 1080969471201968192) (lf 499771) (lf 499771)) (node (lf 15101321435) (lf 828744804203675660) (lf 15101321435) (lf 15101321435)) (lf 3375401)) (node (node (lf 87046201075363972919787536) (lf 1053967664244621336) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 118211393151171) (lf 9150548943038434689100) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108608643239) (lf 1044926382947483668) (lf 128108608643239) (lf 128108608643239)) (lf 3457381))) (node (node (node (lf 13221601413) (lf 131950724382760) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 1080958476085690412) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 101166881873968) (lf 16040714443) (lf 16040714443)) (node (lf 16040911023) (lf 6494019613846566944800) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695879) (lf 136347495497739) (lf 1695879) (lf 1695879)) (node (lf 1532083) (lf 9150639002936354357302) (lf 1532083) (lf 1532083)) (node (lf 8120885321) (lf 7305658325498614562824) (lf 8120885321) (lf 8120885321)) (node (lf 1949918) (lf 7674737344151785357360) (lf 1949918) (lf 1949918))) (node (node (lf 2214797335) (lf 1026920777309929496) (lf 2214797335) (lf 2214797335)) (node (lf 1441187618913386528) (lf 8486511185782886891584) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12986944728738600452128) (lf 6493974566855176880140) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3424567)) (node (node (lf 11476967587) (lf 102259413696552) (lf 11476967587) (lf 11476967587)) (node (lf 5436416009) (lf 9150639015030982262860) (lf 5436416009) (lf 5436416009)) (node (lf 136905372803301) (lf 828750302432985110) (lf 136905372803301) (lf 136905372803301)) (lf 3309935))) (node (node (node (lf 79790579942186610048679940) (lf 100064618414134) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 792728653582860428) (lf 8855446056262632734764) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353741) (lf 6493884492663606050824) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919587504) (lf 7674755349754201849888) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879456909) (lf 1053962168632688730) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 1035930175722291258) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 7453367386077380771848) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 7453376426261984362564) (lf 3326217) (lf 3326217))) (node (node (lf 981886983751221386) (lf 1035933474257109016) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 6644359235) (lf 1080976068271767624) (lf 6644359235) (lf 6644359235)) (node (lf 15369789603) (lf 828759097855049740) (lf 15369789603) (lf 15369789603)) (lf 3227973)) (node (node (lf 11611185285) (lf 131948912115752) (lf 11611185285) (lf 11611185285)) (node (lf 8634058124478226456714) (lf 9150639020528540401750) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411765419) (lf 828755799991205910) (lf 131407411765419) (lf 131407411765419)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 9060286488) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 1117015860944044072) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 8855491123045232099428) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726093) (lf 7305631313796454940698) (lf 15906726093) (lf 15906726093))) (node (node (lf 81000834017446539126980612) (lf 1116994971498381370) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 981884780365283382) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 7305586267904576503816) (lf 14698569875) (lf 14698569875)) (node (lf 958565) (lf 1044928583178731558) (lf 958565) (lf 958565))) (node (node (lf 12013756563) (lf 94560953106456) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 8855473085556978401338) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 828743704692031500) (lf 15101305037) (lf 15101305037)) (lf 3375389)) (node (node (lf 14966595743) (lf 1008923970718318616) (lf 14966595743) (lf 14966595743)) (node (lf 15369609413) (lf 1035953265466703944) (lf 15369609413) (lf 15369609413)) (node (lf 1062977070778040484) (lf 7231817312605183361044) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3440987))) (node (node (node (lf 1409359877) (lf 9328721960) (lf 1409359877) (lf 1409359877)) (node (lf 102816082649251) (lf 864785691287486508) (lf 102816082649251) (lf 102816082649251)) (node (lf 5302214727) (lf 936833392740794394) (lf 5302214727) (lf 5302214727)) (node (lf 13503521126143398363182) (lf 7674737332057157451802) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 647215) (lf 119856096297032) (lf 647215) (lf 647215)) (node (lf 132504104607917) (lf 8634058111277509328950) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 7674566185375712411656) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007675) (lf 1044931881982099498) (lf 1007675) (lf 1007675))) (node (node (lf 84023517546408279781031942) (lf 918828887084204056) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581243) (lf 8265060184905422045248) (lf 1581243) (lf 1581243)) (node (lf 14967070935) (lf 7674521151578461880332) (lf 14967070935) (lf 14967070935)) (lf 3244331)) (node (node (lf 123156108132496) (lf 1117019159478976536) (lf 123156108132496) (lf 123156108132496)) (node (lf 1035945575395639430) (lf 8855419052257054507084) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143526599) (lf 7305793440084505690132) (lf 131407143526599) (lf 131407143526599)) (lf 3424615))) (node (node (node (lf 1105927) (lf 837764098019508268) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 8633995055385167888428) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 936845487771353136) (lf 1712209) (lf 1712209)) (node (lf 1657386792662171728) (lf 7453277327278972731424) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7600842271574581133446) (lf 1026932874555457612) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 7896071256936496496698) (lf 12282388643) (lf 12282388643)) (node (lf 6510157849) (lf 7674611221371986198536) (lf 6510157849) (lf 6510157849)) (node (lf 3252619) (lf 891820490707484740) (lf 3252619) (lf 3252619))) (node (node (lf 1677893641) (lf 1116992771199516696) (lf 1677893641) (lf 1677893641)) (node (lf 175926222913568) (lf 9150611986836148224064) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709958095056) (lf 7674566187574735667212) (lf 123709958095056) (lf 123709958095056)) (lf 3440955)) (node (node (lf 12013854883) (lf 963875879145439272) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 8486484176279750525014) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355549880550) (lf 1044923084546768918) (lf 136355549880550) (lf 136355549880550)) (lf 3441009))) (node (node (node (lf 79174032212100) (lf 1026920779927552054) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062946280693858444) (lf 9150611975841031946284) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1080987069898670284) (lf 1044912088490803208) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 958563) (lf 7305658340891777351716) (lf 958563) (lf 958563))) (node (node (lf 14026940553) (lf 1117012563684425818) (lf 14026940553) (lf 14026940553)) (node (lf 11437512780695877238806) (lf 8855355991966666555450) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253867210) (lf 7453376393276635529224) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162383) (lf 8781541999571487998020) (lf 3162383) (lf 3162383))) (node (node (lf 1812111373) (lf 112155286896664) (lf 1812111373) (lf 1812111373)) (node (lf 15235326147) (lf 1026938369496236104) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 936849886958714892) (lf 15772442819) (lf 15772442819)) (lf 3260743)) (node (node (lf 30239724216359) (lf 1026932871938015272) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921925) (lf 8855446081551400173658) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986469458493610) (lf 891813891356016662) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3473789) (lf 155653) (lf 155653)) (node (lf 88859811120685952419553286) (lf 1035945568885194792) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388872717) (lf 8855491117547673960538) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742821) (lf 7674728322658879438870) (lf 7315742821) (lf 7315742821))) (node (node (lf 1138699) (lf 1116992772475125814) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 9150666019036560490540) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898653840) (lf 6493920521460625080328) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974899) (lf 7305703376888051138596) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 1080989264223535204) (lf 1204243) (lf 1204243)) (node (lf 12416639127) (lf 8855401027962940342330) (lf 12416639127) (lf 12416639127)) (node (lf 1810525) (lf 8191291192222633558024) (lf 1810525) (lf 1810525)) (node (lf 3326223) (lf 8191291226307494019142) (lf 3326223) (lf 3326223))) (node (node (lf 10478164998020239884300) (lf 126450682888216) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 15235375299) (lf 1008926169741606984) (lf 15235375299) (lf 15235375299)) (node (lf 13134604257418382426148) (lf 8191246158425383026700) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3293515))) (node (node (node (lf 1335431) (lf 119856096296984) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 1117024657037197352) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132676) (lf 9150666050922397696102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 828752501724708890) (lf 15906676941) (lf 15906676941))) (node (node (lf 918813498284261508) (lf 1053947875249963072) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62126769446957) (lf 1080963973643829302) (lf 62126769446957) (lf 62126769446957)) (node (lf 14765670596) (lf 6051225685288554807304) (lf 14765670596) (lf 14765670596)) (node (lf 7986798647) (lf 882806693175001126) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220755) (lf 112155286634520) (lf 1220755) (lf 1220755)) (node (lf 94905178115550791936065562) (lf 918839882200711232) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690001951) (lf 8191020978444014092300) (lf 53332690001951) (lf 53332690001951)) (lf 3195173)) (node (node (lf 14966579351) (lf 1008926169741606936) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 1117019159478976584) (lf 1630279) (lf 1630279)) (node (lf 56631493189671) (lf 6272613642368306118676) (lf 56631493189671) (lf 56631493189671)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 119856096297000) (lf 4630814725) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 918828887084433452) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449862223) (lf 101165808181280) (lf 7449862223) (lf 7449862223)) (node (lf 16175194343) (lf 7305649331493499338784) (lf 16175194343) (lf 16175194343))) (node (node (lf 1433745) (lf 126452897726536) (lf 1433745) (lf 1433745)) (node (lf 1080961229026328720) (lf 8486529194683838267446) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122060220809366) (lf 7231862342004387381256) (lf 122060220809366) (lf 122060220809366)) (node (lf 893021) (lf 7674737340853250474026) (lf 893021) (lf 893021))) (node (node (lf 963870385950048390) (lf 1116987273641295896) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1532087) (lf 8634040102376557953088) (lf 1532087) (lf 1532087)) (node (lf 8265145767599913156766) (lf 828747003226963980) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3457325)) (node (node (lf 1335331) (lf 963864884028997672) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 9150593979034708475980) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071984270166999206) (lf 5903651740395191353366) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3441003))) (node (node (node (lf 1122439) (lf 963864887317676076) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 8855401020266358947884) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192777) (lf 1071971068376105040) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074417) (lf 936849888300892192) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288473609) (lf 981902375571374166) (lf 3288473609) (lf 3288473609)) (node (lf 12416606357) (lf 8855301948771138011194) (lf 12416606357) (lf 12416606357)) (node (lf 104576584825608357357961290) (lf 7674638242969750470664) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3547567) (lf 999907981276201030) (lf 3547567) (lf 3547567))) (node (node (lf 50031738740763) (lf 1116994970222805016) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288670369) (lf 9150666030031676768320) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859683) (lf 1044925282898968588) (lf 1859683) (lf 1859683)) (lf 3375425)) (node (node (lf 1351717) (lf 112155286896680) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 8634085150467459645526) (lf 120410282221763) (lf 120410282221763)) (node (lf 58830516477995) (lf 7305649325995941199894) (lf 58830516477995) (lf 58830516477995)) (lf 3391859)))) (node (node (node (node (lf 286731) (lf 9060024331) (lf 286731) (lf 286731)) (node (lf 127005875364007) (lf 1008926169741606952) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323595) (lf 9150612004428334268512) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584194637) (lf 7674755344256643710998) (lf 7584194637) (lf 7584194637))) (node (node (lf 614411) (lf 981886982677020730) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 9150422830154240180278) (lf 11879702695) (lf 11879702695)) (node (lf 1794259) (lf 1044916486537379848) (lf 1794259) (lf 1794259)) (node (lf 679987) (lf 127555698196516) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 1080990363735162982) (lf 10134659219) (lf 10134659219)) (node (lf 12282290327) (lf 8634058113476532584506) (lf 12282290327) (lf 12282290327)) (node (lf 6510321741) (lf 5534689831825006821388) (lf 6510321741) (lf 6510321741)) (lf 3277079)) (node (node (lf 6375612447) (lf 963882476215304216) (lf 6375612447) (lf 6375612447)) (node (lf 55530505150531) (lf 1080983764853276744) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108474425509) (lf 7305586274501646270484) (lf 128108474425509) (lf 128108474425509)) (lf 3490125))) (node (node (node (lf 1597579) (lf 128652189450264) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 9150404810258172526636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 666609718919331852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 828755800259641370) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 112159514787912) (lf 385041) (lf 385041)) (node (lf 91882494582086001678942224) (lf 9150503894947532996662) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14765555860) (lf 6051252706886319079432) (lf 14765555860) (lf 14765555860)) (node (lf 2040040) (lf 127555698212902) (lf 2040040) (lf 2040040))) (node (node (lf 47830836387863) (lf 125351036780568) (lf 47830836387863) (lf 47830836387863)) (node (lf 102816283967642) (lf 1026926274868215872) (lf 102816283967642) (lf 102816283967642)) (node (lf 12913153249393488019486) (lf 6051207673089068548108) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3260711)) (node (node (lf 6509830169) (lf 1053965465221333016) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821732469624815622) (lf 8043744298613848326220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13208400238163494748198) (lf 7674566191972782178324) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375461))) (node (node (node (lf 13221568645) (lf 126453166161960) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350187) (lf 1026915279751938092) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040730831) (lf 792724801734443046) (lf 16040730831) (lf 16040730831)) (node (lf 16040943823) (lf 7305658338692754096160) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695883) (lf 131950724382792) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 8855473083357955145782) (lf 1466419) (lf 1466419)) (node (lf 6510272585) (lf 6272640657369000624136) (lf 6510272585) (lf 6510272585)) (node (lf 1941725) (lf 936849889374634032) (lf 1941725) (lf 1941725))) (node (node (lf 13745439023113) (lf 963870381587218456) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499295) (lf 8412697187890150195264) (lf 1499295) (lf 1499295)) (node (lf 53332689952801) (lf 6051252709085342334988) (lf 53332689952801) (lf 53332689952801)) (lf 3309873)) (node (node (lf 3422871587) (lf 1080963973643681832) (lf 3422871587) (lf 3422871587)) (node (lf 5436416069) (lf 8855473095452583051340) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404901) (lf 1044919786011836438) (lf 132506789404901) (lf 132506789404901)) (lf 3162479))) (node (node (node (lf 22541129293829) (lf 1080958477897957420) (lf 22541129293829) (lf 22541129293829)) (node (lf 130304007577765) (lf 9150566939844758159404) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901350691461298454544) (lf 5903588682303826657288) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507057660081) (lf 1044942876427452448) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5436219409) (lf 1080981567642140758) (lf 5436219409) (lf 5436219409)) (node (lf 12349489300) (lf 981886979388538938) (lf 12349489300) (lf 12349489300)) (node (lf 122610379350219) (lf 936849886690279432) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227913) (lf 127557308973136) (lf 3227913) (lf 3227913))) (node (node (lf 837756402512576650) (lf 981890277923356696) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5033730115) (lf 1026932871938015304) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 828755799320117260) (lf 15504023779) (lf 15504023779)) (lf 3506497)) (node (node (lf 11611185315) (lf 125351037042728) (lf 11611185315) (lf 11611185315)) (node (lf 129207314768067) (lf 8855473100950141190230) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407546245323) (lf 7453232285785140805654) (lf 131407546245323) (lf 131407546245323)) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 94567060045848) (lf 548899) (lf 548899)) (node (lf 1035927981531652230) (lf 1035951066443415592) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121509793849485) (lf 9150666047623862812768) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315497005) (lf 6493974574551758274586) (lf 7315497005) (lf 7315497005))) (node (node (lf 1663115) (lf 1053944576715079738) (lf 1663115) (lf 1663115)) (node (lf 1433771) (lf 9150449851752004452406) (lf 1433771) (lf 1433771)) (node (lf 14430134467) (lf 6493929528659879837704) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 1044949473765752868) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 1117021359777448042) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184567) (lf 9150593969139103825978) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810651) (lf 6124985642184786214924) (lf 1810651) (lf 1810651)) (lf 3244315)) (node (node (lf 10805829787) (lf 1080976068271767576) (lf 10805829787) (lf 10805829787)) (node (lf 13758931139) (lf 1053965465221333064) (lf 13758931139) (lf 13758931139)) (node (lf 128108474179749) (lf 6051225691885624573972) (lf 128108474179749) (lf 128108474179749)) (lf 3342673))) (node (node (node (lf 7158066364012550996100) (lf 100064886702120) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102815948431523) (lf 8486340038001930223660) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 101165137092630) (lf 5436465223) (lf 5436465223)) (node (lf 13503521126143666995246) (lf 1044931880908357658) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 385031) (lf 117657073008712) (lf 385031) (lf 385031)) (node (lf 132503030849709) (lf 8855401025763917086774) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839052823) (lf 7231844327605877866504) (lf 5839052823) (lf 5839052823)) (node (lf 16712007864) (lf 1044949473899970598) (lf 16712007864) (lf 16712007864))) (node (node (lf 84023517438318590189256710) (lf 136347495235608) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362575917) (lf 1116998268757803072) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 7231799293808627335180) (lf 15101321431) (lf 15101321431)) (lf 3522857)) (node (node (lf 123708011454623) (lf 1080989262411497496) (lf 123708011454623) (lf 123708011454623)) (node (lf 127008023044291) (lf 8265123241897275113548) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777095) (lf 7305703368091958116372) (lf 131407277777095) (lf 131407277777095)) (lf 3539301))) (node (node (node (lf 11074183301) (lf 136348502523944) (lf 11074183301) (lf 11074183301)) (node (lf 33538124898317) (lf 1116987273641525292) (lf 33538124898317) (lf 33538124898317)) (node (lf 14966972615) (lf 891809491094913072) (lf 14966972615) (lf 14966972615)) (node (lf 8855513644349823500462) (lf 7305676353091263610912) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1433759) (lf 136348770959432) (lf 1433759) (lf 1433759)) (node (lf 1466531) (lf 9150666024534118629430) (lf 1466531) (lf 1466531)) (node (lf 5839069209) (lf 7674593206973476683784) (lf 5839069209) (lf 5839069209)) (node (lf 3187075) (lf 8191246178216592326704) (lf 3187075) (lf 3187075))) (node (node (lf 1677910025) (lf 1035927976698888216) (lf 1677910025) (lf 1677910025)) (node (lf 175926223011888) (lf 8634085138372831739968) (lf 175926223011888) (lf 175926223011888)) (node (lf 123710025212113) (lf 828750301761896460) (lf 123710025212113) (lf 123710025212113)) (lf 3522871)) (node (node (lf 12013838499) (lf 1008908577555300392) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 9150666036628746534988) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 7231844335302459260950) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342703))) (node (node (node (lf 79791760533807327459983364) (lf 918834388870463542) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062946280693907620) (lf 9150593961442522431532) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085556881) (lf 7231754255613330292744) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085498367919390896) (lf 1044946174962384928) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14026940557) (lf 1053962168901124186) (lf 14026940557) (lf 14026940557)) (node (lf 1396146124410372118) (lf 1053944574500208698) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 122610245066907) (lf 7674728314962298044424) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 7674737355146901635140) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539877081226) (lf 1053947873035026456) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13356277955) (lf 1117004865827602504) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 1044931879968833548) (lf 15772475619) (lf 15772475619)) (lf 3162439)) (node (node (lf 15369347237) (lf 136347495497768) (lf 15369347237) (lf 15369347237)) (node (lf 8634058123378647646346) (lf 9150666042126304673878) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 129207851638955) (lf 1044928582104989718) (lf 129207851638955) (lf 129207851638955)) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 9328721944) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 1035953265466703912) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510062301325) (lf 9150639028225121796196) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726061) (lf 7453205266386399789082) (lf 15906726061) (lf 15906726061))) (node (node (lf 95117487743109) (lf 105562176553024) (lf 95117487743109) (lf 95117487743109)) (node (lf 1958063) (lf 1008906378532159542) (lf 1958063) (lf 1958063)) (node (lf 14832787653) (lf 7453160220494521352200) (lf 14832787653) (lf 14832787653)) (node (lf 8121147495) (lf 828759099599880230) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 100059182333976) (lf 14161240211) (lf 14161240211)) (node (lf 33539064422427) (lf 9150620990736868098106) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810637) (lf 7231790286609372577804) (lf 1810637) (lf 1810637)) (lf 3473693)) (node (node (lf 10671579287) (lf 1026938369496236056) (lf 10671579287) (lf 10671579287)) (node (lf 13758931077) (lf 1053967664244621384) (lf 13758931077) (lf 13758931077)) (node (lf 1044961022799544484) (lf 7305604288900155785236) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3473755))) (node (node (node (lf 2483101701) (lf 112159246352424) (lf 2483101701) (lf 2483101701)) (node (lf 129205167022243) (lf 7896071249239915102252) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989323) (lf 747685507328426016) (lf 6375989323) (lf 6375989323)) (node (lf 13503516619794991923246) (lf 1044946174559731738) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81605370723245044590002182) (lf 123154362794056) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030833297) (lf 8855419040162426601526) (lf 132503030833297) (lf 132503030833297)) (node (lf 65426780905495) (lf 1044923083607244808) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007725) (lf 909828291207708714) (lf 1007725) (lf 1007725))) (node (node (lf 118209782145171) (lf 963864884028997656) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953510047) (lf 8412634137495366893632) (lf 12953510047) (lf 12953510047)) (node (lf 14967070927) (lf 6051225687487578062860) (lf 14967070927) (lf 14967070927)) (lf 3260715)) (node (node (lf 123158188531870) (lf 1080992560946429976) (lf 123158188531870) (lf 123158188531870)) (node (lf 1035945575865442438) (lf 9150566957436944203852) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407143526567) (lf 7674737328758622568468) (lf 131407143526567) (lf 131407143526567)) (lf 3457383))) (node (node (node (lf 73735) (lf 864785695783780396) (lf 73735) (lf 73735)) (node (lf 90673421238059478307651620) (lf 8855355984270085161004) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750395977) (lf 114361558278224) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792662171696) (lf 1044931881311010848) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1187857) (lf 1053954472319729740) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 8043645209526441345082) (lf 12282388627) (lf 12282388627)) (node (lf 8120967193) (lf 828759097586614280) (lf 8120967193) (lf 8120967193)) (node (lf 3318163) (lf 909834889216999492) (lf 3318163) (lf 3318163))) (node (node (lf 2214797321) (lf 864793387331960856) (lf 2214797321) (lf 2214797321)) (node (lf 1441187618913386528) (lf 8634112159970596012096) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123709958095008) (lf 1044923083875680268) (lf 123709958095008) (lf 123709958095008)) (lf 3473723)) (node (node (lf 15235080355) (lf 981890277923356712) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385855918090) (lf 8634058128869695373398) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136355549880548) (lf 6125057705276382412822) (lf 136355549880548) (lf 136355549880548)) (lf 3457393))) (node (node (node (lf 79174032212100) (lf 1035927979182309430) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 8855473077860397006892) (lf 1433647) (lf 1433647)) (node (lf 1008921229322190992) (lf 5534689829625983565832) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958547) (lf 1044926384021225508) (lf 958547) (lf 958547))) (node (node (lf 11879587985) (lf 1053965467436007520) (lf 11879587985) (lf 11879587985)) (node (lf 1396180759362191382) (lf 9150503897146556252218) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 999920078253867162) (lf 7674737322161552801800) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211535) (lf 7674755369545411149892) (lf 3211535) (lf 3211535))) (node (node (lf 2214764557) (lf 117653516124184) (lf 2214764557) (lf 2214764557)) (node (lf 13624729795) (lf 1035945568885194824) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 127555697999884) (lf 15772442787) (lf 15772442787)) (lf 3293511)) (node (node (lf 56628540153895) (lf 1080976068271767592) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 9150593986731289870426) (lf 44535388921869) (lf 44535388921869)) (node (lf 1062978719843958954) (lf 936849887629803542) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3375485))))) (node (node (node (node (node (lf 286725) (lf 3506557) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 1053959967663112232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939107644646129676) (lf 9150639022727563657306) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742797) (lf 7453376400973216923670) (lf 7315742797) (lf 7315742797))) (node (node (lf 106507) (lf 864793392365174842) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 7084387493895012302902) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 7305577260705321746440) (lf 1728595) (lf 1728595)) (node (lf 1007715) (lf 7453277329477995986980) (lf 1007715) (lf 1007715))) (node (node (lf 1543675923) (lf 1117018061242564708) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 9150548933142830039098) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321755) (lf 1044949471886704648) (lf 6510321755) (lf 6510321755)) (node (lf 3195157) (lf 1044949476047454278) (lf 3195157) (lf 3195157))) (node (node (lf 1302559) (lf 128649974579224) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 1026940568519524424) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604257418382180388) (lf 1044943974596919308) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3342667))) (node (node (node (lf 1597575) (lf 123154362794008) (lf 1597575) (lf 1597575)) (node (lf 58827831894059) (lf 819749695013699628) (lf 58827831894059) (lf 58827831894059)) (node (lf 8117504253868195217548) (lf 9150666053121420951658) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676909) (lf 6272640667264605274138) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891648401546) (lf 1116998270033264704) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 62126769446953) (lf 1116992771199664182) (lf 62126769446953) (lf 62126769446953)) (node (lf 14765670548) (lf 6272586614173472079880) (lf 14765670548) (lf 14765670548)) (node (lf 7986667575) (lf 891813892429758502) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220741) (lf 117653515862040) (lf 1220741) (lf 1220741)) (node (lf 12550824107) (lf 963875879145504832) (lf 12550824107) (lf 12550824107)) (node (lf 12913153249393756520526) (lf 1044916486805815308) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3162407)) (node (node (lf 1826975) (lf 1117012562409111576) (lf 1826975) (lf 1826975)) (node (lf 56630687899719) (lf 1080992560946430024) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 6493974571253223391252) (lf 61029808136231) (lf 61029808136231)) (lf 3342687))) (node (node (node (lf 9463472261) (lf 123154362794024) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 963864884029227052) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448523) (lf 936836691275677728) (lf 14027448523) (lf 14027448523)) (node (lf 16175194319) (lf 1044925284241145888) (lf 16175194319) (lf 16175194319))) (node (node (lf 1695889) (lf 128651921014856) (lf 1695889) (lf 1695889)) (node (lf 8855301943827497320592) (lf 8634103147273783115830) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 118211594469526) (lf 7305649318299359805448) (lf 118211594469526) (lf 118211594469526)) (node (lf 892989) (lf 1044946175633473578) (lf 892989) (lf 892989))) (node (node (lf 963870386419851398) (lf 864791188308672536) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1532079) (lf 8855401031261475225664) (lf 1532079) (lf 1532079)) (node (lf 1843297) (lf 7231817308207136849932) (lf 1843297) (lf 1843297)) (lf 3522861)) (node (node (lf 2617548835) (lf 1116987273641295912) (lf 2617548835) (lf 2617548835)) (node (lf 5436416071) (lf 8634103159368411021388) (lf 5436416071) (lf 5436416071)) (node (lf 1044962122311188646) (lf 6051225692985136201750) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3457387))) (node (node (node (lf 1237127) (lf 981879286095626284) (lf 1237127) (lf 1237127)) (node (lf 130304007577771) (lf 9150548925446248644652) (lf 130304007577771) (lf 130304007577771)) (node (lf 101553310987325458780586000) (lf 5460866824533992112136) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507191877809) (lf 127555698163744) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5435957257) (lf 981902375839809622) (lf 5435957257) (lf 5435957257)) (node (lf 12013838485) (lf 9150449853951027707962) (lf 12013838485) (lf 12013838485)) (node (lf 104576584825608357357961242) (lf 1044931879700398088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3383707) (lf 127556637884486) (lf 3383707) (lf 3383707))) (node (node (lf 50031738707987) (lf 105557948629016) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115221553312) (lf 963882476215304264) (lf 106115221553312) (lf 106115221553312)) (node (lf 6913040483) (lf 828753600296828940) (lf 6913040483) (lf 6913040483)) (lf 3408193)) (node (node (lf 55528357437477) (lf 117653516124200) (lf 55528357437477) (lf 55528357437477)) (node (lf 129206375243971) (lf 8855446079352376918102) (lf 129206375243971) (lf 129206375243971)) (node (lf 109412288176133265261609034) (lf 7453223278585886048278) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424627)))) (node (node (node (node (lf 548875) (lf 102263909990407) (lf 548875) (lf 548875)) (node (lf 819750800901554310) (lf 1053962166686400552) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849541) (lf 8855473106447699329120) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194605) (lf 6051252716781923729434) (lf 7584194605) (lf 7584194605))) (node (node (lf 1155211) (lf 1008908580441292858) (lf 1155211) (lf 1155211)) (node (lf 1450159) (lf 864791188845625398) (lf 1450159) (lf 1450159)) (node (lf 1728707) (lf 5903633718300100444168) (lf 1728707) (lf 1728707)) (node (lf 111830139851395718072385586) (lf 1071957877390688292) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 1117019160754192486) (lf 10403094675) (lf 10403094675)) (node (lf 828762948696850582) (lf 8855419042361449857082) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 794717) (lf 5682263784414951669772) (lf 794717) (lf 794717)) (lf 3293463)) (node (node (lf 2080595991) (lf 981896874993221656) (lf 2080595991) (lf 2080595991)) (node (lf 55530505183301) (lf 1117012562409111624) (lf 55530505183301) (lf 55530505183301)) (node (lf 125909316706469) (lf 7453160227091591118868) (lf 125909316706469) (lf 125909316706469)) (lf 3178833))) (node (node (node (lf 1335443) (lf 136348770959384) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 7084387488397454164012) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898083468) (lf 720652914045222924) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856929895) (lf 7453250302382673575962) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647185) (lf 117653516124167) (lf 647185) (lf 647185)) (node (lf 91882494649641645491191824) (lf 8043744286519220420662) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1761367) (lf 6125039683181291503624) (lf 1761367) (lf 1761367)) (node (lf 16712007864) (lf 7305793449980110340134) (lf 16712007864) (lf 16712007864))) (node (node (lf 47832447000599) (lf 126450682626072) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362575931) (lf 1035933474257174592) (lf 4362575931) (lf 4362575931)) (node (lf 12913148743045081579550) (lf 6272568601973985820684) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3309863)) (node (node (lf 6510092321) (lf 1080987063388209176) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821735768226848774) (lf 8265105227498765598796) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777123) (lf 1044923084412551188) (lf 131407277777123) (lf 131407277777123)) (lf 3391845))) (node (node (node (lf 10000375941) (lf 128651921014824) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 1035922479140896812) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 909818392046288934) (lf 13893198023) (lf 13893198023)) (node (lf 16040943791) (lf 7453232291282698944544) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302663) (lf 136347495497735) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 9150620988537844842550) (lf 3959873587) (lf 3959873587)) (node (lf 8120967255) (lf 828753600028393480) (lf 8120967255) (lf 8120967255)) (node (lf 1933532) (lf 127555698294832) (lf 1933532) (lf 1933532))) (node (node (lf 1677910037) (lf 981884780365135896) (lf 1677910037) (lf 1677910037)) (node (lf 864793395251757214) (lf 9150566950839874437184) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 6510321697) (lf 6125039685380314759180) (lf 6510321697) (lf 6510321697)) (lf 3359031)) (node (node (lf 6644097059) (lf 1116992771199516712) (lf 6644097059) (lf 6644097059)) (node (lf 44535120437257) (lf 9150621000632472748108) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835916005) (lf 6051252714582900473878) (lf 136904835916005) (lf 136904835916005)) (lf 3244399))) (node (node (node (lf 40134926016521) (lf 1116987274916986924) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577741) (lf 8412724198492798189612) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573325) (lf 6051162634893771505672) (lf 123709085573325) (lf 123709085573325)) (node (lf 132506789224625) (lf 7674737335355692335136) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9731940489) (lf 1008926172627337306) (lf 9731940489) (lf 9731940489)) (node (lf 11946721428) (lf 1008908577555415098) (lf 11946721428) (lf 11946721428)) (node (lf 122610379350171) (lf 127555697967112) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260681) (lf 1071971072872398928) (lf 3260681) (lf 3260681))) (node (node (lf 981871590588432522) (lf 1008911876090232856) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5570601027) (lf 1035940071326974024) (lf 5570601027) (lf 5570601027)) (node (lf 15772459235) (lf 7453250294686092181516) (lf 15772459235) (lf 15772459235)) (lf 3522881)) (node (node (lf 125905692565667) (lf 126450682888232) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 9150621006130030886998) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411962059) (lf 1044926383081701398) (lf 131407411962059) (lf 131407411962059)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328481304) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1053965465221333032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301381) (lf 8855473108646722584676) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177963) (lf 828750302701420570) (lf 16175177963) (lf 16175177963))) (node (node (lf 1155085) (lf 1080966174479351866) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 918834384642572342) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 828744803935240200) (lf 14430134419) (lf 14430134419)) (node (lf 15168323762) (lf 6494019617145101828134) (lf 15168323762) (lf 15168323762))) (node (node (lf 12013723795) (lf 1117024658043895920) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 8855464078357723643962) (lf 16711688377) (lf 16711688377)) (node (lf 14832853197) (lf 6272559594774731063308) (lf 14832853197) (lf 14832853197)) (lf 3277083)) (node (node (lf 10805829783) (lf 1117004865827602456) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 1080987063388209224) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 6125012668180596998164) (lf 130307497435301) (lf 130307497435301)) (lf 3359067))) (node (node (node (lf 1089541) (lf 102263909990440) (lf 1089541) (lf 1089541)) (node (lf 129204227498147) (lf 8855274919476792344620) (lf 129204227498147) (lf 129204227498147)) (node (lf 6376005711) (lf 765696606900404250) (lf 6376005711) (lf 6376005711)) (node (lf 110620845065368920025317422) (lf 936849887898239002) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385055) (lf 119852807815175) (lf 385055) (lf 385055)) (node (lf 132504104607919) (lf 9150548930943806783542) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641470535) (lf 7305631303900850290696) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007723) (lf 828759099868315690) (lf 1007723) (lf 1007723))) (node (node (lf 84023517546404981246148614) (lf 864785690750451736) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 532541) (lf 7896125303430559924288) (lf 532541) (lf 532541)) (node (lf 15101321423) (lf 7305586270103599759372) (lf 15101321423) (lf 15101321423)) (lf 3162411)) (node (node (lf 123708011454609) (lf 1117018059967332376) (lf 123708011454609) (lf 123708011454609)) (node (lf 963883583311200390) (lf 8412697194487219961932) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407277777063) (lf 1044931880505704468) (lf 131407277777063) (lf 131407277777063)) (lf 3359079))) (node (node (node (lf 13221666949) (lf 136348770959400) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 8043699245025388494892) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040714439) (lf 909823889604427824) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 828759099197227040) (lf 1974385) (lf 1974385))) (node (node (lf 1695903) (lf 981896878281670732) (lf 1695903) (lf 1695903)) (node (lf 1466515) (lf 864793387868880954) (lf 1466515) (lf 1466515)) (node (lf 8120885273) (lf 1044926382142177288) (lf 8120885273) (lf 8120885273)) (node (lf 3195139) (lf 1044943977012838448) (lf 3195139) (lf 3195139))) (node (node (lf 18143619751945) (lf 1053942375476805656) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926223011872) (lf 9150593972437638709312) (lf 175926223011872) (lf 175926223011872)) (node (lf 123710025113761) (lf 7231844329804901122060) (lf 123710025113761) (lf 123710025113761)) (lf 3359035)) (node (node (lf 15235063971) (lf 1116994970222805032) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 8265123247394833252438) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957033582820) (lf 7305631311597431685142) (lf 131957033582820) (lf 131957033582820)) (lf 3375473))) (node (node (node (lf 79791760605864921497911300) (lf 981884783653765174) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062946280693907596) (lf 8634103141776224976940) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178579089) (lf 7305541231908302716936) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367650955440) (lf 6272640672762163413028) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10805715081) (lf 1080983766396960858) (lf 10805715081) (lf 10805715081)) (node (lf 1396180759362289702) (lf 1080966172667084858) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 122610245001371) (lf 8191237149027105013768) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 8191246189211708604484) (lf 3195149) (lf 3195149))) (node (node (lf 2214813717) (lf 1080969471201902616) (lf 2214813717) (lf 2214813717)) (node (lf 13624713411) (lf 981902372551442504) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 882806691430170636) (lf 15504007363) (lf 15504007363)) (lf 3211591)) (node (node (lf 15369281669) (lf 963882476215304232) (lf 15369281669) (lf 15369281669)) (node (lf 8634058124478159274122) (lf 8486511200076538052698) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071986469458690250) (lf 7305703369191469744150) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 112159514787864) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 1117018059967332392) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323533) (lf 9150666049822886068324) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177957) (lf 7674566195271317061658) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552868493) (lf 105562444988480) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 1026920777310076982) (lf 1450033) (lf 1450033)) (node (lf 14832787605) (lf 7674521149379438624776) (lf 14832787605) (lf 14832787605)) (node (lf 8121147479) (lf 7305703377987562766374) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 102258474024984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 8855491099955487916090) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 7305577262904345001996) (lf 1826911) (lf 1826911)) (lf 3490077)) (node (node (lf 1302683) (lf 1053959967663112216) (lf 1302683) (lf 1302683)) (node (lf 125907840311429) (lf 1080989262411497544) (lf 125907840311429) (lf 125907840311429)) (node (lf 1062975421309026468) (lf 7674539170375017906196) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3490139))) (node (node (node (lf 4630585349) (lf 112159514787880) (lf 4630585349) (lf 4630585349)) (node (lf 6862972516324592599178) (lf 8412580083304722071596) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 792721503199559712) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090855) (lf 6125057710773940551712) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187979) (lf 123154631229512) (lf 1187979) (lf 1187979)) (node (lf 132504104607889) (lf 9150566945342316298294) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976631495) (lf 6272631650169745866760) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007677) (lf 936849888971980842) (lf 1007677) (lf 1007677))) (node (node (lf 118209782210711) (lf 1008900880973791256) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581239) (lf 9150503900445091135552) (lf 1581239) (lf 1581239)) (node (lf 14967070879) (lf 6125012663782550487052) (lf 14967070879) (lf 14967070879)) (lf 3309867)) (node (node (lf 1008911880453079184) (lf 1117021358502264856) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8486466157489704943750) (lf 8412724216084984234060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 127008828350631) (lf 8191246162823429537812) (lf 127008828350631) (lf 127008828350631)) (lf 3539303))) (node (node (node (lf 188423) (lf 94567060275244) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651596) (lf 9150503889449974857772) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843418185) (lf 114361558327376) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792527724592) (lf 8781442900588476366880) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1140957193) (lf 1080976069815566412) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 8265006138411358617658) (lf 12550824099) (lf 12550824099)) (node (lf 8120770585) (lf 7231916385199915925512) (lf 8120770585) (lf 8120770585)) (node (lf 3350935) (lf 936856486981271620) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 102259413696536) (lf 1269787) (lf 1269787)) (node (lf 12953526449) (lf 8855473088855513284672) (lf 12953526449) (lf 12953526449)) (node (lf 1013431976714698912) (lf 6272631652368769122316) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3506491)) (node (node (lf 12013887651) (lf 1008911876090232872) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 8855419057754612645974) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 6272631657866327261206) (lf 1925227) (lf 1925227)) (lf 3482023))) (node (node (node (lf 79174032212100) (lf 1053942377691824182) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719403) (lf 9150620983040286703660) (lf 3288719403) (lf 3288719403)) (node (lf 1080978823360118928) (lf 5682263782215928414216) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1007735) (lf 6494019616045590200356) (lf 1007735) (lf 1007735))) (node (node (lf 14027071633) (lf 1117015862219309152) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957927) (lf 8043744288718243676218) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253801626) (lf 8191246156226359771144) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244303) (lf 1044949475913236548) (lf 3244303) (lf 3244303))) (node (node (lf 10478164998020239933460) (lf 119852807815192) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 14161600707) (lf 1053959967663112264) (lf 14161600707) (lf 14161600707)) (node (lf 8634112179769926238370) (lf 7305793435686459179020) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342663)) (node (node (lf 56628540203047) (lf 1117004865827602472) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 9150612001129799385178) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071985919098699946) (lf 127555698081814) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3391869))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 548869) (lf 548869)) (node (lf 127005338427555) (lf 1080981565829988392) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724082885) (lf 9150666044325327929434) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742765) (lf 7674737329858134196246) (lf 7315742765) (lf 7315742765))) (node (node (lf 221195) (lf 102263910105146) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 837769591081353270) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 7674512142180183867400) (lf 6107619411) (lf 6107619411)) (node (lf 1007667) (lf 1044931881579446308) (lf 1007667) (lf 1007667))) (node (node (lf 1812127763) (lf 1053968765970890854) (lf 1812127763) (lf 1812127763)) (node (lf 12282388647) (lf 8265123232001670463546) (lf 12282388647) (lf 12282388647)) (node (lf 6241869901) (lf 8781587002582412951560) (lf 6241869901) (lf 6241869901)) (node (lf 3162391) (lf 1044957172628963398) (lf 3162391) (lf 3162391))) (node (node (lf 2214846491) (lf 131948912115736) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 1035947767908483144) (lf 1613893) (lf 1613893)) (node (lf 130307766132963) (lf 1044946173620207628) (lf 130307766132963) (lf 130307766132963)) (lf 3375437))) (node (node (node (lf 1204363) (lf 123154631229464) (lf 1204363) (lf 1204363)) (node (lf 58827831861283) (lf 8486322023603420708908) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707800064226900869260) (lf 792708309060026376) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 828753601236353050) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828891447050372) (lf 112155286896647) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62126769446929) (lf 8265060179407863906358) (lf 62126769446929) (lf 62126769446929)) (node (lf 14094467220) (lf 828747002958528520) (lf 14094467220) (lf 14094467220)) (node (lf 2039929) (lf 909828290939273254) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 119852807553048) (lf 1237015) (lf 1237015)) (node (lf 12550824091) (lf 981890277923422272) (lf 12550824091) (lf 12550824091)) (node (lf 105784551419033653416149022) (lf 8781316788803793485836) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211559)) (node (node (lf 1318945) (lf 1026943867054456856) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 1117021358502264904) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 65427854647335) (lf 7231844334202947633172) (lf 65427854647335) (lf 65427854647335)) (lf 3408225))) (node (node (node (lf 10000343173) (lf 123154631229480) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 981879282807144492) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 936836691678330912) (lf 14027448519) (lf 14027448519)) (node (lf 16175194287) (lf 6494001599448057430048) (lf 16175194287) (lf 16175194287))) (node (node (lf 1302667) (lf 128652189450312) (lf 1302667) (lf 1302667)) (node (lf 1080969475564880016) (lf 8855464076158700388406) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122060220711062) (lf 7453223270889304653832) (lf 122060220711062) (lf 122060220711062)) (node (lf 761917) (lf 891813893100847152) (lf 761917) (lf 761917))) (node (node (lf 7896026205551422750854) (lf 100060390408216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1532063) (lf 9150548936441364922432) (lf 1532063) (lf 1532063)) (node (lf 6510338129) (lf 7305604284502109274124) (lf 6510338129) (lf 6510338129)) (lf 3178801)) (node (node (lf 2885984291) (lf 100060390408232) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 8855464088253328293964) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071984270166769830) (lf 6125012669280108625942) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3506539))) (node (node (node (lf 1368199) (lf 1026915282369413164) (lf 1368199) (lf 1368199)) (node (lf 130303739125925) (lf 8265123224305089069100) (lf 130303739125925) (lf 130303739125925)) (node (lf 101553901283135817486237712) (lf 5534653800828964536328) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057856721) (lf 7305793446681575456800) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288604689) (lf 1008923973335646294) (lf 3288604689) (lf 3288604689)) (node (lf 12416491669) (lf 918836583665827898) (lf 12416491669) (lf 12416491669)) (node (lf 104576584825608357357895706) (lf 882806691161735176) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178761) (lf 936859785516154954) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 918839882200645656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 981896874993221704) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 7453232280287582666764) (lf 7181475939) (lf 7181475939)) (lf 3440961)) (node (node (lf 55528088969221) (lf 119852807815208) (lf 55528088969221) (lf 55528088969221)) (node (lf 129207314784459) (lf 9150593984532266614870) (lf 129207314784459) (lf 129207314784459)) (node (lf 109412288176133265261609002) (lf 1044925283570057238) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539315)))) (node (node (node (node (lf 286739) (lf 9060024344) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 1117012562409111592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871749) (lf 9150621011627589025888) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315693645) (lf 6125039693076896153626) (lf 7315693645) (lf 7315693645))) (node (node (lf 1269899) (lf 1026922978950807610) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 8486367065097252634678) (lf 16040468655) (lf 16040468655)) (node (lf 1728659) (lf 6051207670890045292552) (lf 1728659) (lf 1728659)) (node (lf 1859795) (lf 7305793448880598712356) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 1080992562489983082) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 9150566947541339553850) (lf 12953526455) (lf 12953526455)) (node (lf 761933) (lf 5903624713299868942348) (lf 761933) (lf 761933)) (lf 3326231)) (node (node (lf 6375596059) (lf 1008918473160097816) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150469) (lf 1026943867054456904) (lf 55530505150469) (lf 55530505150469)) (node (lf 130307766132933) (lf 1044917586854330388) (lf 130307766132933) (lf 130307766132933)) (lf 3211601))) (node (node (node (lf 1597587) (lf 94567060045864) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 837764093523214380) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 720652914447876108) (lf 1695823) (lf 1695823)) (node (lf 62129856929871) (lf 828759098794573850) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 253963) (lf 117656804573256) (lf 253963) (lf 253963)) (node (lf 91882494649641645491159056) (lf 8486466144289054965814) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6376054855) (lf 6493974564656153624584) (lf 6376054855) (lf 6376054855)) (node (lf 2039992) (lf 7674737338654227218470) (lf 2039992) (lf 2039992))) (node (node (lf 47832447049751) (lf 128649974317080) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124077) (lf 1053947873035092032) (lf 4094124077) (lf 4094124077)) (node (lf 123710025195735) (lf 6493929530858903093260) (lf 123710025195735) (lf 123710025195735)) (lf 3326247)) (node (node (lf 53330676293657) (lf 1117015860944044056) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217821735768159698950) (lf 8855401037858544992332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643271) (lf 7305658332095684329492) (lf 128108608643271) (lf 128108608643271)) (lf 3424613))) (node (node (node (lf 11074117765) (lf 128652189450280) (lf 11074117765) (lf 11074117765)) (node (lf 33538124898341) (lf 1053936877918814252) (lf 33538124898341) (lf 33538124898341)) (node (lf 14966972619) (lf 101166479269930) (lf 14966972619) (lf 14966972619)) (node (lf 16040911055) (lf 1044926383752790048) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433735) (lf 136348502523976) (lf 1433735) (lf 1433735)) (node (lf 1499315) (lf 8855491097756464660534) (lf 1499315) (lf 1499315)) (node (lf 6510272537) (lf 7231871349203642138632) (lf 6510272537) (lf 6510272537)) (node (lf 1958111) (lf 7305793455477668479024) (lf 1958111) (lf 1958111))) (node (node (lf 18143619768329) (lf 1008906378532012056) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581121) (lf 8412724209487914467392) (lf 1581121) (lf 1581121)) (node (lf 6510223393) (lf 6272613637970259607564) (lf 6510223393) (lf 6510223393)) (lf 3408183)) (node (node (lf 11208532131) (lf 864793387331960872) (lf 11208532131) (lf 11208532131)) (node (lf 4899512329) (lf 8855491109851092566092) (lf 4899512329) (lf 4899512329)) (node (lf 136905372803303) (lf 6125039690877872898070) (lf 136905372803303) (lf 136905372803303)) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 837769595577647158) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739076749) (lf 8486511174787770613804) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353743) (lf 6272523563778688778248) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919587536) (lf 1044943975939096608) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10805715085) (lf 1026940571136852058) (lf 10805715085) (lf 10805715085)) (node (lf 12349374612) (lf 1026922976333332538) (lf 12349374612) (lf 12349374612)) (node (lf 121510733373595) (lf 7305793433487435923464) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 130857454469230) (lf 3293449) (lf 3293449))) (node (node (lf 981886983952621706) (lf 1026926274868150296) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 5033746499) (lf 1053954470104891464) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 1044928581433901068) (lf 15369789635) (lf 15369789635)) (lf 3547567)) (node (node (lf 15369281699) (lf 128649974579240) (lf 15369281699) (lf 15369281699)) (node (lf 8634004080183119200394) (lf 8855491115348650704982) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962027) (lf 6494019608349008805910) (lf 131407411962027) (lf 131407411962027)) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 100064886702104) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 1080987063388209192) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323589) (lf 9150621013826612281444) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726117) (lf 7231844337501482516506) (lf 15906726117) (lf 15906726117))) (node (node (lf 5167751181) (lf 1116994970222804999) (lf 5167751181) (lf 5167751181)) (node (lf 1433767) (lf 963870381587365942) (lf 1433767) (lf 1433767)) (node (lf 14698569923) (lf 7231799291609604079624) (lf 14698569923) (lf 14698569923)) (node (lf 991349) (lf 828755801064947750) (lf 991349) (lf 991349))) (node (node (lf 14161207443) (lf 1117024658312331376) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 9150611983537613340730) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843421) (lf 6493920523659648335884) (lf 1843421) (lf 1843421)) (lf 3326235)) (node (node (lf 1319071) (lf 981902372551442456) (lf 1319071) (lf 1319071)) (node (lf 15369543875) (lf 1117015860944044104) (lf 15369543875) (lf 15369543875)) (node (lf 1062977070778040516) (lf 6272586620770541846548) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3391835))) (node (node (node (lf 872488965) (lf 9060286504) (lf 872488965) (lf 872488965)) (node (lf 129205167038635) (lf 9150422824656682041388) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449747535) (lf 101165405528090) (lf 7449747535) (lf 7449747535)) (node (lf 13503521126143666798638) (lf 1044942876024799258) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 647199) (lf 119852807815179) (lf 647199) (lf 647199)) (node (lf 106114751766673) (lf 8265123229802647207990) (lf 106114751766673) (lf 106114751766673)) (node (lf 65427317907527) (lf 7453205256490795139080) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007707) (lf 7305703380186586021930) (lf 1007707) (lf 1007707))) (node (node (lf 84023517546408279848181766) (lf 94562832187416) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 499757) (lf 8043699256020504772672) (lf 499757) (lf 499757)) (node (lf 15101321375) (lf 7453160222693544607756) (lf 15101321375) (lf 15101321375)) (lf 3195179)) (node (node (lf 105563922088080) (lf 1080990361923141656) (lf 105563922088080) (lf 105563922088080)) (node (lf 1035941177349128326) (lf 8486484170782192386124) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608413863) (lf 936849887495585812) (lf 128108608413863) (lf 128108608413863)) (lf 3408231))) (node (node (node (lf 13221798021) (lf 819749699509993516) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350181) (lf 8412634126500250615852) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040845519) (lf 936845487368699952) (lf 16040845519) (lf 16040845519)) (node (lf 62129856716849) (lf 7305703374689027883040) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695919) (lf 1008918476045942860) (lf 1695919) (lf 1695919)) (node (lf 12550856883) (lf 7527136375461634375738) (lf 12550856883) (lf 12550856883)) (node (lf 8120967241) (lf 6494019600652427411464) (lf 8120967241) (lf 8120967241)) (node (lf 3227907) (lf 1044949474571059248) (lf 3227907) (lf 3227907))) (node (node (lf 2214797333) (lf 1080963973643681816) (lf 2214797333) (lf 2214797333)) (node (lf 1441187618913386528) (lf 8486529200181396406336) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123709890896033) (lf 7305631306099873546252) (lf 123709890896033) (lf 123709890896033)) (lf 3391803)) (node (node (lf 11476983971) (lf 105557948629032) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 8412697199984778100822) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080093924) (lf 7453205264187376533526) (lf 136355080093924) (lf 136355080093924)) (lf 3408241))) (node (node (node (lf 79791760605869320014209030) (lf 1008906381418037302) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1062944631225090188) (lf 8855464070661142249516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353681) (lf 7674476113383164837896) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085497268139327664) (lf 828753601907441700) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11879456905) (lf 1080983766665396314) (lf 11879456905) (lf 11879456905)) (node (lf 1396180759362289686) (lf 1116994970222919738) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 120410684874907) (lf 1044942874816839688) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 1044943978355015748) (lf 3293453) (lf 3293453))) (node (node (lf 2214813709) (lf 1116998268757737496) (lf 2214813709) (lf 2214813709)) (node (lf 14161584323) (lf 1008923970718318664) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 909828289194442764) (lf 15504007331) (lf 15504007331)) (lf 3227975)) (node (node (lf 1026915284114751620) (lf 1008918473160097832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 8634085152666482901082) (lf 1679437) (lf 1679437)) (node (lf 1071986469458690218) (lf 1044931880639922198) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 117656804573208) (lf 1597573) (lf 1597573)) (node (lf 1333091880732491784) (lf 1117019159478976552) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 121509793800333) (lf 8855491124144743727206) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177933) (lf 6272631660065350516762) (lf 16175177933) (lf 16175177933))) (node (node (lf 112711552835717) (lf 918839886428602432) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605737) (lf 1035927976699035702) (lf 35737416605737) (lf 35737416605737)) (node (lf 14161584277) (lf 1044917586049024008) (lf 14161584277) (lf 14161584277)) (node (lf 8121147447) (lf 7453277330577507614758) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 105557411561496) (lf 1220629) (lf 1220629)) (node (lf 11585104750433446281258) (lf 9150639005135377612858) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 53332690034775) (lf 7453151215494289850380) (lf 53332690034775) (lf 53332690034775)) (lf 3522845)) (node (node (lf 14966579355) (lf 1080981565829988376) (lf 14966579355) (lf 14966579355)) (node (lf 15369543813) (lf 1117018059967332424) (lf 15369543813) (lf 15369543813)) (node (lf 1062977070777794724) (lf 6051252713483388846100) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3162463))) (node (node (node (lf 2483134469) (lf 117656804573224) (lf 2483134469) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 8486367059599694495788) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 792721503602212896) (lf 6375989319) (lf 6375989319)) (node (lf 16175194347) (lf 6272631663363885400096) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187975) (lf 125353386082376) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 8855446061760190873654) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122609976533143) (lf 6493992579054663139336) (lf 122609976533143) (lf 122609976533143)) (node (lf 958573) (lf 127555698245674) (lf 958573) (lf 958573))) (node (node (lf 819742003734659206) (lf 1035922479140667416) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581231) (lf 8043744292016778559552) (lf 1581231) (lf 1581231)) (node (lf 14967038159) (lf 6272586616372495335436) (lf 14967038159) (lf 14967038159)) (lf 3326251)) (node (node (lf 1008911880453079184) (lf 1117024657037197336) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120453701) (lf 8486511192379956658252) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143297191) (lf 1044943975133790228) (lf 131407143297191) (lf 131407143297191)) (lf 3359083))) (node (node (node (lf 319495) (lf 94567328710700) (lf 319495) (lf 319495)) (node (lf 90673421238059478307602444) (lf 8043744281021662281772) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62128917192781) (lf 15570763893) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 891813892027105312) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2214731789) (lf 1080976070084001868) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 8412580091001303466042) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 7305703361494888349704) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 127556503666756) (lf 3449251) (lf 3449251))) (node (node (lf 6107127827) (lf 963872580610506776) (lf 6107127827) (lf 6107127827)) (node (lf 12953526433) (lf 9150620994035402981440) (lf 12953526433) (lf 12953526433)) (node (lf 123709957996704) (lf 6493992581253686394892) (lf 123709957996704) (lf 123709957996704)) (lf 3522875)) (node (node (lf 15235113123) (lf 1080969471201902632) (lf 15235113123) (lf 15235113123)) (node (lf 113813212455107) (lf 9150566962934502342742) (lf 113813212455107) (lf 113813212455107)) (node (lf 59930564976683) (lf 6493992586751244533782) (lf 59930564976683) (lf 59930564976683)) (lf 3539313))) (node (node (node (lf 9195012228) (lf 1080963975187660854) (lf 9195012228) (lf 9195012228)) (node (lf 3288719399) (lf 8855491092258906521644) (lf 3288719399) (lf 3288719399)) (node (lf 8855446076609906966672) (lf 5903624711100845686792) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974947) (lf 1044928583044513828) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 1035953267949748324) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957911) (lf 8265105217603160948794) (lf 101717107957911) (lf 101717107957911)) (node (lf 990912328639266970) (lf 1044943974328483848) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260687) (lf 7674755370644922777670) (lf 3260687) (lf 3260687))) (node (node (lf 10478164998020239933452) (lf 123151745351704) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 15235342531) (lf 1080981565829988424) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 1044942875085275148) (lf 1876069) (lf 1876069)) (lf 3195211)) (node (node (lf 88858040197222780681601030) (lf 981902372551442472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928551710733) (lf 8855473103149164445786) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 7305793441184017317910) (lf 1941613) (lf 1941613)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p31596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8560338214a0b70a6c7fb5059832a3f160328fc4a0af15e40195055883211f27f5c0e31fd5414e20e8f3ca0a307dc31186cca09f03bc04680a301423c7c0dc504d80ca065409f504b808a03b47a250498b260e8238ac0870e29411e12481e8877b01a41de471582ce1c54116473b8c3609d238ac73b0e291e163b08784a08b023c0cf903aa087065406c5041839e07da793c0911e4d1bfe22985c881771bfc05d503f80923d3281ec0ff088e036281dc0ff2073112406c46f38de6026203cc0650282006c03c50378cae119a25bc4b7096a3ca281ac7730dcd1b7602d808b0dba4062819c7df0ede1db41ad50318e221dd2817c0670b6e0eea101c20301753ede1418fb6a05b143c794502b81fe409a814c7750eff1fe43bf502781220a2406c43f181260fc237cc05b01761be43fb86e700ea00147dd5025857603627edc0bb1fb604ca1fac09307e93d067a0846aa047019c14580d8a0430f34232501f806e026280ec6eb0e714066218805b06de406280dc05b20330f1c1d446fd8dfa02ea80bc78d08cd1bf637e86eb00e91c0e38180baa02b016c0a78132a02717841ee46d980b61b62808c6f901753eee7dd82008fc71ffc3f1868ca01f19b41634fe180b6086401d80709fab1bac3a44fc3829e038410d827f0e5b016c7ea87a30e5a07fc00780051f853f5602d86ef0e1a3f82101cfd50405403633682c2a017091c15f4fc7802a02ec7e386d4a013042c175473d8f461cf23b8c7e90ee1401e3318f42a00b042c7fa477d8ec21df2379c6f301751bee37d80ba9fa3073c7e850038a0a121c28f84e48f2f019c3cb4229811208a27f2c333053e0d6a3abc7ff0ead1cee3e7873a84d3023407882691fc940063f787668db71b6c3c94fff851608327d6c6a90d921fb43ff87fc8f2f0a2c7d647638ffe1e5a3aac75510121d8a3f7c7f10fdd1c0638080ba9ffb0d4c372c6e50ea93fee1b28ff981de3ec27fbc44b01b13fd603281a1060604fa7f9c35f01ea06da39ac7f70e693fc60e485a504091ca63f487288dd71fa43754feb80be086c7f54fef80ba02ec7ed81389fdb20243aa4feb807201c237ac7f90de93ed67da82aa9e531a343648f290fc13efe3468fbf0f553f9602780a09fb3022402f81c91fca08ac39387378ff21cda7eacfd90e511c9602f8fe48de71be43fb86f28dbb1df436dc0bb0dba1c0a369c7250e5a1b4c36d86e70ef63f523bbc6fd01751b6605d86f90dfa1b4c36c86e70eee3f567ea80749fd31fa43bb4fe78e5a1e8c3bd4fe5839208027f1c36f09720eba7f0c071000604c27efc0491e890ab615680ba9fbb024c22280d89faf3f5c05d47098fd21c227edc7091fb31fa437e4fd78dfe3dac09842ad8e020ab43a5c6db0e953f5600383a89f6302347d847078fee1c1a7e9c05d007603840a78fb380e202ec7d986e69fa30a5c033830104193f3e3e787149f9b0c041744fcb831a04c27e4c7f70e491c463fc87108ee71fdc3b94fc78ff21bea0b7c08f02dd3f16085813e8e171c2c3e7872a9f8704c40388fc18e0e1fdc37347058ff21c127dfc8090fc13ee60488fb89eab024c7aa4fbd8db61cb23e0c7ff0f813eee39680bb0db61c027dcc29304813ede0e481fe9f6b02ec3a38fb38fee1be27d8c04d01413ebe03382971f5b073c106407f80c601fa3edc067052e073c10746e18dc21f6a7d5c04b00f53ea649d84d1126d01e607a807882e7023c0b947538a36128a371c6e30ea53e9e0ec81db0d291d8e3b183549f4b05840be46df8fde1b7c3b383528f4f0b3c17545518d9215443d387fc9f470c44357431386261aba3b5c76b06a93e867ad80328dcb1b943b14f9f8ec61d36404874c8f4f1ffc3d34f9d8a2a1b327cdc12d05ed3e660fd82f48fcb1f943464f9788ea19ca3cac79510121c627cac1190d293e4e3ce87a90eb93e4640487949f1f173c3554f8d89ca3e2e34687990fe21f927c4cf870d290ad615e82b501b13e1e016802f0af93e16149823c8907146c3118399084511e623c80c509053e0e2cb8f818d96128a7bfc32b1efb02440e88293047d3dee25f84bd02393de603180f700f13dde28c819703713cfe1bd8f3e9eeb024c226837b07e93dce39287f70e8d3dc606280d503713dbe1e28cfe9edb1de47b5c7cf0e153da61db8f678b5e1a527b2c2d105d13d8e06580d100653d863048f5f8d3216147aec6c90f5e1fc44004f5b83a63d660ea86949eaf01a422683b49eab113c1fa4f5388ae03627a8c51908513d3e34784c29e9b03d47a2479f8fee1e7a0e0c519085906ee0e080c103753d2e31386cc9e9311242404f47858e034c0de4f4580c601f27a1c0fb06c60b1a7a0c7730fee1e3279fc093089a0fb279ec5570d993cee2a986cc9e67024c1ba8f329e73111c79bc06906e60eda79ac063088e0eda03dc06301f201ea799c407088a0fb2798c44707693cbe36483530ffa1ffc3b24f2d83ea07bc0194f2b8a0e1adc1ea860509c61b243ca8f2990121fea793c29504813c960eb823c9e471a5c35485831e431fb43d6c7ff0f591d0e36487430fba200a78fc6271e3b14643664f1b8d6e141c1ea84e89e3314142724f17823605b278ac68f0b8a170414c820c9e270cd41988ae29e23123424780329e1f1834151865c9e1b1ae4166832d063d08560eb829104293c2e151860d04b53c2622e84631785) (ReplayFast.packedGroup 6 0x924115515181ae0314107801d1e89453e0cd8113028d453622983baa277113489d514b833a0ca4149834c85930ca47c242c18592030c16051498aca160a8a3c5170d99451628b84a2a287124427d5141821a05aa89fc48b094544f630a86cca2770dec1db47c38f5e1f0a89cc7e70dc2197287dc5d121f544de348859ca26b144c24584a4a1ef180c87b5133891612a2898c1f305d944be16882eca25b0e64254512b8912129a894c7e70f8a17a2893c489094944961cc859ca24708dc19551218ada17d288fc51507ce13e288ec71d1001446e2b88032a2330e1c2c051178ae215bc0195115891613e2889c5110d99444628c9014a04b0acc812510f834e156a323c64701b144368008354a217185c366510988a2441e14d8652a20b112c2ac51038bfe1b32880cfed0e3143fe11b85f6a1fb140c36650fb8ada166287cc2b90ce543de045808921e143d60d6817ea1e7112423b80d8a1e3159c2f450ef80be1dec7f48fbd0eee002c10050ed811a03bc06c50eb8a2a13fa874c0510145439e1f883f506ea0702872c0fd2111438e1d4903500e9064e0c990cea1c3066407e90389edb017425c88031eda04e286fc5730be9437601e83c30752436e81a80729d9f0f241e78ecea1b30a341ae900e808b011405150d78226413286ac02102d9434e0cd811302d54346313842aa19f13cc78b50cd82320b440b550cb80963d12864c19b027d431e28984a4a18b1244288852f09f1430e08690c1832605aa85fc1f7217b0b4c1754eff8c2e3bfa85dc2c301ae11f285cc2e306ed415e2bd9056a16f16e434a50b58afa1a5217fc2ff21670dfc1be8694a163106c05150af888e0eda856c6450da142ae16782e8a01f03fc80750a980ca068406c50a78de21e4c23550a5834604fa851c6190bf542867cf8352a13f192c368509d80323d1284dc56d0b2d42660d0828d06ba0c0c1a650978c2a425631f85f8a127106c366504380ca410a848c0d3036d19ae33586cca11f035c23d508d81f611ec23e866b1e79422e26f8166a11315540de5087834a0d32842c51b0d99420e30f86cca1030afc163862104ed40ee14681a520753d4e0d28f52a0ff15cc2fd505b8342019482d4f5385363d4a83ec453097e0eea77fc56d0bf53bee77d8f371dfd41ee32a85d4a0f3146c2524fbba0ea3eea83bc44708f53eee0778fbaa0eb199c366426f84de1b32839cfed0ff541c601883a0a0d71ea438186e70efa41aa837cf5b03ed41b61e88076a0d701d400383a6a0d312e409c50178f52405a833c75f0d194196168832aa0c707247e4873503fe08b4178906186320d326c6c1591b19414e37580749b1b054c6c65013a02604fa827c34d05361b4281ec3690751408679e81bea03f06847e2501b8eda1b2280ac6190d99404e08a82eaa0230c641a7834c9fe30dcc1d04fe781fa06e27e5c6c90eda0d521bcc51903790dde1bc83770d293f060388fc11f953f8e1a6829b1fb314cc3684fd3808e3d127e1c0fd08f53eee240905308f93dbe026904e9ed33f9c1d446f3810a1bca7a3c05f1f75080e02f82029e3301a47b446dd88721b72369c0610da53c2e0c48fd29013039481048078116404a402c0611fe1200e21d8fe28fff03ec7a3407d80d201f23fec06920791fe60c490148fef06247e147f18866406a3f4c085203d1f961418fd88fbb0f447b7407580b601d2038c05b00e101ce02d807280ef016c03b45e98d6a17a22f3c6b50bcd179635a85e489cf1adc27344e38d6e138a0ffc05f03fd02660428098845702241154167810e059a1d5c06107550ea603083a887b3022c1ec43a780c20e9a1d7c061075d0eb603083ac840b017c102420180be080209cc05d027104ce02e8132826b017409a413780ba04da098c05d02610f5e04583d687b7022c1ed422d811208b21eec08b07b91aa634b86a8863f1ae418f44e98d6e13a2272c6b709c91f4e35b8f1886471ae419143218d720c823e8c3331e15161634c85848b031a642c045838d32160a3e7c7f10fc91ee63f887b88ea31fc43a847af8fe21eba3e5c7ff0ff91d063ff8740802b1fa400a47a98fee40423b7c7f70f951db63b7876c8ebf1dbc3af47458ede1d12399c76f0e651c7e3b7871e8f3b1ea43ce478b8f521e2a38ec7a90e391f163ee87c48f771f743dd47898fba1e223d8c7dd0f611b5e40486d68f7f20243df47b590121ed23b0c7610fa51e963b087a48f271d843c947a38f461f423d0c7cf0f411c863e787208dab1fe436a47238ff21c8a364c8070d91200640286c88ffb1ff436447fb8ff61b223f3c8030d911f8640086c88d1b1f9c34646d78fc21a3200ac6d700291b5636a8014a0bf0a4c31f833904893ede02f8fb69f97041c02e8fcaa05f111c8174fff80ce3ffa801c6b720053fce0cb8ff29f0b02447c24f3180d23cc21f6c09307d9029e04680a6841b019c10643ef81260fba1f9c09307e508460338210841f019c107421380ce084a122c091048908f6048823c847f024411f424181220902792c0911e49090e0488242876f01a41db413f80ca04fa0a2c0650289051e03281468103018c04040a3811a028a050c08d0141029604680a4828701940a1414180ca050278bc08f1e2d05b6047816c82d7023c0b54171811e05c21dcc06907710eee03483ba876b01a41da4f5786f63d5a82ec0f91fbd)) (q (ReplayFast.packedGroup 6 0x83400c8091011e387c73a835d120639f247dc0c9005208340488ca511f6332c10e835d1d2923ee048835d11f5329605e909c9207086c65e8f4d194923be1ae88ee92031b2438f818091df088c4198315194600a419782470126006404888ef1a8238840fb8eff10fa1a7c16691ed064123be11186cb048e024c048808f1206240477f85f90bf6425436786490d1e140443d88ef0a36357a43dc69f0d3621ea481c0930032024401481f71dfe240628991ca90670d7c41948fb8432085c66b48478a1e47a2419d1e3062a328c419890111f647c4480832f0d72091c6c88847238e058471288ed10ea14348f54847920223ec366861f0c3a240c652808d012207944238811107a06ac04b8d4e92070324014820d10f2240c6ae4d91848e032405e91e491f7091c06480bd044623ec6c891e5a27a0b0c8f24d91844636428f2d1ef227a47cc34f91e4a3e7024c0488eff11de40546afc16111a923be30991f51abe23ba8f7c0930122023c27f84fd0d1e370e36785fc9b2338948e548fb81260064048802903ee3bfc41584db11f5240612380bd012600640488029011e47cc11189011a8238840fb82e71dfe3d1441588fb0356370c6c8814b1941240612380c9017a023400c8029011e0b0c366861f0c2a187446d884f03ee47bc48051f3811a02440478d3f23e2387c12c835d1c5147c61738d5c9a83023404782510492350271fc2231869368e049808d08e210a2419c31519460cbc35c86cd0bfe20cc6d18d5d0a12088c71f887d23d71a7c8f4c6971f5938fe0b08247019202f40498019012200a477f86150c3207dc16191f31c4220f40f288d89b470c5465186cd1066368c6cb88f3044635726d1c31519461b342ff8247019202f40498019012200a477f86150c3207dc1618d9710ea23bc46a869f1abd365e049808f0a6213f26aec0911b2e35740bb81791b4535766cb808d012234540ba8d4e994b02340488d5d02ee38fa419ce25017a3f4c01482e701920834046808f194a20cc43a816123d221cc04b91f11a7547a641980c90052083412380bd0c46186430f8879058647a2652c5ff1c4a02f47e982e70d3e0b348f5890306ba329430a8d5f107a23540b081e51c41357e04691f511ee210c04b82a103ca357a8fac32f0d721a5c2838faca3e70234048808f02c2025c7108d41049234fa652c0930122023c8f48843107a213c0b08ca4a3df025c0f28d3a92070b9c05e8fd31c4a0d7416691eb01260234048808f23de3bfc30a88d9109223bc481809702c20a846a051ef811a023c8f78223109e236c8e580971c4247c669e821918d147be166869f065e0c7c8f6c7590fde1aa28f5c2470d2e032405e86230c32187c16191ed23d223bc8f58900a3db1a5c421884f23d714248e751e98122079471091cb044639f465e821b1ce9473604980910c0e18448e651e787aa138a712c093011e144c71251e582c221d27cdc6a51f35328e8f188991946058447c85131132478c651816111f2024c0478e249c5b159c11183d50bd138860468091011e34ec70f824d1c41389624584fe9b8b0d7413a4ca584460f547164ca381260064048802923ca091c65182e703ee3bfc489822306be365a651d1e5019200a41068855017a023400c8091011e20b47a28ca51a76371470f8ca3049a0d741af814f1c2532960498091011e07944828eff1226088c65282191c4947961988883059a21b4046809106421d643d7835d04ea09c42ff86250c36078c48291c51225478e0638027027d47862e886aa8b5b16b434a50738fce1b8432c4c358d7202440478323186a41ca8efc61b0d9947763108274a3b7181c11183230bce47663e2875a9c231ec42c04d97811a02440478d3f1c2205ec6cb51d78f8a179a8eac08d04ea02f416351d383e609da8e8c7ed0d51473e35c832f2359473646d8eff11b1472e0b088f2a367024c04791b2a12b024c0489094a3931a4417651c7a38e24443068868a38f1804303886aa38b159c2c151c3a38618243018910a38724043008902a3831d5c3a751bf8dc61fd28dec5330ab546ee24084289a9305ec0ba8d48a373032405e82c2a36f1b843f351b58c7e19ca8d9c4910a7214028d8c29103ae083a8d7c28b234d46b630382230ff63fb418f41dd83ba077c34a51ab8d2a077c19551a9811209f438051a7839e083a814c43906de0ebc81483dca34b10f41b785a5075d468e2d283aca343041c7ed519f87de0fd428a9142a33b022c21d87a883d308640e281e8a337054c09b51998a8e14aa8cbc19d065205aa8cac0fb2327065c06c440f8a32103c36651918cda0d8c160518f81f6066406c518d88aa0eea8c5c66d088e11f28c4cf1122ad461e30491489e433c84354518586660d528c1c37f0d2945c60329170a30345a406c808f065545fe1fd83f91a3545f619982a31e5d45ee32d91798dc21fca562c5650ad22b1286dd0db074d45de0a98d0aa2eb17f430c83eca2e7065c0db517180d2131a8b7c4550da10bee07e80ef1a410bce179868305f51cfe3b0873ea2db0a341a6516b87a201ca8b4c091052603628b3cf751e7e459630c85f6a2c70a5c106432782320c9c29c8172a2c304140838d0ca2bf14cc261515d8eca0d527edc05d1fb5407680e8228a2b70724114515980ae00ca8abc5750d2945562ce86230c4a029a8a9c27d038e) (ReplayFast.packedGroup 6 0x1a5c33e8891235a22247ec862b11ba21ac47b888f1e96237a46ec6c30a663f6414d88890696224447585590d863f6414d86970c56237406c853311df03f42ad48dd91ba223c47a48eb8ab211cc8b880d891130c6436185330a2212444449142912b2b2c3248ace91231b0c2818308911711442f6838307dd22262998883a1a6130a184c5331fb223ec8de8ca30ab2416418484890982128c85b8f388d871a6c34e869f156623a44758beb11062f7428885310da20cf41a4834b068618ac3278649168a2c0c06c8bef065a2224361848b0d0619fc27d84f902ba0f4c19091d90bc92226288869d0d2e22243028baf08e61562444c6830cfa19fc36487fb0ebe1efc19085e502ba0f4c27e48838d361a745f5869f15661a0c340869711062d141a4834b06862c0c19688890a3a222c581488991d623a4368862b0c9e192406c850917de1a0c33e867f235a298c4478baf0c4e2222447c67d0cfe0f54302888d8fce1f142f2488b82c20c843ae879d0a1213923cdc7c50f3522262398bef09be05848ed8a63013a439c7a84883867a2aca43ec067041e00a406c487b8fda1eb42c048798a121adc16681611f191e563ca817e90df190c368485989121a52424c60f1091011e023807e90a3159c2c04849871a160241ac48b0aaa13ec8619134902f0b5409182ec902b014405342538126024483f41f991b6020a083c8330d5e020c6c8810711b6174a083c0c9005208340418d911066041c440885103f2242a083c0831b2220cc049808d0122094c08388151dfe186c2fd884904ea09dc2fc85630c120a740f1862b0cb609542c148159096032c064884f0ca618b4777410790f6020c6c88833019603240498091020e3afc77486a90fda1eb440a8653120e17847774815812602340488eff0c3617ec47f82770ac61824406c1e30b05041e0648029041a020c6c888330196024c04881f9020e194c77f880d0c1221e2083c0c9005208340fc81071ddd20360838093011a024477f861b10f209d413b829d03c6196c8c382558f5e1f62083c093012218ac316810710f9094e0648029041a20cc486888310aa07e60fd8eaa820f186c2fc408384aa205444c8083106621bc34f91e30d5207e434f869710b23504048808f0fda1fac3a682530f961adc34386b5189e30cc61b82f5050607240c681070e29094e44a8859019202f40468091106a0b0c1508d7104a63ad20fcc5091115020e4198255102a226434b886f10b23504041880d111a353c0fc87ed102e1f2c04680911d7e094c6bd48178d6a2364449480d84aa020c4198859011a21d444480971af507e6282888a810720cc12a885910de478c06480bd011a0064014820d106a205c0fc81fb11223d142e5888f03ee07946608d6101ba37840478e2301263a244488655101a020c0c6864311de3a3240bc8590126023400c809100523a5c6b28ea7049a094474d8e770cd219b40fb8593084e3aa475183f91111095641986af11fa205c12a883310da30d428c8d431b2e23e26a1c86d10ea245c306832f059a058428491111c7e244a61ac08d011e238404b8ccb186a23e247ec255102a20cc40b82cd11fa389447c886d11c202340478097186b05846a148fd91fa146c61a9015122530d671288f90a0a21b430382231c4a23e419781611869387e35185691e51380e2cc869105d137160f285849b4718147164d5d8aca1a647944d398ca61b42699cd5d1a720fe46994d5d87f60ff4701487785860d92439c69305d5205e12a8883102b20cc35742559066205440b825510e621da43ac5191b4521ce712851710ea05840468091011e38ac6a18223012e21f480a887284ab20cc40a88171c4a357412a914711d9095634b808d0122023c2848161059a0cbc35c8e2b1a8609546e24d5d902a0b3419786970d7217fc6ae850902c23716364875f0641357640b8e2511da208c71291e3194613544724ca38912457a46cc615212921a630e86cc90cb184c8e6481790ca136c40b4865a3c6205443486970a1a0cbc35c88650c221f843d786c90ebe0b3404980911c4a0c840b084cd11ca122426186cf0bfa17e42b186cb2232128a434c6970a1a21a426b88c690d30b348e748658d2e024c04884d710ca231c77f88c090cb0b3428691ce90af15cc32485fc902b205426e885e90670c5465188331aba236442b886906621a7c35c91031c4a219428491e89b47187c6d1486986621a7c35c86970a06146c4308fad10cf024c048860f0c0a219c77f886891b30d7446c4d5f8a1e142446a48db811a024431291d291b30234048827504e217fc313861b0c4a078c35c869711b219fc34f887310f2160c198850f1eb9236635c86a90fda1eb446d91c51abe236246dc6b911b6357e19888469abb0c54651886f0d3e47444198859011a02443d68d5d03c6357c6e24d91811a024415c91dc9abf17fc30d8625112647144474d5d811a02441ae827092071b2c13a4833862a328c419886f1a821a5c19b8903111a14346a787ed0f961adc445ce251115353e34f86a89a83024c04886070c22224c77f888e999714446cb49038d3e389428b888b0d9a142435b83370bfe47a247dc517224d23be21e86390f461c02421cd9f02ee3442419c08d0122023c41988ef11f6389428d8843107a058404b8d3e91f723ec173835f1ab923ee47d80c90052))) (q (q (ReplayFast.packedGroup 6 0x8fc6398c95a0a233f25f5c4b1103d00fe01b851d22e2034405f806900ca018c01f8ce317d633a464a83c10cd6339c24088131e7a3a8c6584beb8a3a45c40348065079237e42588bea99c701a467a8c8987920f44770403f807e00da63bc3cf1ded00fe28e803f0ab61c9628e9171104900fe36680d1019e033405f8363037e1564846866b0c4e0b1201bc03f079200da0e6c1c91e8d00de0e6803f00d2019401b8c1f07a23b8470382e702a6371474840df85061c9201bc03f079e239c0e680df0aa601a401b8ef7111f1b34409c0d1017e105c6cb847c806f00fc47381cd01be154c83a803f079e239c0e680df0aaa154c06880cf017e01a423e88131cce00dc7678f4b058500de03480651bfe0624070806900ce3ab413f80bf01a211f41fb80cf00b2008c3678ef90d9a32243138619083a3bc411f8d7d087a3b0401b8db2902702fc068847d11ce073401f80df0de7154c20b86cc82570a7410d8c3481bf034405f8069079e0f4477a8f071e0612846dc403f91ce0734034806301be33d44478c1f19f633fc1e58cef00c601a41738cc50942019464c8cfb019e016401280170ac21b346cb858f1e860e845ff8cdf07ee103c210862701d609fc67c8c75086200fc12c86f3102604ac431488f99ea018c03283c5078232746828cf30966128403180cf004a005c01185610d9a365c2c78f4307422ffc67184210c4e1864431888f18ed33d6034806319d20f1467540df839a239c67a806900ca018c2aa80df19d2325465885331d45037e47381cd19ea037c05f80d108fa340c05f80d108fa365c79d4d039a0636ee03480631a1333fc1e08cf69a07154c83a4cf18c421b3206fc8e7039a33d468180de905f1ca410040df85ce11c42aa855301be3cec0318069198a019c66880cf017e008c3138619083a0b0c11f8c7519be33f410b882e81bf033c05f806700ca018c1e08ccf192e32cc6618cf7038a06243668c890c46189c20e8cf10baa0b0c639808b0872168466e80df121b085c4864d03839a105c4738f3b19e933f61268259197933d6034806319fa0f0467a84a100c601a467e83c119ea34241e28d0301a202fc6dcd0750d9a105c23e4db3849a1bca6d7c0cf017e0b1a644c0d1017e199c205847c983f01a40338c1f1d5d32161e88e90908b0f4478241cd839a01a40318c85108a0f446dd484580c601a40e68c851b7a034405f8dbf108a154c2aa83cf1b7244d463e8c8900d2366e6cd8da902ee3472422ce95039a36fc0318069190a019c6d780d1017e120433688451b6507361e481cc908b086c4224c89a0ea41520e6c1cd190f23ec47341cd80c63224412806300ca31ec6438ea318fd072e0e681cb0dad3a9e36b87ea9d470544259881e990f15541e28c869d2f1de47f48f6b0eee00240994e958a8a239a749c5670c06160a746c56b0b313a2634784c4968b2d1466a4e818bb617642b5859c9cfb41d42404dbf80d236fa73cc51b224d39d668781891a1538fe1e48ee49c5b3b7c1e18ee49c330f0c76e4d479a8e38640bc8d569a8f05ec0ba8d469c5701a40328dd5029636a2710c4890a3644b26e2c219101d365e01280170c3e18741d04ca1831a468263ec0cd21a931ae28986cc98d331a463f8c6502ee31f2634cc6918d605e46504c6982f605d46344d8f9a8233a26bdc013000a438a6b2c61d0b2d35863088dc49a870ae41b24d41878e0f3476c4ca3862a1ab2640c6250d9907f67f086e703fa1ea2627c2a506b530de1b490dc986b01a4033806319a230ce73c821d1d39307e034806700c60f141e88cd0980732040a68c8e91cf2ffc41248af862a1aba412c8251806239c26c88ae9807133c26988ba904b209440c84cb103d2ffe0348065091213125f7c51b20292fae0a9881e8e17054464a4139840a1c2c09c4bdd81a202fc240861f08f52ebe05f80d1090211ec7bb9074968b085c6724b1d829e05546c74b0380d2019c32185c691bb237465d4acf84c20afa559c06700c6341475982191d252a4610d82191d012a2631281f3226e0ba2531c06900c633a410d8ec69223134441b490f8dda1de41e383a7000e01ca486c27f1e8d1b4e369820092173e7c1aa49098d1e1a4c0f04907838a23fe143820091fb414c3c848f7803e009401580311e22129a3b8c7710f0123d67b183b691d711541db48df8b6e469a46ece5b0436393a44ac37507d913ce279817291233e9c106488f848e093411f8cd8911313840b3488180ba0644380487f87061a52361c4f51e7d1a0602a83a087ff1a6c34f86970d863f641ff8681061218ac28185190a2221fc1a1889515222aa455d8335111d21fe3158b1915f22c347898649111e2c72340c33d06722a221ffc3310d863f6414d869b11ba242c34f887f112a0d2c4848c1f0c9603644448bff112214cc34186810cfa1a5c0b083210eba1d7c38e879d0d9213a42ff83d30a2e0ffc4408bca91bb1b0c34f869b1fb221fc44a834b1112224434186810cfa1a5c327864918060584190875d0ebe1c743ce86c909d2145c1e985ff1fb20a6c487891101b214cc1ff8bcf110311cc2ae90ed1ea10ffe1ff910f02fd21fe444889106321b0c7ec829b0c5614cc34d869f0d2e2374565888110fe2aec327888f1552146446f81970ab5237e28c834d01b206d60da84730ab9237628b86c31fb214cc88286c30d06) (ReplayFast.packedGroup 6 0x304122802d02d5390e0d68b629c731ad43018567225104866128609183501060208120921f03944874e2b886a4662703c1911ed91b7607286dc86f311641bc4c75866231d2431c61b10c51b5602f86d498ef0f2463b4889831e222241ac517106907a601d81e89bff11048d14df981fe462a6f4c28d2329378e07f900c900f10f44034805850a2012401c061100534d60ec8d34990f015c6434beb88622faa095c19f0255371608990c89b7f187487d4dbd81ee01f26ddc617224103b60cf80ec909b16c442648678c26219a6dcc19f219d36ce1488f249b2f0fc41f7848b06ea12a2369c5a50da5362e34484e899c3115c14a80d8998f3384663821b1d09338610b821919c136160e7820c9b070e1c8a24d818fae196a6bec1e50c2245226bdc28b0425355e085801b005e39e41d04d3585fa0842681c1cf042133f685990ae99f318242c04cf58ada185c2cc4ce9a2ea17da671c35f22e50eae1b483aa9953114414a85f10ca51b4e6bd86d2993b124429c84c0993314e48a14c979dd23bbc2f08ebe9833325c60c860b0c122f1260ccc971832183c5e74c978c0218143018bc6992b145c2524379878e0de2644c0f7058d211619582611efd1f7642287dd1a0921161e4884498f332ec63c817b191513ce25f830c81db046c279404581da0112643c2610b2632160e881f698fb122c27d4c758a123e9261ac69506ee30ce2bb8032983f0dcc7984beb86d60fe41eb4bdd8b6623aa5d7cc33043631f2531c1131fe9243630c857907ca17d247fc2bf0c420b1a43dc0fb036d218e11b8272909b1a3c7d3828b041d210602880a09077183c2c048138d36159443d86a88fd3183c79140598b4a23fa01bc059006e0f240328063078a0f0464e8c971026451c47346f7859e0bb237ac51b09511b6e3118f1c88d3071448641558e4e0802095c4f502d90376114873d23510266178914a806f00dc02c814d0966047c643881e810b064425c813280b3298c01b806500d201646fc814b010a322471f8baf0aaa45c45f58ee280b302145318037023e034405f806900ca009400b80dd02aa01646fa83d11da23b5436d847b0742155447d85931da604ac431405982aa021401b8a630132052c071811f019a01a403380590dea211437b8eb11e0209fc7f586e706be43942348f068def44d479946f5813204140a580dd00721bd460f8feb0dd21c1409046f5823e034405f8025002e1b6c23d847d074223ec2e88593025620fc48888528db7204c06880bf082a3cf473e44698322467204cc0e3007201a40338065002e008c6f4821b07a2056470380711c121ba437786f50e961b6c69a86f707ee0264123825908d2378a37bc06500d2019c6f4827f01a202fc012801708fa0e8432a8593055609646f146db81a202fc00b90b11f75107e1af8263a25e0d320aac08514c600dc034826302a90e26151833306b5098e08f82630aae12aa131cbdd019a02fc79e81b881bb037406786db04c50de677b83cd1e09098e0348845102631da06ec069023e034406e8263211a2112131c363019e3d0c803900f01a201a40128017183e05541c383a1226a164c2e5858907da32142fa8219109a20ec42083d507a23bea0aac3d1079e3bca06ec3630d9a033405f8378810b298c01b806902aa397c1318e57010a037405f8017014503761c4826d00d21b3420d841f01b90e2605f80170141037673383cd1cd902160348d5700ca3754082811f1c5600e46a38021019a05ac18c80cf017e01a41ae91971ca6402c03380691c96072414180dd010a0164012801704521ce439e86eb002a1bdc7f087e91c860fdc1c48e6f2092399a131c03714c60554034811f00ce392c10d8e2b101d055661a8a63006e055407080cd017e01a40338021002e05ec0ba8c951d5e360471c80a102d6091c18c8c7504d2098c7488ec31fc20714141901c98eb0084066816b063201a40338eaf1da231d47f586e70e6a465c8ad8ec2992b0f445314c7580d2008413f8283232e3ada61ac03701a202fc63a847b090230d428d806920ea05ec6c24c3581a202fc5ee909308f504ae0958069186a31f610c8e8298eb01a401b8a6318ea05ec0aa8c7d10260f3c6be4c7d80ca01a469a8f3b1b0645c45f54c75817e005c05184190a32047c2554a6394c600da36ac08903921b52531c06300d2047c89a8a6318ea02fc00b80a30142189c366806900c6106c20f8cfb079633ba531c06300d231f40bc8ca8911f1a3c25448258a36122425447258b22176a36dc6691e8511a62c981f6883b1b6c234403f84463c3201bc03f0a2e1c9401b403f806e00fc28e91710ab2209201fc41d079210740348067007e0f3c4478eac807f00dc01f841d14c61c9406880bf00d2019402c8c951b1637d41e780e3043609fc6ff8e09102641d41738f3d08fa378c6ea84070076056c0c58e0500e246743734c95807e10740348c95111e3b3a64ac41d043600dc28e917110c531ce071821b04fe1ea47ed86e7000601c2531c41d007e01a401b851d22e2019c03283c91bf23a945318863896220fa20ec037007e10744478dba883b41d428e917101a2033c05f806900ca018c00b802308fa31cc66f8c9909621b343138619083a218c11f8c9518e931ce05f80d108fa147403184af0782223c66e806322e2033c00b80230d9a189c30c841d10c6)) (q (ReplayFast.packedGroup 6 0x24c941528d817a032415f528b85120902943c0d7250d4a26144828f0bed483e060920ea50f031415f528585a20baa941c37500654a0609980090f5149fe15c8278a4fb0a4c122527b8bc208aa93cc38107d949de186927583420502904d1dd1d464822939c33323d949c614b820ea4df114c1db526d897232828eec2cf0d293c0e78183f09cef0b6434a4ccd99b61a52660c37319b52a466668cc1152239da8edd1dd23b549ae1869269822e1a5266dc2d305aa00ca16cc2d924d133366668cdaa4d30b6c0195267889211ea41bc037106d499614c820e98e7017c639526385de0bb41678316a4c3205c17682d30065333610e82171999497e48e84db13a549766768ecd04363aaa74dc1f304f1336e74d8a9119b504f609e84c8821f043c0888694a4b704542624c5798ae44e292cc28f058d439e231918b16cd0f7e7a890e707be3d5292bd257148a137449d525789a2135449b50a5898a42942605255964a2a340968964a4a700dc42e525186e60ee2237c46f08ee4602927c5670bc9493634f8f20a49718a436652498a6621ba8fed1fd0ff54896912825ea48f0c5c1744fbf9f7e461a922d18716bd093e316824e88db11cc23680d897c3269c26a8be08f371e6c78d5243899a136c4cd4ed3a4063b4a8d1c6b50a0e468a920c695186715d4619523fa20a00ca896c387225948f634f907ea4770e4c254523980ae0e8401881f6a0ff159c301907ea46f015c2545235899a136c4cb51c58926455a540c6110c062a0277ac2a30dbd095e321886f0ce240ec337424f8c221a6412787cb0ff63bd43eb87bf0cb60924915424f84ae1f5c3d687c1238a093c91540dd84fa03728c2c33320364612919c3171ec948c61e98ec2a45f01bc10f4e959d2a1eca916c4530da139be029904084af159c32d824b04ae39bc915c5670bcd48a616891aba35643c2913c6b51eba2142912c7450f6529a635b86b514d140ce819865c9e1f0ccc1518f0f244748441a952218c5a29328ebc7e70ace475a90fc5690d4618b42d4c1fb0b5148763b2874104b5486e2278542a4331e6c2f24fbb86ee0e8253acfbb14e9485e85983bca42b1a6477a521385322242908c6e10ed1483e06a847aa41b18ac905c51d0da148262498f2ca40f133c5d852058b9a1aaa8bcd1790cb9407619981af203a1b22901c44f07e14806150865aa3ff124c34a51fd9f2213928fdc1f505d945d622f9174a3f3117c22d8b30a3ef0a8c32d47d58f6a1f528fac44f07dd47ce7c58f1a8e73071c00a8739045147c62b5859aa3df15ac34a51ed853e0d4a8ddc08d012602f406591ba903300dc40c505587e2113c82a51e58ad218b42f351e39286133c5324bdf934a133c5ef51dd89b6133426b897aa3b7476c26a84dd16ed476e4bf84d11331474e062854285bf0b7416f8032a3a315c40f051cf81ae03141614ed39eea0fc476984c8a39b1adc35a8c04885b10b421551cb854a2a4a8d6c0d70a85468e3fd8f911e3546861ba83eea3330b748cac5710d29296652c86050c0e180452d518b88be116c5c5517588b62942887d10f0c0e18045415173a2e618143038a5ca2e72a043098bd08d631734358515b8ae215ac47a512d890a128a894c489094544862e285c3223711541da51198eca0d6a887cc250c1a2a025e7c03305ba30d253fc2a30352390252cca59179e184c53f4a598c16183452c4e578a1a395a409c611102534a60968d28a20b15dc34a50fb81e2028287cc50d0a122fea3e4c68f0f9143c61958293047d433e30f90848f9308242e4478b8f921f1c38f878b219d439625183871e41433e19b90cea1c7144c24584a3226a0dd434050dd8a1a2d5286ac61d0ad6172c2cb50cf812e10140c08387023e12a23b5c71d0ed54326287850d17852ef62868bbc967314342878b38977b143c5de50b18a26122c02b80530951427614f8f2e9fd718747f550958c4243e236fc6df0d5119d633788ff0ce93c863018f2110a1424e0f18f22a11b08342e44bc5978a0fc283fc1e51e45405628c9014a0ab11443685053834e0d52828c5650d363c8a74ec3a51d3941262cf8599073a446a80ec76d1fc913de27b8694a02b11c42ac500d8d361aa2803c04f014d21fe1c0887e9fd717443374fbb8c063faa5e2c0d7018a3eea53aca750c22183c52c4a7594ea184c5e24feb8c0e181452b4fbb857e3c0a7d6c04f01453e960d68fca9f1b0a741394f77842e0d4a7b6c71f0eda06b419a832b02ba43d41ab8095053a09d2792c6050c062f22783c0f30145011602282789e07111422886729e0312640b484fa9df70b5c8ab4ef986f611341f74ef7890e3ca245dc03711753bd635a85670c063bc67ae8582911b1ad42b3860311193ba626889809d6f030c0628eb69dc706b40d489a6885b0fd4222842c9db3135c26d8980919f00dc467489b806e226a462c03711893b567c983229da7035409f4ed185120912763c49300653b0e30190f09d830e0c1fa4ebf8ad617226c5cd8b0cf219ec2f4879b09d1362e3fd8e7d1f22362a75bc24500620fd2759c68f0981066e0cd811302d93ac607e84809d5b44740c14ea981fe0b1a752c03305be3a8e24a86949d2b1db41a94e91a0360d5a742c75f064539f635a91289cdf1f0c2c14e678c02307272fc1ab12dd38e634c8e389caf06b40be4e5383ae0a441224e4b8186) (ReplayFast.packedGroup 6 0x4bae96d829326aa43f4321886f06864a8411e92eb1ead4d869b2907ea1fb21bc76b89a7104e22ec31082570b9e26bc9b0898f21fa3a8493fd36f135543f645d88270c42095c4bf8ed7134e4d844c7838d0b9e21bc0d2864326da409433992671f86030c079937113564d5496d8237046a258435c927f12da0cb413c81e321fa3d7a93fc6210c8621bc19e8d4324fe42340f882e70d860dec7ab82e11ef600ca9b8c98f135e4dbe4bf838d1e424d9634f935d26c94d8645d88270c42095c49485cf135e21bc0d2864326da3b5c4d3936113561ad42b3936f204a19cc23a80d901024aac14b8349129e0c5c34f909315214dbe310864310de4db476b89a70d32112429d8673212a268c14e896d066a142479753618c424d829b6ced7134e209c45d85ff0c22183c3018609127a263c4d589ad0ae64d86324935525b621bc1f081a522d240947cb4ed79dae4d842b586230732165a9b5cfff0f2e4d9e16982e89daf263c45d8827256a26b44bf845d26d6182c2b58ed7135e19749ae93669daf4dac4c788bb104e4ad44d6897f08ba11e49b08ed70d5a0c5474682c0a6d722ec41392b5135a4d8449482a1127a3a3631281f31d194d8645d8827256a26b42b585cd125226bc9b0936aa58b0b449628960a6d71a5c4bf935d26c6263c305845d26ce1974152896d067a31ac4a793698672268c6a789610d6e4bcc3f653678fb21fbc6a79365a3ba253a9b1c51b0732128a9b0c6cb0b1e4d742515299a53200ca95ac6430b96187495a866ea6bf42ac17580531176209c42c85750aee00cc09d830d0b7a4a6a9aec48923b540ee32486d09d43115c22790de9cf719242e14b459cf62d146644e7b9cf6086c10c8e869cf739ec10e8ea099ab085c66a4fd5a66208747ea4da1a0761b423b8c1c5043236821c8c36b07b21dc41c8426584ca0b029adc8fb0a2e4d6602a84a2a3cf121c8f344f789ee0caa947c573251d4d5e311859ea6ab18f486f52af81220a549574d3d82f605d469e46d388821b4a9a9c29504894d46351934f83f64b229a6c44707753ff67fe8f0c9c2f3a2c76682171d55355628d84aa91df23bc2ac4d459a8a05e40ba8d549a8b35140bd8e169b2b3654689534b9b3205dc6d34da188824d2a6cacd9502ee36829a5c36907823da29a4c3c106d207242208f68a68f1784463533180764cc29a2c03b00e51c2e0ad870aa687056c0a88c92991f056c0a88c8ea683086c86d533f9f4e083a6facc93079237d299ec02b07414cee0ee823c912b113c44a533983ae16d410753378a4e040c26f816ca66b07747c24fd59faa0aa2999c5b10d294cc610e8070a65f1b3420b866b01fe11f285cd0b907414cb6306860914954cae04b8b70a6531a7c34e8a96a64f030406a847ca34311148d053258c42187c529809716e54c7600d931ca6470b341905321833e05aa0d1c1a302894c7e5d8812d15554c7601783a08293052468c4fab9f56158298dc56b0b9a1662148c1d70522083298cc44d06f60ef298bd041262b0b3c187805305d54c4e87783a9262300340098f46a61f06b40d58968a5bf185c96f41558daa0552986c62104e54c2e288853109f54c260858142a60f0a64109530583420512981c51319314c062188466a5ff0b4434a52fd8da24bee29c92f9889e0fb297bc6930985095622e838d0cb2095441d52f5861e1e9a979c50925e30cc43e5522b861e42aa87ac5670f621f1491585828e330b34286833121ea1c647f683209f27015c94144e59f2613928ebc69923ad27be4f689ef0c5a27c2977c60f17a14bb630f8627058140de0759036a5d712f40ee46fd80b61bf2974cfa7042120c6048808d04e220c2973c5b71e6d4b969428f84a07303e403181a520714b8e048829101b14b8621c836f074d0906120823d03be17d2095c113025541a60c89068a5bf15b42fb52dd8c7e19c296dc63f0bed31f62898c7ca5b3038c03a52d78ae643fa96ac16120054b4e1e18efca5a31d5c18f52cf9eba20ea966c14b029232ea6e7c1a91b9d4b2e25c890ea5930b3417a522ba456078c1108272a58f188415c8670a1ff186c87f52c5865a0d4a949c5bf24c9395e19a8e56a51f1854947524f8c06493a915c603245521463018850a24b188c89251438a22450a8c4c625252544fe289913e8613145c1845063806246220fec05f03f9387e35a8e1e9faf01747eb4e978506418a213c05d1d2d109621386cb08493da62d28f6900b14b0e1e6803d00e5436e39586ed00e20014100490f829e243c1e38f6b0ff2004400190daa583021c65052bf8a0e1f82954c51125514af628b8560a577171c2e1857507694ae622586d0a2f345e435452b7854a3cba95ac86f0c86172c81d8670a5670b5417552b1832e0a6c2ac92af81fa3fda558c51706122ac455084d312a9443688686a88c8f191432352ad8a2e1562955c341067e0362954c5310ab94a9e9538c250c162f42953c6010c0a2f4a952c27904ee0ac412252a3809601fa950c5f71b66172294fc08d012610aa94ec08f012613fa94dc13b1d114a6616c8ea2a52f15bc1cb8596917b22f426b84db103522f641384dd117922ce26a84dd11654a5638886e8a52715c40f68598a51309dc13c82b30489455e16791568c831904944867284b7088c12d51438a5e450a8f1d1e314e54a461cb848d09514a3e31e85f6a507)))) (q (q (q (ReplayFast.packedGroup 6 0x4c0620183f91a3d23f607288fd26014de62e485d6a6ef10cc2a783c508d54dd61fc93010bc21e3c3bf83d8a6e70bc4402530187f24c029b8cfdb084e4dbe00883a69d173a2c755821919d935a60ce832a89db067c276816e98f336c446e8c791ad2086c9b74d6982f635a26dac0f30836499a4eecdb5035606a44ee4db5925206b448f4db19b6a322c10d8db0a6df05ec6b9536d823205aa7e9c0f91fa548663078a42a3470f1c1df8cf689d703dc040440d881a13ac44a4e138b82384a75ac605234536960d68c748b8315ac3218da50b81384e2b586431c261702442c88510b5235e1118eb491271ae435a889291470cbc11182a31ff9228631188d6913f024484b48859146228444f8d3f110935b61ea8e389a7f088c049808d0122023c04b8d6d1a7e0f540b088929abf389428685091abe21d447651c38bfe094c8e148d78a360e6494f48d5a432235c28288d4a433141c28588eca2fb0cb47485065811a024439d44e387aa181490c84e29c2702f486a861d0cde19c483b84150cd5383606480c706993696065802b0c863f641da4d9f8c36094a446c6991119366e34885c09b2718348be4d519b4a35440bc8e129087210c6c94d4b9a9638340bc8d9e9a9b143419886b9035a3a426a3c1791a9931c665e810698df351c6cd4c6d98de4194636824918e141961268251197d40c606480c701060d3233ac0c9017a19d266bc3110d5932f6048808f20c9200e4019031111131be6378cbd04b2335a93fc57324fd412631190488b2f188c2cb50938ad6424a447c51b0732223c89253698d6a181428787caa64300bc24b90eb264213e29b2c50d0a122d2277fc09101263bfa431c23710c64d8613b935f81e2028a0f6c57103da44929aec5390da14d667b2928500a63e32975c52f0ab14b166c880828f7b1b8c3de50e9808626a2800d0012019106620c90e8a4b7180c913510d8d3e4432926c53f215943d62ed85c29fd7186c2b985f69f1b08dc11d81f68b531a8c2d44da18ba218747f58da10ce13b5e2b989998c9217da4a7c32d1e1a0d4c1108f8c904f1ae41968f2e8f8f0a7487a4585a4b64292021c827129e010c3e3936d1dae269c34c8585135e0c5c6a787ed18d6268c35b92f3067225822c2c585135a3b5c4d389290f8e4db434c897f133225b415283350d9a31ac281851b1346263c35b845d2271266618a8042904f3b5c4d3892900864db434c8827117649340f181e5127a0c4418782cf24c626bc96289990d3a1aa43f68817024a418c01991050412122c48489a304661adc9798960a58b010c926830f0622078c931882711760b3c42c8817024a30ca94dc57310b149362c289ad1dae269c494804326da0c4418782cf135e25b4152924d1d261ecc3d687330fae087c32e83d112fd49364d5857326ba1a52021c0430d5e26ba849c2910b9136e60f28e9286db0a5c4484155870213c41fa40438f8e209c45d8043135615cc32485f721be05544a782cf0d2a0e0485587a700a60744087803282ab1f1c02189ab0c92437c2b985f71dae269c2c289ad26da1a640aa896d0da21b34275936882ab1a7c11086a90fda1d043ab8f0d12c208dc7b2893d03c61f42021d0930085042618681a124d621640a040439dae269c2b3936d0086253c16790ab03c63c8c34e935f1331010e6dc893d12c2493476b89a70ace1ad42ee8585135a1f1c9b686990b424a6c3d888510b06078c02182e905de0b4c08f810912da1b349528503012a1b2438f818102c2144c4d14109859a1a7c35487ed0fd61fd43ab87e30e9a1db4786932306da4b24962827d039204241528154a5371a7c3f986a8a49b424c1988960a127424c34f869d129e266416b935ea1273b5c4d3856726da424c7b250fd8a12268a12dc32f04b51f1e3e38627127a18644d58db98b0a26b476b89a7125225fc0f282a11d261ecc3d687330fae087c1e88585135a4db432e47c98d2a17247d390fc8f8f493424589a309121a4c3478485131e161476b89a7104e22ec94d81251e224bac4d5862907aa1f24315924f0f8e1e7478d815d02c22584119832a8f933b5c4d3868f25d626ac2b389a313321a4c24286990da2069428e8db90a86114c3e485c9129e075c352887906562582975c6490da206942a18453089e17240eb85fca537122c24486930d1e1b2c25582ed05d6015c94d8f110c9207ac314529b8da206947e886ff0a85493676b924d135e3e0494d8057074200bc8ab86cb094a01541d08373214a476a94dc8171dae49344d78f810d96209c45d84a523b6015461a83a1059e0dcc852527f8c921702926cf810d96493402a84a4a49b3b5c7c083a106ee1b2c25282e30d5d41c600e9070a1fb0a5c183820c8d13013405345858d120e1c2c2868f1dae269c4bf838d0ea6263a344c9291f1e26bc2c2857313563b5c4d38827117621443d987b10eda1fcc344893d0c42095c2d790fd249a253a87ecf8f135e16142b989ab0d6a15dc2ba868f26da3b5c4d38699104e22ec19e834312da258419687e723b6140c94d803326b2449a344c6a90d3e253c19e927312d916162c28f8f135d161676b89a70b0a187c30a927f131d161676b89a70c8643f449e892926c226ac9aa83d325b60794437851d26da4bac4a782910d3e17243548f231eae1fb43448539097a1eb43b189a30b0a138c1c385030945) (ReplayFast.packedGroup 6 0x44689818501a610fc25c808518e649b47b58d1705061bb468a8fe11bc634429d1c37b17b94e862588d22a73f345468b8de384c2378a332c66509014e760ee8244a11709141fa831921154e5e07380e303b3343c07a8c64802300441b881d8802346849cb8010a33716dc10740119a1600440c280d318ca4e6c9cf80e1273a466c7b586ed00ee01c41e4803b1a4a347446f8d10a73f065c687539d98ca0044069939b096212cc6918d1d033e06646868d0f1a4a038446f93971f8200ec6884011a34231949cd8010a343030404050818882349a008c0d3002201b68658212802300440d08d0a802334942da8d270b6e34742208c6500da00440d28d2280db319406080d3041a0a440e78d11043a345c8408c651a3208741ae8d168023347425c8d270b42061417881370e1e1df49cc83af00da00340088fd7050a46821d5c3ab1a354e6e8bb815b032a343a9ccc4b907594e5e17881d981a60764106539584c20b0a9c9c2f104194e462db8d24a71f12cc685530188aa0ef279ac2851a4e09f468b8f35260146868d08d14a7130a4468a4f75851646bc10993891a213dce07d90428edf0a6c5ee84550056036209cc009001604e2075c65701d609ec14b82931a26345409590171a22037c7b9876e99d3349c06b80c3086e1104221843d1a4234746918d1f07663dd42b9928f19d214bc2404f758a723dd29a2cf191a494c663678d22a4d30454934530181ee319407d8d0f01fe348406193011a264d1498c820ea68b03dc63280ff1a4203ec68793011a26030c9a28d1d271e083a9a2c0fb1a1e03dc632814f0312022402d80ff1a42036c1e3890f09724d1469186e70f520a1436a538f806203141db5319886210cc21a8d1f1a3a348c6979318a603022414182191e16453e21a843721af1b546915011829e3f5609f8d0a845309f41248fd5202208a26c2c4ad097236127efc191031e062c6858d0d21ae343a7d3d14f18c93e5686582151e6b16d46924eb7886e3482076c06901d91de62de86948e5734647e88d1081db0ca40768453034a45a43958d1f09ea3adc0b985f31f291cae395832901da114c0d2877922d1392e2ee82448ef3036c02e8431011602ec3908329012205442a781b1069e465c725914b003600bc2b98e768e5749bc017919688f712b407c847b1a3a111c39587790b424c0479a472b80c61c9c39587231ed604cc0019161011e3f7c0ce91691a22036468a828d1f4e345a3bcc9071fbe344223dc4ad01f20a1c2d28779234a411c68f8d1b088a101c47d847a8ef31de43bd8f6b1f7a04cc007c00f04014a0607c8f450092344410b84eb1a2d1c263c8878d0e124a029c6c5b722a20eda9c5c06301ee0362815c27f0506345c8158d14a71308649c3cd19060a344a8acc37722b14e1668c83051a154e0632b86d4a67309ec13e827f0502345468993391a4d01e610b81c504fe10cc03080eb08ae11446918d1f011601e4687818b0eee3fa41e2938480f3022c2198061078a01e43bd8fe91f7a1ddc0ff8191031e0bc468590d71a19453e1e280611a2e03ac10e803b00ea1b9c3b98fc92702344c13f81c51ed207fc69382f108ae11446918d1f233a4b840c8818f095a342c8a78d0ca7030f1468b80eb043a00ec03a86f10f261bbc3a586e70ee64e042d093831a4e115c2288d231a3e4e1625792e0a707345c10e80eb0502195c8d882ab049234529c0c42f01d6406468f84511a4e195c06ec0dd08d54dfe1ae8d189b0b051c68541d9839e07641764787887e1e1c69140f581ea020203cd2e1095a12cc685819500f11f3607280748edf092410b82aa8a4704ac68980eb0ede1e343e68fe908820f1c23580dd0b421f6a1b8c3051a3103761e384410fe240641d680dd1a3e148c1b88d228e7f3614688422b850a08ac39f8634a6fb0a2415f869326f709841764155889e05528d0c29121970c0468c50c786d6432c68d4633864a03141498261108a0b142ee864b0caa18cc69341cd8112073281fc2f12073345481bd14b1a19405e10b821b1a2231947dac12b20ba3482095c5a5088203ac32b8f6918ca40fc6879377078a1e447f483a9075a0dbc06e84af1a3e04ac6914f6981d60a1c10d8a63878e1b4a3c4c40723411e1e21c84331a3e34840499038838709fc02f8f470e023ed40e181c90f46091c68a863505923e142ee832521e110165318d18825706240c38d0b025634321b8c433080a1f343b78fe90f1a0ea481b836907ee0dc468d44058502195c219863886e3225427890c681bb0034140865701d610cc0308703202e1e4c3b0846b01ba18da125c21d1a210376285836f06d20dc4009800d01d610cc0308c291856181420287870f121efc3f385e904960ab419680dc9b8b068409f801b078a0f246908ce380f63192402c185100a343c8268113028a34340c78d2306be14cc0dd4805830e371468646d58d9e349a035c4410b4a0724044828700be3da41d4821b0eea1dec7f48d171f7a2014178806b19c61dda035c0e100d6343c36a81032099338e6e28d0d030e343c07d8ce2a603007c03d50478b4a0da422083ae9f4f071c8234d898c4a3a02323c0d90c8e42b4224867296171ad45854d2f897a3e9a658ccb102a637420acc15302b2056c6c44d2b9a5609441248d2e9a5734ac1268dde96171adc35c8b0a9b834c046e083fd1a41)) (q (ReplayFast.packedGroup 6 0x2c468980e1016634540e4842f00be044c6868087002a040c6148c2b0bde349c22b84511a46347c0c784e1078a0dbc05d87770e063d1c7e78fe90f0a168c2d3888925c20f741eb831b063a12d625a85df205917be0e4842f0226343400a80590b4a1cbc0e6877d031e16ec691836f075b113c68f40e781c202cc68a842f018a02c468981131a1a0054013844720b6112468e8d271a4616940c781cc81c302c468981131a1a045c072827b1a42349c2238449088a347469185011a3e169427080e718ca038c0708d171a1e0f241d68b8681cf039469080f51a1e039c3c78d168a53346486c8d24816702cc3cf8d18816710bc06280b11a26017c0898d0d010e045400a80bb0e021ddc3818fcf1f7a1e8c7f487850166349c294844d088a347469085a50b76004c02c90171a2e17bc2ee86350caa4dfc16345ef805a4dec11f45bb885e0f141d44529822634340438015085e02c4689805f01763f3c38187850166349c3bb8fe9018a040c00d802d1a3e149c12283191112348c22984491a3a34842d290191e81149e68f8d27085e021c00a805f0e061e143bb8fe90e021e8c2ee8dbb0a4e138469184530892347469085a506de18d41d4845d07b1149e217802f00360f741ed836b07ee0e8468d40b3885e040c016845508ae114468e8d231a3e1384444836f016513ee1fa83ef0a2a13ea23ac4751a4610fc21d8d1d1a3e4c04402869488eb14a468e84331a4211d421c8d1e88eb149c23a863f23e914a625f93008a4f194c1b8c5ed0d2909ee01080270022036c07280d90896348205ac115022600bc22184370882348c6908d1d1ef63cc2058c371016102ce1ee83191c9502c6016820c802b005413d802d041a432c00a40ab8b761a5200ac0ab04f6040c017801b0042009c01680111a260a1c13f82831a4e345c68a80151bd24e2c6878c6501620c6416f83291a1a02cc11f8845204a344436786531a4602d408b84991a160fd40a78d1f1fc24a5444440b58b5a3492059cd13050e349c98c8d13050634541438d270be2347c2ee80b10652343418c827f1a2e009c00a80211bd2343c7fb8d21017202d4081802f0a96138444487170f0a1e941ee852706de12b488d8d1c8163344c13f8d170022009c13d8015271631940108de91a1e03647fb8d21050634541438d27017202ac017802d048a3e142f782b7069a0b6c75186cf1fd6192469181172602342c9658d1c802b344c1438d2708a2347c22a8d1d06de115c69180211fee34841418d1504fe345c05c80b5016602c413d8103005a192c11f824504c20c641948d111a1a071427088890e261c5c00a87a5007614a4632854b1bc53fde1438d270022112c8154feb8bde1a52404c7a10a59201622885ed233d1e7e18188048a4b1134042852518c910160c8818f1a16101468645258a8e10d407292c30dce1bc43cf879310120fdc79f84df0a493dd600881409e8705046854dbd9b7a34bc69181db03ae00c400e83b71a4e3454062844d1a3e17f42f08efb1e833d146324efb8a8e0f447ec8b929b7b00c41dc4ca58bc23452650c437088210f46908d1d1a3e024c3fe4beb84364b623b7c0931ea503de07a8d0f00c600444538d1701ee1dbc69248a78962054402f808b031610d42a780e5002209fc3818ca11fb61e9499b8d0c8fcb12b426f85268c8b0a6c031801101ee0d7465282c70c8a03623c7c0ff01011e361478ff68b8f085c82e8d10875b0e8c31580f518ca03fc0088d130b8e0eb410c8d191a2246441b1826b20410eb631583a30b8e19b468985a11a323d0c8c88289048e3fac68a87e52692178468d87891a3d0c2e1e384410f1a06440c58d0b1a1e0a349bf830b0b420eb2185c28d078e110418583ad81f603941638655095e151c7a083ac86171694689830b1af51e361e380e508820184142808901761ea43818f6b0dce1df43c6878f0b4a344c8d78d7b1a220bc401d80751eea342c25c936f20d11e3e044828508821e3403080e50e023ef4381877d078e004436c9399075a342c2568f751a264dcc0a2478d80c203943808fbd0e061df41e380110b421fc49cc83ad0026342c256814505e208149c3470f8bc218ea213c28524f50df621383a683b303e4040407b83b2007c692807b028f007c6de8d17267203d468780e706f6347c04583731a360df401780111a4210946e084310a9e0f2c23288a70f1e1e343bf87a917d606240c384df1a16343483e84bf028e3bec0b841d9a4de0764193d3911a25076622983b5097e342c25e84ad24de00440ec8d210e1e039469285b31e32349c14392c1064e3432387c1d91a4210dc38741d988a60ed425f81d90e1f349c23dcbdd1a49076607a8d0f1a160624940847a830b03d4074c1511a1d00460088d21030a065c68781a1033a069468591611a46054425881330e1e1e9471540e581ca03a40ec4de381ea343a042cf371a35004600891a118c900460088d1300be06146928197034206740d2939b1a1e342c68691611a46038404380851a3a4e7c6f18f6b0ff2346425690d9183e345c68d827f043600f47d94de39a4a0694691939b033a065c68780e1010a34749cf8d0d010e0044689805f030a1bb47f08d111bc602ea9cfc4430876349c9d18d1e9bc7004468980d3050609fc9cf4085833a343404381971a1e03840d28d230342342c8b0939b1a4a) (ReplayFast.packedGroup 6 0xbc9cb821b030a11540c3835f1a1e053c86d8f6b0225061e05d81850b72115400a80ad0b4201ec63280b102720bc4017801b0042009c0168011069a3a941da4185802a4e5c05680bb0b4201ec632821b039a3454058813905e2349c692818703860614043834f206d061e05d85af1a4e00bc00d8021004e00b432a86571a423cc424a8ea5266a09147ec861b0d9a11e420490de830b4e5c0e182af001620bc3a44139851a0a4c68b8d15272e086c0e64133a72202ea03dc13300be00bc00d807b1e8a03141da8495098502b602f8d0b015a31940c280ad18ca10bc05d802f0042009c008813901b245a414d8ce91a4e3cc475b413981f201ec69084351a4504ce02f81851a1502b602f813322ee02b2099c0bb1a4a16dc2d98d131a4e086c21b8d170a523482056c0ad016e10bc05d85a100be342c00a8103005e0ed425681331ed6436c1934135886a435a089c133095a0ed2073d1691a2902ee01780bb076d038601e80e511fa119c68f83f70d8502ee02f8d0b002a040c2178453089a111c6918d1f1a42064404580e501763f6c0708d0a8177017c6858453274102c602f8d0b002a040c058842f08a611342238d231a3e34840c8808b01ca12c47f740b1803602c46908ce30176345c9cb802f076e16841da805f002a45dc0738f6b26820c9a05dc0b11a4200bc1db83b50042009c00880bb01fe1ff43c6902719d102c601783b70b420ed402f8d0b002a039409a8d2301d2319408980e722ee0f4468b870d1ed602c47de86ed1a2601cc002820481d303d4074807a822700bc1da805f002a039c3868f6b22ee3ef41e886ed02260454689413581ca00bc1db85a1076a1254256805f1a1600540818191086a3fbc04381391a1a344c08c877882274e5c9618d1b25ce3492058c02d002202ec14580b080eb044c03a411584362fac089c00503fd039e02f8d0b020612b48bb813481c306148bb8c6481770a3402f8d0b002a040c0178021004e004406c938b01b603ec6328d0f029e06247eb80871a1a02d608c811b268902c66508d270b7e083a02fc0b100be01f614d8d2680bf02c402f828d1a2d017e02f8d13005a045408b8d251a320c14999821080bf02c4061801b00be086c80b8c6500fa347202fd397016a348c221805e81534e5c2d284691f6a344202fc0a900be044c6868087002a1ddc7f487011f7a004405d8d1d0b4a0164101801305e20ebc2568144817702c406b8117022a00bc9a240858df21bf42d0803d010902d601780b5086e1104690831b1a3902d602f9397015202c40898d0d010e045c08a8015005e1c047de80d7052634540e48059016a3472054c0b101ae030c0898d0d022e045400a802f0042009c054818f030e348c6878f5301ea37a414b8d2718ca345c689821b016a3474059c3c90da502c60898d0d022e045401780b3056a3474058818f1a4602d625f831c8163009c01080110166036405a8d0f05f6039c6938f731a2e195c21b80e101b602c468981131a1a021c1ee81c2816b039c69380b501750c6e25f8f308177044c686818707ba0c6c68f80e71a4e03840138021002202cc06c80db0162344c02f8087002a040c017802d01761c047e787a3039a18ec68a85dd21150f7615a8d1d016600bc2d083b6856b039c69380e1004e008400880b301b2036c0588d130226343400a85a508820ad218dc0e71a4e03840138021002202cc06c80db0162344c0898d0d002a10f418d8d1d0b4a0ad61ee8d0f030e0ad21eec0db01ea0bec1ebc3c50da6319218dc0b3022e0454017831b063b0ef434a85af1a490c6e0738d27087a009c01080110166036406d80b11a26017c0898d0d010e045400a84ad1ef6348c0c784e1101202ea15ac08704064c4c1788dc481cf03840138021002202cc06c80db0162344c02f81131a1a021c08b8115002a040c017802d0d9e1a54691818f01ce347c21d919d09c202ec38087030e8e3f3c3d08fbd0f0a22242968319095a0c6c1228d15039a3edc2d082f10ca60d3432a834f056a0abc68b431b8bba15cc1ee930106de3472070c0b3022e04540178d2501c23c6468e40e1804e008400880b301b2036c0588d1300be044c6868087002a040c01780e11a4e169480b84411a2e4e2c6f480ff18ca343c69081871a3202ec38086dd21323f3c3d18d1f0632059c26f863b0bba0fd2070c02701663494010801101b2038468a8115022e16b4017802d1fd61a5411f86530afa0aec310858b04f103860178113022a045c05980270042004406c80b11a2634942d6847501b6017c6868087002a040c34a86cf1a46063c05d87031f9e1e843c280e11a3e039e2f684fa81c3063c6148c2b06de138444483dd07ae0c6c18e85e30bbe143c25b852c816702c4689805f022634340438115002a040c0138c291856031421780e10166345407385011a3a149c693905b08ae11446908d231a3e063c27083c506de02ec3bb87031f9e3fa43c288890b764b841ee83d706360c742d185a70969149e80b8d171a320cac84c450181ce02c468980e1016634540e4842f018a017c0898d0d010e00540818453089a11546918d1f1a4e063c27085e10e061c543c28319100e431c632821b1a32426468b40e78162344c07080b31a2a044c686811701ce3474229844d08aa348c2808d1f1a4e063c27085e10a4e2832073c0e71a42))) (q (q (ReplayFast.packedGroup 6 0x112c68c80a900da344c10d8d0f0176056c490406d818616d403640eba32e343205acd250a52345c05a808118ca112c05d844b002220e441b829b01b102d622580110162344c10d85c718c902a6225801101ea03f463280a90436344c058c2990b6a21f2054c0fd272e198422580b101d634543738735016a344c14c80a881d703d463280fd0cc2112c0098011017601dc8bb814111f6120205dc3cf0792346c68e85b31e6d02d60088fc901be168414d835f0ca6177474b40b181ea319407e8661089600440488295255e410c03480371a1634748bb84b300ee40d49708d1f195217c42d08789075502a600880670b6a4b8c8d386531a2a34442ee915280fb0dcc5ee407b88fa1464240405f851602d202cc61b04f1009e0b98d0c8043004c01480190056024c68f8d25087234742d988f4802b0bf468c4013805e01ec68e80131a1a046408d8015085e110421f84391a4e348c68f84f506e20fd200ac0151a4e02a498c40158152348c03e80b10206004c686807b1a3a017c685801b004203ac68b90451a420054687890f1ef2319200ac05900fa02a46918021002634340758d17208a348408180bb1a26005403d8d1d0b4a009c07a918f06c203ec1e28c65089e4a1c1638dff0432347c32a877b1a221e8c1308ca50c69016603e80a91a4600840098d0d01d6345c8228d2100f6347405d8d130b4a02c4081805f1a16005402c81891a1e03d41eb40eb80f6347405d8d130b4a02a4691807d0162040c02f8d0b002a0084013901700b2062468780f521c231947b48d2080fb040c05d8d1300f6347403e829b1a4e169414682931a2e345480b80eb01be3484397877d234a411c68f8f331a3501f603e80131a1a02a469184f51a3e137c08180bb1a2601ec68e85a5205217841498d14820701ec68e805f271d02c601080270022036c07280d908923482054c02d0152344c14b93930152344c14b805f1a16064403d8d1d0972004c686811b0232005408180b11fde02240458d151a3e0ca472985f30d2902c60168113015b168410740a9a41602a468b8011051e02b40588d0f06c221ea056c0131a1a00bc0168089011634540568d1e816302a468b828f04f6017c685819100f6347425c801502063f6c0a781490c8a3192054c05f1a16064403d8d1d0972005408193970152319407a8d0f0266349c05881511fb502c601680890116345468f80b10be24d4a099d39700be342c0c8807b1a3a12e400a85a5202e0162058c01306523432054d39700be342c0c8807b1a3a12e40098d0d002a00bc016821b00b2169469380a90112022c68a8d1f052a02b622885f1048a05a41fa40a980be342c00a819100f6347425c810322ee3f6a02cd0ef26220eba009c0590026349c02f8d0b010e01ec68e80150042009c008828f04f602a406c938b01f603fc6328d0f1a42053c219926d263102a60098d2700be342c0c6808700f6347402e8015085e114422b844b0e06347c6918d210efa02a202cc0131a4e017c685818d010e01ec68e805d002a345c9cb80ad0e061df402c845108ae112c68f8d231a4202a61b784b9078a0e9a02ccd17272e017c685818d002a021c02e80ad0e061e9437d87370152346417880590026349c3678d230162345405d8d13039201ec68e805f1a1612e40098d27031a005401780110a5a14ac26f84e11a3e0fd41f685dd0bd608b418c834d06be343c366854b08123482058c07b1a3a017c68580131a4e345c3678d2309724e5c0c68015010e017405687030f4a00bc29684df09c2347c2f883f4815b004c693807b1a3a10fc98c40a99a2e016405d8d1300f6347402f8d0b0042009c00880a9085e10cc3c380d905f631943fb8d0e8153345c9cb80b080b301f4009c0bb1a26017c685818d010e01ec68e80150b4a110400980591a2e02a409c8c6480b30a34009c07b1a3a02ec68985a500be342c0818021004e0044099801301b603949cb80d91a42345c22484451a32348c68f835d20c2200a009c07b1a3a110405d8d130b4a017c685818d010e017400a87010e063ef43be80ad02ce345c80b80a900b231940098005075e04b47d9416780be342c05d8d131a3201ec68e8441031a0054043805d0e061df438087a30df61c4409985a5020600bc008835d069a0c6431c863b02ce19542ee84df191231941638ea9018a34841fa90191a3d02b603d80ad1a3904ce03d8d1d088202ec68985a500be0574685818d010e017400a8103185230ac17882db023a121408987010e063f5c7f782031f7a1df425d9017040a004c0e281cb07521cc4917411380f6347402f8d0b02060084013801101b6039406c8d21089211146918e071a3d02ee0168297016b432c10640ad888202b2058c07b1a3a02b602f8d0b010e0634081801509663fba03dc05f1a1600bc03d8191031a348c6868453016901ee02f8d0b016204cc6898d1900f6319405680bb0b420bc402e8015005e006c0108027002204e40898d170ffa0d74690834d01ca0b7c0c282191a4a34442d785b30d2a349c08d8d0d010e1c043d1863b0bba21120c2c02f004e008400d805f1a1602c400a80bb0b4202b403d8c6502720bc40088d190226345c1ae834d05be1ff469080e500ba073468a914b1a1a047404384951e8e1c040e287a31a2218cc1da411380be342c68c807b18ca02ec2d080150206) (ReplayFast.packedGroup 6 0x1e410e872a80f700d469080670022111c06c802b1a4a16dc8574079806a3484033801100f2348c22480d9001a31941e4883880f3003463283c90872022c01a8d21002a4e5c0068c6500da349c14081850db21bf42d0803b234e344201acd25002a003463280791a3a10cc03d85a10b6a349c140865701ba00d410e8d110a4618e201ad397001a319407a8035000e00f401d87f11a3634443bd8593039e1d2c0fb82470555037632b8433001a31941e393970dce1bc43b9879301b901ee03c8d1d002a0a740068c650022469c688803b043a03d4377874b2706083c0c3887c80bb09f402e40798b6e059c2db801108aa21f200acd171a4a005403c8d130b6e04e203cc07b1a42345c00a80690022072c03c84370862349c68f828f0126036203ccd191a2e349403c8d2706ba03b203ccd1703960054034801100f203a468f40e59c56348a03ccd1700f203dc68a828300f63484072800d18ca016c0ec80890e061d8438741d9839603dc68a81c91a32345c00a806900f2349400880b7051a0d7406c80ed058e0afc0498d270caa091c68f85e10455072e07b8d1503920a0c0068c651a3201ec69080e51a2e005403c805b01ae10bc229844d08aa348c68f8d2703961e7c0c88d0a8397178404487030e021d8439e8635084e195412382c281ef003463281cb1a3208646888d1706ba03da0e5c07b1a42039468b801500d201e40088d1903b2409c0e5842f08a6113422a8d111a46347c69381c50116241c1438fbd040a3d1a0eccd1900f634840728d17002a01a403c8d25001a319402d80111a2a022414180df1f7a0a340ec80d9085e114c3808d23040b1e7c4408d0a83b33454049884b1a3e16bc2d985fd1a4e178442741cb80f6348468b801500d234940068c650022409c0e58c87089a195468d8d1f007a0f3447e407b9a2e34943368015088e01b4693801100d2409c68a828500f637e41fb80790d9a102c20b8d1f1a3610f42f0836b07b21e0c3d1863a816311f403d8f4a802b14a400a406b880e11f200ac0151a3a01e4692800d18ca004469080e5078e10cc0358d1f20323fa43c880b11a2a02448118d1326fe076432a866308ce349c8bf8287040a321c10c8d1081634dfc110806b1a3e34740068c651a420f1c00a8d25002209ec689884d0162408c2fe93471a4d09ee03c800d18ca40643ba87371a4a07240768d27084e0a34805406b80d64dfc101c28d058d07660088daf204d072e144939480d7005400880932046344c68e8d1906ba34943318d271a4219a4366800d18ca0a1c10282191a2203dc68a830b1a46346421983c701ca01e42068d1b06d230dc035917681ef0a2456740159a3a01e4692800d18ca035c21781cb0d9607649bf80ed201e0b1c6938d210caa03dc689884d040609ec68f844f1a460c2c68a937d002a1a5213dc00d18ca0f1c072801120323fa43c8846b0a8a06f49bb8d0e81ef091c217800d18ca0a1c10282191a22098468a830b039203da102c00d18ca0394531420385221e5c13b41d9a6fe4a1a0e5c0d70d9a4dfc47f40f78456348c2f083ac81eb0f1c3e6407980f2344c2d08d2526fe03b469385a51a3a44ec07a8d210cda37e479c8447058201ec86840f59a4a4dfc0768d2700f2344c2d28d1d0b4244ec68f843d00d20034632801101ca03d41449027057e0b1c22982610caa348c6888219007603da0a3d0111a1d03de1e88547214e1f3207ac0e51a4a4dfc0768d2700f2344c2d28d1d0b4244ec68f800d18ca34542f080f51a360dcc79b83b924de035c69188ff0bf23bea07ac5e108b210f401e83cd1b820dac1c893750afe41ea076c66324b103a6049828d01b101e62d08138801b0034692405d84920aaa006c1d91a42044c685805d1a4e003468e85b317ba44ec01881471a3e4a4c69180f71a2500362758d172672076469080e501ea343c0898d0b086606240a883c5096601e4006937080bb13ac68b933903b2348407280f51a1e044c685818900ba10dc32b80e91a3a05449bb84b30e1101e60a883c500f103a60ec8d210c5613ac68b933901ea343c0898d0b031203a404480871a2a343407686d081d3044c68581cb01d2348a0e5c1d91a42039421b81131a1601742758d17267203d468781890e061e9468c81cb1a26195c2a5841d07ee080c68f8f570fca3cfa101c4eb1a2e076469081131a1603d44538d0e839716dc9c691511a6a0dfc8ff83ba8257004c7ba41139a32004c7fa4079831212cc1be407588660efc81e40619a3a031468980611a2201e46938f6901023192030c27f00c20394217812b1a4e114422b8d1f1a46022c1b783c500ea1ddc7f484af074d01d60098011031606446878d0b01ea12bc63292e10ef61df47de86f1022601d203cc29d00f23e9a0c3cd2708a2347c22b8d23078a0dbc045806101ca10bc009801103ae345413e81850eee3fa41d38d8509724e120c2cfdf03224e120b3cdbd2335052609c84531a2e05241de8d2f24e105261e880e500620d9c1b9837b1a36347c21891b124ca3454693865726e904e68658d7a8267004c8bb8ff51a31045610d827f272e004c00886eb0e5201dc08a917702270bc409f410386e64e5c2358d250cae2f7469340f99a3600f41e8821b270223f405dd13b1a3d02d61e483cf1a3a3ce468d40a98ada1672036c0b501f231942948d171a4a)) (q (ReplayFast.packedGroup 6 0x3ecc001803b1fae3444178803c800b004c00880890116021c68a8d1f1a1a075c19482c91ca605cc30d84ef0d9900060898d0b002a036c061800d18ca004c0088007000234440e2800b0dce1cd47e481ff05e2346400280211a2e08a468a806106be343c785808701d501860068c650022000468881c5002a036c061800700161b9c7e481ff05e2001439a80211a2e08a468a82010226342c030914b03fa063468640058226342c0008d11038a001c00586e71f9207fc68c801501b60034632805b029e01ec68787a906be0012005c0011a220034632803b000e044c00a80db22ee01c2000c113001a31948bb8000800b0224043800b1a2a343404c81fe8003001c0898d0b002a036c0068c6500b630a461580211a2e01b41a780010dce1bb437780770e421d2c68782a9055e06240d8860d0f52143419b808712010006003801501b60034632807100d60004002407786be3462036c0211a2e001c0898d0b002a00346328061000a06440c48d231a1e0bec03586f10f2601b468e8f690da901b600a81131a16062468782fb0322348c0c68d0d000e02fc05e800d18ca004c0c9806d00ee346c9c080e080ef015c1b98fa080db00540898d0b0312343c17d800d07a23192035c0150226342c0c48d0f05f6036c006906d18c900160108d17000e044c685801501b603140068c6500b61ea43bb8fb318e61b9c3948005095a01dc10083a50b420eec68e40618226342c00a80db001a31940448087015e345468680990e59008600381131a16005406d800d18ca03ec68781890e5a3464178835d0012022404390388013044c685801501f6343c0c480ff1a42036c0068c6500b61ea43738020800f044c685801501b603140068c6500b6086c10c8d171a4a344468c80ff01f60d746908d0f029e062400487a90eee1b9c7f492c300c2346c00380031fae3f6c0fd84ad0fe2021468e40098226342c00a80fb1a1e06240068c65029e0224043903f0011018600a80db001a45ac632403d839e0054061820c806b0034632803d002a036c0068c6500260044035807105f6051a013c1cf22b1002600a80ff1a42044c68580db001a319404480091a2a04c46438f6b1a361bb4961402187a2056c03b401580c23474036801508a610146914015801a319405d917700c234740068c65002a00d4689821b00da02ec685801100d245a468a8021004e1b9c7e48fb7025e249205dc0210255009e01080271a42018468e800d18ca005401a8d13043601ac68d808586e60ed2010c0271a42018468e8069001a319400a80351a26086c9cb801122d2345401085a101be3f24373813320d9008603680271a42018468e800d18ca005401a8d130042342c0c88d231e6e03e2010c4ad004e348401080611a3a00d46898015272e003463284bf1a4604cc1e885470a4a045468f879108ca040c8bf406d804e348401080611a3a01a400a80351a2609fc0068c6504364e5c008806d1a2a021468d803d079a02ec37e408580c234741b980848177022c68f844d22d102160368d1500c23474034801122d2009c690802100c234740068c65002a00d4689821b272e11542268d271a3e195c0458085077216840e14085895a005401a8d1304fe4e5c0068c6500b600840308d1d089a347c04587030f4a009c690845301c901b60138d210042018468e8015006a344c13f800d18ca086c9cb805b011207348d487770b421e8c375806b1a360dcc89d88eb1a3e349c2f086570c6d01ae01e83cd0f99009e03680611a3a111c034800d18ca005401a8d1304364e5c008808522d2345401385a11e72346c01e806b0f021bac394807100f63eda035c0611a3a111c01385a1076e0d9c9a6806b1a3e349c0088069010a45a468a85e11a4a00841ec83f708fa41dc33380bb1a46062c79e8d0e817712fc2aa8e74816b0624687402780d6347c69380611a3a111c0088069010a45a468a85e1006a344c0e48021002a09fc0068c650436004c06f87270e5e1cdc3bf8761045a18d418c865508fa0fdc1ed84df02c6009a042c0611a3a111c0108069002a00d4689827f001a319410d9397002202140e680e6810b005401a8d1304fe4e5c0358d1f01160034632802100c23474223821b010a168405a406b80c234742238069001a319400a80351a26086c00891691a2a44ec2d0806b01be346c7e4803d0dce0f3c5f5402180c2347406e8d21004203a4693843d0175037606e8d2300c2347403484370862349c3b78d1e81d300440308d1d00d20084693843d1a3e3f74217916919d23d5a010c0dd1a46018468e806900423d4a06ec0611a3a01a40088435088610ec6908d271a3e0a6c7ee407b85e2004c00881291fa901860308d2100f602ce0368d2680f700346328015006a344c13f821b272e02ca030c3a3002a00d4689827f001a319410d939700223da403083c70866349c03d8d1501220a5406c80651a160374405805b0f521ddc37e906b0dce1ca40028077025a07fa03dc0351a260034632801504363da469383a300c20a6c03d80dd1a1642a40478d0d031e4c6206ec191263101ee01a8d1303920224219800d18ca0f1c00a827f04364e5c02d801300221ea43bb906b0dce1ca4256807703fe04b47a14035852e00d2035c06b251e1e2203cc2e122b100d60338015001a319400880351a423f7468f807b1a3a) (q (ReplayFast.packedGroup 6 0x62e29c8491223d06263ec87b90b51061e2da9306830b14d40b9c64f0da1059e19b8331146d05260348cc0828f05ac0b8819f09f104f66998e00812b02546958ddd04b237ba09cd0b3076904de14b9086826b030c84840ef81de0292099c6b925e104c657681af15a904ae0cb81bd0253030c1a6401184460042088c1111d8d04569a787bd0b51044e2f391d9063d040e1679157247d04063108c6a81f3445c07bc1f3001d03d6198911d18e903b60f9926081d704340b640e99ab60ff473540e7809a3c1a072c04d0145038685983b881bf07cc009c6cb002644dc17640dd8a360e6444784a903de07d478840bb8932125c79640b9a1ce462c5dc40b79e1a1b941ab40b588ba40ca059c031047a090c14a890c815f0f9c84b40ad8b9e095a04cc099015a32bc10c8e46815b087410b8cac81333904655821b1c79006e016801b03ed0126024807e811748942c14089a22e166a043c61b046e09da03dc45f0cb101de1c183f280eb187c78e40718c06475a036c621057219da030d1c90b35017e34991fa80bb0e6c37a405ba62a48aa02cc0591416016434f8ab7067a2d241a18b07065a0d2c476869b17ea1a745ea88bb0d06122416791dd22ae44142b98bf700b6299c8f6822325a21d9202dc2cf0912002c019813b024605bc08e405980b61a7434d869f0d063f6455688e317b223941a1833d15fa2cfc196805f0a2e01745eb92b500b20a941a987650eae0c7c11092df17b6088c6408a5e80bb016c7ec869d0d3e2ab419e8b3f00be0d0c33e867f0a2e2bf41968697132e017452f86cd0bfe189c5d581a906aa1db428786c880bf1a7402d8fd913fd01760f28611053e160c3d9876d0e663f940ad821e80b718ac02e805b0c86016402f8bf70c021a7c55b833d1692018434f8ab706862c1c19e8b49065a488c32d406b8a1e2eca030c2a51415017e34f805f15320c24328864f0d3a238c47286cf0696036428b88ee80bf145c32786510d3a1a7c02f88f311e22f6c55c85330696018202fc30900bd018647780d880bf017c34e8b3f0d3a1a7c19e8aac80bf017c34e869f06122ab41a18afc80bf1804328862b0d3a1a7c33e8697065a017c22c90730cb21f7c3b6806120a646f2030caad11c623941a5846d0a1e2eaa02fc69d0ab214cc26e899680b71a7434d805a80bb1a7434d864900b72fd41848bd880b30ffc5fc403d8a8204f2001c0031ae6358c1248d6e8077067c90d4035985a30bc75640278c42189c23e40218e1632c200ac48926c5004e1cb839f09424982008c60123c9003e312859c801b0494858912e801707c409282ec801306a41518e591cba1784728400785de013428d80a2800b0a6c8c9400380063ae41288e86800709641268e7e8003001417880071a26044c6858001002a000c3cb8d111e6a4e22001c00d000600040048014800b00340018001002a0014004cd1702020a040594005800e344c00081131a1600540028d151e6a34440e7805e800b001c68980050226342c0068c650006343c0a7801501b6004c0eb91971a1a3f0401d8d111fa2098497240079a3200240898d0b001a31940018d0f029e005406d80071a223f843748723000209fc68b835d0582091c0f4400980020a1c693827f1a2e198c6924007800209fc68b835d050634541438d27002a030c13081d1058218fc11f40058002003463280051a2609fc14382830432345c6938d151a4a344468c835d0cc609841604005800202e400340038002005407d8d1704fa34541408d2704fe3e546894001802a00040028003229e0bea002c0271a2e0034632821b000a344a001c001001a004468f8d0f001234740898d0b18ca002c68980030dce1c1c7e48f57227612b42d0800f0ff1004621e843b21ad000e687800b1a26044c685800d18ca053c01380150202345c01080010012347406d8071006a000c68d8f39183e168425693411ed61fe2005c021002a030c39f81131a160034632814f004e345c010801501b6030c00893310dce1cd401e800b1a2900f60108001001234749c88214800b009c68b8001001a3194002824a804f000400a80c3002203fc65081351a41008600080091a3a0bc40108d13004e10dc2188d271a3e0dec23d40278226342c00a800d18ca348417d80ff1a1e1fdc68b402185e2002468e80b70226342c00a80db001a31940028d110042348417d80ff1a1e345c0a793310dce1c1c09b84ad205e3492010c0091a3a00346328435086e348c69385bf02910026220843f21ad00160e780150186083c69288df0b6a420468e40018002344c0028007a196044c685801501b6030c0068c6504263ebc688821d1a2e349407f80fb0b6e34846878d1d271e243a002c0011a26044c6858015018600346328011000a053c68c8d0f06023f4420f40058226342c00380b5000e01ac377874b0dce1dcc0898d0b0322348c0c68d0d0002344c00280091a2e005417d8021060e00f468e80271a22016c68a81d706520b2402c8e5280b7005406d938100b9009e00a82fb018602fc05e8013039e009c68d80ad00e900f600a82fb0226342c0c88d23031a34340068c650292064c3bc4021802a001c03586e70e6a044c685818d1a1a000468980050012345c06d80c3001a31940098011232e3454395800b838e08a2003c0011a2600140898d0b002a036c0068c6500b6) (ReplayFast.packedGroup 6 0x12be16c80330af6216200cc019267911ee29991bd032e413a23ac15118f511ae348868f02760472234caf90c1e2c52233c509169911969378e8888ab13949914451891221642d784c4889b12248a2444591de06dc2ad44438a1a3e92220c11d186510fe2868b12887b0b1c138443b9b5a10e69668dd8886b4db47c4816a886727e430489fa8863269c30189aa885f1d5c9914427892214e44418c98883310644d986031375107e29c9303083b067482744198c1218044d842fd85fa2d4c0d489aa881b26b40d689748813390c6094407911613e2202c63f26b90ffe349939c87c714fc8b743dd8d221a4c0ee8e5326a6170a0a3c14709fd0f6e30691f6843715cc10d400581fa00121ecc5cb1c250f5e2e585c0877b0f8c990425b8c0e096a1d7c50723cd0eb610e8cd487570664844424981fe092202fc12500bd0ea62a98db4874f146c91d43918ae639ea1c1c2b926190dfe30a92da836b14640da437d8a2644521bdc61721350dc630a935486df03cc20c436b8056418a1b4c6130f150d9e35b8d8a85b70b6c93543618c424a22127c6b5049d095e581825686af48d45ef43298c2a1902193c56f22b500ee27a803a863f014c7d0431d8a32158218dc31b07920f141e08cf286370c6c1e783cb19f50c6e77983d119dd0c2e6c78ee0860f04dc43742fd835606b44b942fb8d7245f216bc68b06410b2628d8f4a856b14e42898c9d1df244520e2c1c50d5d0abe34c913885571a64154c2a51d210a6e29d90ac80f7182c03d42998412078205ac60b01690a2e1668f9a85130504085811719290a0e284816123f90a068bd86a8800b112c002427f866a4ada13ec3350fc109ee34c85650c1e3d74424425f891642c4837424d8a621b42125c8ef08fa1562124c44b0cc908b629e86d084570364114c53b213d087e19b80970a1e1d0c12f421b8c92437c2fe861b1b65085679d86cd1b6a09e204ac0951a5634b2107c48b1c4a23ec2979143218a4d6c08691710f12130c2af905921a6130416b8c352275081607d81be8403131408590a483ff32749ae807d227d07f618681b1852e4cfa0c1c311215502a605488af147102a619a834f01521b2c091812510be21747d186af05c62704023818314a20b040d884892252490435581c98b1e17520d8c93703520a941ad87670ea228945229309025a377c649821905e5060e1718fa3126e049408f861d0c3e18547c78a4b0306291498481b11f7644fa0d8ca25025a270452681fb1486293c52380dd07aa28bc1a29055042637aa054d147015103760b08331035231d488093228153292428681c901ba292c0548c6b148e1abc18a8a39066a06c48679218839307240f4c49d0d9907264e081c90d5507661528ecc8393011c06e8123024a217c42e85d518661a5408182d105a60b8c66d8a2f039231ac0b88e23194e087410c8e2f1ffe389a0e4c15d02c2291c28984ff07c6438a06ec123024a217c42e91170b3a0e5c24f8ccc815307640fe8a3901ba1a6452581c90c2e1a5c529885f10ba07a46df80a9225e4c6c0098a51072e434c89389c1058229141dc82a518a612cc61841fd8d2e22bc52941e98d32292c0fa885f10ba07bc788869714a6129c2c986aa81bb1a6452581c90c2e217c42e81cb01ba07a405484a10d9907a60e48699149615b4172869481bb217442f8699149607240e5856d03d21a5434c8a4b0392185c42e885f0d2e294c06e8a4305a20b545178f2d252e4a442e885130a2e291c524847902c245d461c41e98c2e004c36641d98d32292c0e4861710be217409281d905ca336c1cb80a883b3217442f8699149607240e581cd8ada1a520e5c6170d2612342478f2d0152127c17641c990ba217c34c8a4b0d2e294c06e8a430d7e19ec33c8a4f0396073452383d5039205740b08a2f05a23dfc878832b24523d94176803103ae270418a849d008e0fcc6268cc710d20b020e6c5130d32292c0e6886914a1073634c8a4b0d2e294c28981cd240a29320e4c3d5039107365278655039a16840ec91092229076652786550d2e294c0e5885d10be1a6452580dd14861afc33c8531149211e48ba807b0fb227043dc85a9144a0c4462d41cd8396217442f86991496037452186c10cf619e4368851d09c6291c2988a4908f245d463141cb8d32292c34b8a5310be21743158da1240a488452841c98f36179206ec51b01ba0e640928123222e4494796848d0945070e0b09322837b078c82841838d5e0c540c18a38836306b435b8fca8307270419a8a430c1e15fc0e5869903061a142b286c90fce29343b686e11f1e2944152865d06b611648ba81a7257a29220c1c335039215fc0e58a430c1e1a64244834f10be21740de81c3149206c452386b70d921f9c38f87b10b020e1c895811f0622048c09282e3035a060c852924103760ff489d90b3215e39c20d8c1c90afe072c521860f036244fa0e5ca430a16141c5248a4721c643120dec1c9148611640de85030a16141c52492eb148d07262bf81c78d960716893912900aa42e20deca43066a070c52481bd035e24da0e1c60f091245140d8c387036106f6521860f066a0d3c5218699037a44d48958a47070e1adc96741bd9486047c0d8840303761a2401a41b18d3220ec3d887e70d6e31ac5234193859e48220c8cf9f05e9063e89c87cb0a9e44620c6c6170151)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0c31586d1034a03641a9829d0546291c30d82370afe43fc2fc809d080b15e497c42c38cfa1adc1368b270d760a0415289e684db0ce4012424b9706136c4be41c1895a151a0dac6b517261ad45be84cf1309033e30a92dc804b033c0d386b70d722bac0da8aed0a2200920dac6b90d6a2bcc0da86b715d610140e041b58d721ad457986b715d606d4114c6191f3906d635c86b715d606d429c81c184da2ba20dac6b90be6151423c80cf0a923182067c6b9019e2b5435a8af30d6e2bac0e082c3068206d4576824b08f217cc114835f18b9092e28a83e7223e13f424c816a84531ae423c85f3188d06d600b86b9019e2b5416188870d6e2bac35a8af304524aac0e081b50a22092a161c6b90d6e2bac29c8ae90a622bb4136c4cf12b9070600b86b70d722bac0678ad50d6a2bcc0e08af70452221c19e863f0c2a02b454389d10da22bc419f92ab03f6084c15e8c3b21c219ca0e0c6b90d6e2bac136842715d204c40e0426d8d721adc2898aea8383133457640cf8d721adc57580cf15da04c628885310ab620d42ac40cf8d72033c57b80d189b62572067c6b9069e1adc575895d019e2bb409881bb18860c4420f84cf15d1033e35c86b515e61adc5758511019e477c51740cf8d721adc575824d0d6a2bcc31f8af50c561af41518353017f1da437083da80d30cd428491fc80cf06a41ad406596622c8c30f81c080c70e4c3a9403782160502013d2690281005e0328017062a1abc00b40258a62156a011c1f30c4a380a00bc023002e214c4888645107d008e46780170d82203a00bc8cf10321b0401b86dd10e21a7c06880bf00ce018c28b86cd002e33c4640861b0c4e009401388bf0bb623144548f210ace1fa40f18b45156609b41fc84031b0d005e2ff80370dba21c434f806900ce494c37c88c91a9e0a843f982810f7618ac00b8617118a487c75f88c2802f033c05f82c300ce018c00b802303ee176c5a246f9806e187430a88bf247a2312369c6d305d91bc6096813c8ddf0b9c255402581a2009430d862707dd0a0e19882828ddb18848a346eb85c61ba624f86948dcf12146c146dd867a019236cc69319291b0e28991328ca3085c601443981324d0c0ad8151191e033610b8c9080cb239c03280cf019a10e4807887b257910e606680bf036e206441b86511136019c03181a901320b9c361414b997e054c6ef4065903220dc32880cf017e019c0318065057e2d141738db1029620dc032803711360a7c42e406590321b6441b80cd10f61b7437386e91b5a019403184388dd30b9c32846e780ce018c72286e59976086472746dd913606a440c46d98db2188440c88371136019c03186dd0cee3cf40d488dc8dbb206441b889b019a02fc0338063117606fc0d788dc8db320dc328806700c6033c05f82c7168a0b9c40c889b0db20a94355891509aa2ffc47446d980c6033c41b80bf058e019c6d88819029701940318ce5029637da36ac62d07b51b4e34984a88d8701940318159191a053463f46c189b622ea35fc5d316891a2e35b92be8d070e1c89f467b8bca325233ccc3f2035199619693228cb3183c8f446578aca3842328c06500c6194401088188ca3033405f81b68c9f32341e18dd48c8b14cc8b846418ae619242e446398d9618d21bcc3791a0a4b4c7824637890e2ad22e2c6910d2617149098d9a8c6b17d42fd8295267518ce14983fe86f30de48d18cfe8be717cc573845f15e917ce22d846315f117c63ea865a824f18b409386588bdf12e426245eda69e46fc80645eb90a21f0c92745e7834a1b420bcc5e7108505d60ba817902ee36aa0bac00102ea35622f3cd4b02f605d469d45e58d260bb212dc74504b5178e243828289e313c422792788bbf143c90a45dd9cb635cc0bb8e3281d303a473945cb8a2e12aa2e3cf11095117068ff9298892f126424b803287030e048ab44418d1e110209ecd33027a34dc2018e0a8b7f288c4e282a313c116ee75480d70aa516e63578f8f2252449c24483111e6e08020ccc561033215622dac5070ad218b427145a7a562156a23bc4770ce516961d28c6e8b472cc40d68b94846b186c2bd82350bed15fe11b873a88cb143c2868bc08803024467041d3833a43320d0c0c101aa1202093c40107f2179208cc4651e9d04162878b6a81c71244261403985d60b5401c87a70083068409f40399b6e37ec020803905dd01ce0e88f84808335e46db8041250a05e471a90c102320baa020cdb71bf6398c177817b1af200e682582691d96047c67580e305d600e40a68105024e013c046869303a60b542bf80730dce1ba43b9870500823b740a48ee1098a12cc970881f1f263b9a2bfc3cf0afe015c76e457f87920f3c77081491db9154e07f8480895b12b48ed8b97099e262229dc51908e219dc21480f10a75152e72b850d2239022e1998611053e07940454547a3b626845c084d917cd14ee2148841084514be5408a790c0e306a296c60b0ff514ae2b288488a5308d40f0452782721722292d3630d1e4492291c5d919e906460c883548a031d449a844fb835a13d60b084be89df1a64304813289cb42849a8419ba64647049a8411b82e205bc0cd811b005e03541db84c889c31a6492d4321a2ba1d5c3b183210d161f4a0cfc19f02dd12fe3aa932289771a6422144b986e60f8c1db44b78ed631d225ac64921bd) (ReplayFast.packedGroup 6 0x36944be406789b61a1c0334743973e3b645c7457f8afe2e5a0b1c3090e8604c4184873d0a2e1dcc3b085090c121a6401287cb0eca058c3c389890f1e294a3c3c609004a1a643e5876523d21a743c38a4482c71a647a586cd0586186c3b0816315ee2e045b98ba70f2705842438eb482c7182434c802523d21a7457488b1115a2d940b18b7c8f2314242878b668f1f06a41c4478d81720b24996478b952e147c54c42318bfe421411847898bb639923a3c1a90e8d1e1e15183528aff15fc6a6478589164c2a3c1c50d15351e062868aec8eff142454c477d8a122baa3bdc50f0a1a2da23bcc0250f961d941aa8f2f0b460a944ee4777834a46b41a64775854617723b9c33506622b5229fc0c501aa06da05cc0b904622daa1fcd39d04e909466988de104a237c20a9c15302a232dc65983f919710ff61fe840388060fec1fc8d7488073b6c2018d7687fb35e477383fd1db9102e29892a908160df20b9c53f02e51dbe59284cf12c91dae26d8b288ec32e344be84d516e91d565248a25148a1d2449b474ba6464704145474595de2cac5c78745153a2de44c08749835e1d1e485828a8e8b2bbc1968b2a839b073456a8333145d149e34786930a4d1d0e5d4898709aa2dfa2d3c5a70da11cfe184873d96f2260426a8b9e82db05b4075801b225d1cae926872a814b03c405245c78aca022e04b808a80770d1431f88d900761b441a38543018a4a1c3234017802e171a200c0170801125e00b84968883005c22045a7802e169a2e0c0170b8112be00b84ae863f005c18f41cb802e072a002c017000903b600b80ec81bf005c06f4089802e022205dc017017503e600b80f88223005c088473b802e30ca39bc0172481004e00b8012815b005c0564103802e040a39ac01722b101e600b80788e67005c7c94647802e191a398c0171ced1cbe00b91168e5b005c95a472b802e4aaa394c0172505064e00b81928e4f005c66d446d802e11b2237c01708dd1c8e00b926085b3005c16c42df802e0b7a390c01720911c5e00b8c3486d7005c1b54715802e45a2389c01723011c4600b90248e1f005c876470d802e43ca385c0171e59036600b80d88067005c0194709802e3c42383c0171e291c1631f8704807718fc87f82370d22425c195803b0da11c1611b84050da115462a8920d20e51bf60d6838889330cd403343e78af247fa118c60f0c122dc2116c335066e28e2115c1e3242905ae0ce816b093210d2057c0170c3e18fc46c80af0dfa09041168231204a3e5c11542418c3e18fc1f380af05260902381c4b50ae61c067ab85c88dfb005c06b80c501aa08aa37dc61124311be6307860316dd1b7631f824c8d8315943508fbe8d7b0d4c3b38751062225fc1458a9a8d770c0c9824687854a27a2342c61f1f3919be2b2866e8cfb005c70680ac89f72e4427d8a9e8cdf0b3435190672645191634882d31f0a0dfa16bc5090ff63fb40b0886f0a3a0b5c034463b8c22180c527446188e2187c31f890d1fb219bc2308535076a175c317c573254117ce30c899884b7096c74945f18d3e12b20c7c2a5031d17ae37086090f8e196a2d4c98709b62e522bfc2a513e5151e6be81e5053e096e12d87b28a8b0a4c12084772669101684b840506fd118631f86d0844b190c2b9822506e10e3e166869f0f9d0a9e30a857306e23a8479f82a707d9033e2eb80ce854f00c4846422787aa17aa112cf3f08ee1f220b2c4770d29058e1ea8507065a14b49138e39111a3fb41c5838f044e089431782a702c60b5c75a416382c605947e342a788c20a9c89c44fd9a9e2a7210dd27f07223cfc10d44ad804a47a20c0c097030111de93c84f1213d10de79f87c888270cc48f441cd865e0cb451c40b98c16183c5ce40258172009489a41b585ea1a52012c0b90a26122c2518055004a0a1c1618e25036a073427f816905ea4bfa0e6c0170a26122c2518e2506ea0f9c16f81cd21c50b0e28982c285eb005c82b4287802e144c29c8f0106fa389424584a3193a01541ba82868587005c2988ccb0b4e0932143cbcf227509b6245869481c714e4071412f8c924b5a05cc0b90ece1adc0978b8304da2c9c35e81ad06a902e600b86b70d6a2e2405c8b8b0c2a22e401286870cfa1fbc3a886a9171a02b41a189e7170e3e6454c40b98d6e09b459382870da202e435b86b51712009414e82a3148e186c11b90ff0d9a15fc2fc857908264be205cc6b70caa04bc5c1826d164e1ad45c486bb0d7a0d4c3b486e10cba2fbc05c42878d6e09b459386b51712009431586490c7e2e1c5c58343050d04be35b86b5171200941a2812f0a6a427a097c12f228d02fe05f8388825f1adc23b82c3171a1aac00b86b704da2c9c5c586b51712186c52382a31172009417a8fd90da22dd429b834301b22a6406d812e85eb1adc35a8b890c2e19242ea42879532279c35d8685054a17c42d4412f8d6e09b459388b7116a1ad4343867d0d761af41a987670ed21d4437082f705ea196c32e812f050e10dc38189e70ec207ec31d4477802e1adc1618b8d04da2c9c35a8b8911720094343867d0d7a18fc30a80ad13ce0d0c1a38b87153203640fd847705ea0a7485042c3802e1adc1368b270d6a2e2445c80250cfa1af41618b8b0c7e18541a380d908ee0a7436f42c3802e1adc1368b270d6a2e2445c80250cfa1af435487f50eda)) (q (ReplayFast.packedGroup 6 0x31ac842870516dd11861ea86c91cfa08847b6422b824e12645cb850d16662e7c34c80250456294c308901d13e508ae0938499172e14345cf869915ee2ccc3b98067004a33c4289851b171a2dcc0b0860f0a961fec08f8f911fda400c9918b81154a11841678ba704560bb224cc12700ce12642a2d0cf0ef512663b9812700ce102c24c876b035213f6271863b0df6146c89e44e38d2e00947e54499824e1dac0338cf10a36144c20586970ee6049c01281a90382118437c8fca88c3493431f88d9044a1b440d28711019d102e3a1812780ce049c2878461024e019c287830900ea13545b242a9a4620df2093c73f0612145c0338cf1045a049c03a9147227a0aa4599932503521d145d38b7317022e3424383d5093205741a1840b025a2a9224cc79509d1102e16890f1260a00c41f98d3701de375a154c3090a2e33c411680750df60aa434c802502d706a47e541278e7e102c03381270dba122c985853110de05aa093caf702c60c245c08a5300ce2e342438127174e1144230c07516e5049e093806688170c24116873f0462102c03344518f36368a207ce850d19102e34c80250f961fb426a900d164a2ba45bd82d70c8609345ba42f389aa2912118c23100cd0a2e28b910284631bec230863a824f18fc30a86dd08c21b4405cc5450809019e03388af017103ee19e8a9c81730a2c05c850301f61b34093877b0c3214342848b9717262e0c34f8f2109160e1c25141278172019c14586c70462049c05c850905e20c2499485030d9a03ec3c88f4b0c32291c5c4907f13cd0a2e05c806705130a2419e878285130cf428785030d9a1dfc54a833909164c2c298837d0816103c86186f48463019c19e8aa506122e044c4833915ee1d2c0b1c15d02c21e145c640b982c608c44c4828901722bda144c33900cd02e605c80fb0d3200943fd874d1fda019c19e8aa505164c8c5c0815d02c24c0c5c6423180ce02e407d8163004a1a643f387b123d219fc34f858303c648ac99489470612136c54d41638662019c0b1833915ed058e03383390662257409984db15d904ce4ae830909aa2ba207dc06701f614342848b8f170a049e19c813081f72e7c34b8067017203ec3f6813306722bba07dc33d09f902e62ff90850171019e0b18067024e03ec3558b311656182434c802513ae1754118822d14720a840f2821f242a2c8c5f78b2e84633e8c1a382d10d56049c44e8b2b001604bc1188b290ede122422887371f8a0a1e6ab912a84632cbc2b3800b00fe3e8c546889d0a2e0c2416185a7030a3d2c592925505122c9c28e920302722c8c24383af09c60f543cc8e0519361ebc3a888511d261dc417941278a0614342848b290e8a2c9a07dc68700cf009403380fb173a168c5ca86990462143419a8fca81f7019c3c680fb066a1a640dd802508861de44bf89e90a061dec28486cd1e962e0c9768a4904be079453f40fb837626045c7850d03520cd43c6802513d60a9424c90330eca117c3e58b6b187a146c7a582c080cf019c1848517050e232c2d38537051214d428e8163024e261c0d48b7f066a08c416182d1068a1b3406c89f101f629440b6829f03ca0cac1a88221243903ee4c38fa3154604b435789f105a22e2c7a5800b0c362dc482a807f174a0ebc1ea87991936375c3a88d8d01f60bcc1738cc6850f049c19a82310d320b0c28b86cd050e14243c889e71e9618641528a4717123a546dc4287866a009413f8fcb04fb06a4490412780ce058c5ce89810f1a0c2428b88c10b4e14dc144853505862e1428481a9066a2de401283451f46036454e89eb025a0a9424c90330eca11643e5856101f630c2033c6ef0b52058c37780670a1a14245c19135050e0702033c163197a0b4437787430c120cd434c802504fa07043f787af09121a542b181c10912182401286990fce1b843e28cf90b060e1c0f187532256205c09282f50e6e019c5b98ba7024e2e8a033c609004a1a643e58765201a019c4c146ef82c6145c18486cd0e7a1d1438e86ee8e8b0d1c29884448e3b142418487608ddf0cd434c85ff004a1c748f583430ddd1c7619a85ff004a1f2c3b2898903520d52377caa5128e154626a8a9682c7058c4b28b311656182434c8773004a1c743578fa3151a275c3a281bb165206ac28687e70aa21ec48fc8b230a363d2c51c82c1054235840f283870dde39023a2cad5113a145c18481310b4e2c94593851d090e14240b084548e3b058c343c96516661a1c3b546bd89121cda343c30905531354592418f8a3a11520b1c2a902c61aac3b98fa3031e2bd42d18b95130e2a8c3a484bf16fe05840ff8b8a831f058c7d186870d5e0aa43b9818f0e8a143438e8b7713d20a9435e47458c121a643bc46878552058c35587730e8a07fc343418f804a2bbc4e88aed0f021a64304818e8553058c3b982a88aff1a4c8a242a982620c247d1868705522bd44c38aa30afe2e2a154c6990c120aa43be85090efe2dd43a3897c8efb182434c802504fa1d4413f892113ca0a2c4e342a9804a25743be89d103520aa2343caef13022e1454e857f835213d2213c513084d058e0b1857f0b5316a45d4457f82c61dcc0e084890e861a64304871d0d0e15fc57b471d8a061434284842717051a1e3048699004a09f43e5880123d21ebc3b2871d0cfe33e41c384a7227e047c033895d12fe) (ReplayFast.packedGroup 6 0x25e42e38920829707340f2829f029507364f286f113c505fe54e898116f21bc45b54133815a033c0338cf11f1e146c3828133249a1aac24482d10d2a3e1c8528163a1663c62099c0ad068e033c03380ad068a3e3c1098cf10a361c1482a82310a2e0514057869902022c9c59689d7151a2cbc92a8b2303f60f546f541018376009419a844301f72e444f48b77153625fc0fd812d1b9d02be4c08b8f099e2de2056c0cf1f46040405680cf00ce03ec245829b044a107c12f814502fe4ba40578b2d13ae2a3492a8a3903f607946ed40af80ce033c07d829b083e05fc05681010496089412f81330d321dcc0b180af0c7609041568a491722151c5c9417f8c86173c18392ba82c7019c12580fb044a058c289848b086a438c27f4163a09e18fc30a834d01860a3493386728267051456a8aed150e2744517895d15d2079414f81af025a37341028dde81f7092c08080ad00ce1dcc144816301f604cc59381cd1519058e0678067249a058c28d85b882671dcc144869901f604cc154863b02fe0ab66a6829f0ea905fe5c88b8302fe2a6a154c63f0eee1b420b1c0670ee602b4080824b0512033c0e2877b0d96058a144c699004a2b5457689d1145e2bac308829f0a0a3cba125c0cf1f46092a05cc63f0c2a02e2125c0cf00ce1aac06d85370a2e41d42b08135069904ce4f381610265022e54f89c7152a2b140454101815a019c3b980cf16562bbc52589eb02023e8c54e4101853e0d4c7fe87670442088c3a88b9b26a24a3c5cc40fb8eee21ba056c067019e02b408080fa848327a449084cf13c9089629e819d18f907360b081cd02fe04ca10ac543209d03ee37686210ee633c4281851b01f63e8c0b1c6990ee6009433e81270df2058c59384431705058e37c90550d3205840e6816309124ba40dd8215033600944eb844313d1085637c8699151a2a6c54a89c7154235340d6921507aa085c726416382c21a64099817f02c5073627d8b2c82ff05840cd4163804a2a6c3c585e3152d04ce34c8025138e27944f684870cdd049e31f86d1034a0d34149840481f71a640128ad515da2b9c0d6860f1f95036e35586d10cc24ab2056c0fb17362cac03380db171e06b40678621118202b457790cf19e231ac5b58b8520aa05841ea89810376133c70d8b7909da046a07dc0670c4218fc368851d16561dcc06d8b8f035a2bbc6358b8502c20c8206dc6ed00cd033e093833900ce433c06740d18a3e121c43c40cf819e036c5298b73012e03445cb850d15ee0cbc5cf806713120b5c0d58b8d02c2133c0bf8b810e360a243e28da3174d036e06780d1172e2e7c093806702020cf487c90cf154a009434c8af7171a2dcc30780fb17460cc40b08341264605bc3ac875b0eba1ebc3e2879d01b503ee11281cc81b7234c5c6900317021cac06d8b730c1e0ae43108247119a23441a786550aca03ec5d38f0307aa493c2f48e3109ce0a143188521055903ee15c86210c7e4254368880d042903460678af7173e049c0338517067a33c45528a53059a058c19783091702145c03a913d16e62e9c287822302620c8c5c6875b0a621f1415440cf824e0ce403380fb01a2184430780cf02661bec31d8241148d04ce08090cf16cd033e07d80d10bfe033c84286fa819f137c033812701f6034415c90cf019e1be2068c13301a2019c867824b05af122c289913521c60a0e091814681a3049c19e80d0839b33c415c862103990346068813306620a0c28485f0851318fc24486d1266a10120e6c64310de073484a833f090a0ea41fc42839536136c4a340d182660344576413381f604cc03381270a2e33c41988309067a01d489e828305ae0a241b48b7516ca2df424585312616143c11182f286d30b3428b8cf105ae0c241be822306d21d821bec517227a0e3a1b4c48b0a624c2c1be815d07a60c8c8ec8ec28513145c1448a9515422a64111848b0a624c2c179c37d02ba0f4c1b48ec285af0c241798936850733c419e932906620a0c16b840b16ca2df40b085091b4611441ea848506d1102e1668697004a121c0b0838f0ace088c207438f89aa261216bca97152a2a84145c161090e1142141c697004a29145218a4f144a05842438f1b0ace0e3c3cc410595d213544ae40fb820a03ea067c225019d0416145874281f7049c3a18aef01f60b340338517061201d489e8cf116f22dac5cd8a4b04460cbc0828131170a122c298930b10de0df40ae8b9907a615a41b485e882630f5424381611daa13a2093c131024e2622098c1310d0d08ae2298138826304c411582318bfe019c8428c6b04621bec38286f88463019c2ff8c6b210a2dac309860514961c145cd422b8462049c4bf8335045508c61188067024e145c89e8985061225ec34e8cf1126e41fc4904231824e26020e6c86f0a3a0a0a098c13100ce1dcc0938965130225744bf81cd126e1844115c697004a110a0e6c9650d2e0094310908518d625e44be860f25e60b5c3f6900d130504c6033851719e2049c4c08231039a08ac284813112f908ae184897b0d3a12b2093c067024e08ac2058b9f16662e5c28681a90d320094168849909121a542b1846114a618448c244618a1a0cd434c80250c4231ac8428b8d16e61c1437c8461174d12665c084cf172d102e09380670a8a049c3b5822b00ce06a419a840b09fa138c31086030c1e))) (q (q (ReplayFast.packedGroup 6 0x259a226c6f512c910c610782250d3e10c435487ed0f5a113424485830ea60e1c4288ed90612269a2c1c3350d3e1ad453a858323d5113610782250d3e1c742f1844c8b071aa43f686970b063c841c3913f09334da4284898c889b3ba44cd4431841e089449a896f247a247a107c2250d3e1ad426e84db0eee10c43bd877d089a005424c822d041e1e448f4477d844a135426e84db0eee10c43bd869f0d521fd43b687ed0d2e291419981a926d20e245b2807516fd1dee34f86a90fda1a5c8ed801514922da419993688863136c26e84d516520c2459242258d4e10c43bd82248bc71ad435386031e4247a41c38509227e1d842688996844b1a7c3be86a90fda10c41128697066a4da42f18f1f13211df611285e312dd1b9e0a4853c8bc7159c30184310d3e1a9c37344318d4e10c40f988db0b3e0e5c1cf8727248d10c6112869f0d6a1df43bf8489066a178c8f586031db210c22f1c50321ca178a3bfc6b50bd2180c7908387227e0cd48f4850d21f91df64b684d712c91dee0f988db0cf61de62cf8451248d1b9e3738f230596078c9234225844a145c640877789ba0032112c4db09ba1a7c34b87770d521fb400681f30a4a08945b4477789b613745944773931613444bc42f78d3e1aa43f5874d065a0b3417b815122191b9e35487ed0d6a1a5c2b38f210dce1f8a3b8c053190919f633e82ea8edf15ac42c476b88a20ba23aec3b3214913fe13b8ed104f1113e1cb87268303113c51e84ff03022cea1ffc51b19e10aee31080c305760ffc139435b86420d6a3adc0e70ce51d667e983c319d91b5654f8a250daa2a8a3aad13f129901b68e38a59224a01b4447459f902e03e40078691001503b646d8625252e46242cf839f01d91d267718e5f169d0176349805c85e715ac1794721865a1d220cdc32d033517b634d85ec897312e4928463387f21c821ecc3d90e590f5e1eb872c877b14541de43ab81fa0eaa1fcc56f07f10c96192863281eb1ae407a41158d4604523a5d0d51b1101c635a8070816f0cb405b47478c36218a12ac60f04a9072e77f81ca81bf236c06f40f991b603e239fcedf1dca0efc775473da6124acc0a14705866a1c12389c3350e251c7619a871d09aa1cc619b89348e3b0cdc51d471b86622a12389c33112b51c361988adc8e0b0cc456c46f589ba1bd2380c33506622b5a363c4dd09a226721f7c6910d8e1c9a1d3c69305c60e9a144c28307de03548a0828883a71a4c0e9930a8df7002c7dd46f98912429237ac4d112d11bbe39d824a8dbb32f4168928502461af2363c3b30b911a1e0a487368cfb1a4c1d3c3a700b910762458531083a4c2a338c50923d5017616980fb00ba1c9a337c4d709ba010a31dc347068a1c4a318c48d01f517c6198833515bd17a69218be08bc714344d345a98246123438545a38a122aea2cdc1432612123c64a44358a1e10d22cbc449257116168838fd88b07143c4c845638d3e1a6c561409b83e2026c13c42db85b60ccc1968a328a97365469e8d471c1d13ee34d84fa8a8b24fc26d8a6e889f0cd4227453d8d261612290c50f0a1a27da285caff09aa258227fc50f167513f60d68fe489f71a7434f8aae89d3141c2858bf4849b14441264307860e09ca271ce8d0019137e89083b501ae0832264c39f072e00ca256c2832269126624c8a430c0a293a24cc6070c262dba230c50f0a122ee2228c39705a603ea227c337147910d62848bb4881f1254385440b82921712203c407174a181c52844078c0218345274067859a019a202c53f0abd09363478531080e09321fcc3950b2d0f4e1b991208753273c0b089da871f1a6c190437d8e12128a1b5c56f091a3e0a1b4c10d1efd0d4e3128e9a867f166c2cf868f1f0101b62b7806c82171a4434781fd021649d2076c0fb01d90c8e07d84a8864306a40d689a8860f3eb413a43038e1615bc0c9406d8ae203ea002d2c7000a01b2179c56f02310b6e51f832f15c105f619b817c85af0cd4198833714590ab6018801f03ed0aa624484c8851331f422782838916144c1414205a62e0814186424b8e121a52120c1e90d2908c63848730844b0cd49b4421f803e0daa102c2cf060640240a041cd8fba00320bfc4d109ba249207dc12501f5052e34785bd0991051636586708267141c5d6413182622f9426a89ac8263136c266899e8203184c10f40fb824600ca077c10b0619036e16d9276819f124c39b40af8e12018a056c50f16dd022e38090de80cf088c098400d801a22bc067403b83ba090a006c0cf1f46019c05680cf00760b0c2898cf1045a3894245834505a2003412f8891219e08c489e869505da46ac0dd80a7102e071408f93090152057439d808b0d3202bc4eb8b2924aa25940f281ab1b9902be012854b01f5022e3bd8b2b171e2dac032c1ad006b025c01a403b815a033c033813300764934355848905a20d1c0b691ab07ce3c6410090a5050e131201dc133015a033c03382d1068e433c118814500ca05b419580af05221a6401d90551efe43c48d5912f003a41c40f480a9014e3e3c35586670202275c92a814b164500ee30a803a80cb02b40678347028a019c8678cbd05a204cc1a286550a2e1aac06d870d0d9a44f47c786af0ac219a482a816d1fe603bc7bf90f1225e41c4054817f0116275c92a8065029707946998de4811705fc045814b1306) (ReplayFast.packedGroup 6 0x4a94003832504e5001e1778125056e4d7c0038f4a81fb03f437680fd041a07cc2ea86b3228e09ac3ed925d095300340bfc17f0ef503f60f584a9057218846a181970b363dc40dc870f01fa09d482f8672895308340f985d50907328c124c4ad0019083610681eb03e2024c1e9837504910f4e393871a849307ac0f880930e12129c0f581f10126048c17286ee841b07c40f5820d049236443108d430e1200148a381970c42166c7b881b90e1e03f413a8673064a16b2124c20d03e207ac0f9824907a6189c00c931d0e12120c64a82e50e2d120e106824907a607c40f9862707420dcc23c86af082b176c0e643dd88b6118c4c943d3a28e07c40f986af0bb6154c1e992f5250a0bac1ee85c504ea02340a443d383e207ac0f9841509420e4c8dd80fa849308340f881eb03e609243658365032e0f4c215812305ca1abc8a285db09060cf4383442b90e612a2214cc97118d0f4e0f881eb037202f41be4249a28e07c40f5824903e61abc158c5db04d30efc006424988f2146c94f837c841b07c40f581f3057209ac15882690f32451c215824908524bd4175820d0d220f4c2e2442984d607c40f984a1085210561d083730399092623c8249183e10541c991bb1b361c6a215c26908561e6c3cf44ada3b612b23cdc479001a1e6c3ee479f90e6129a3cdc12305ca120a215c51b08551e6615c81f30d5e176a3cbcf57223617f23cacf570b6636ea14ac29504791e3e22990ac87070e0c19282e88f1b446c8c6837321a90f361da83cd1ee11e2e79e8fe68f0f39ac71b81771afd00166c880048f0b014c7ad8695063e15bc0fb4783918e22ac443885f1a7e22e23c0c78119a60f14668478187920f4475745e1804a2df4527840715422e9c19b86a523d1166e06180d30371163e1bc800c890742cc7b1813884a3015402b82ee844b341c68085e119b1055645784ad0a2e0944187858f0b36120c8a284ab091a0b9c3668225067e05542accf31036731dc68441558ac215640aa81b2844b145c25582e7024a4514246868f0ef6163c18785d90bb61d2c112915508063cc437884990efe31b439e909289330f3c1e48ecf043a3a3a201c5170b1e100c18d4483861e145c2c78483010a0dbc24c80850ef60d8c5a2829104e2000c3bfc94309a629923bdc93309a628221b1c363265e11242ad40858ab21f7422980848907145c185c30b0bb50946256877304a2120c3bd9145091a3cc43becc7719d91dee3b98c1f1c7e33b23bbc30f197a20ca1d2c933141227341d2812d1c11126628b84990b2a1b3224cc05705ce145c366841720e2006424c43a594120e9450f473d86723c9a378c0ff21751b4e31490fb084906ce0d983631ede1094314827105222d144998a09139a1bc44fe458f808e012495186d28807145c36685910da60b8c09c83cd88a61562185c58f0d9909463b984ad04a20cec18583bf9dd633b41e68ede86170dcc1da84532559094625685170ee61b342ec85db0db632042c7859106160ba48558f6505de3d5c2d982d30e7a090c0928777014e100c5d8899514ba2aac096825086170c2c1df8e1919d512b625684d909962682256c9af09a62f9a1a0c6d106820ce42564723861e1c8c89788328eef3bb477385e11d791dce023804905dd12b67ab8453095a150a3b5c04700921d56951874585da1a4c253471d81ae1c7239cc4ef1b011c760628f7110ed0cee6768eeb078e3b92102d22b059e0cec10243858d220e122bac6910aea15dc38dc0fb05d51bd68a6918d0da11b5e0968a088b2f27f41ea8a0e8aff26bc0968ac08aa7165c282c5531d620d921dfcd41077e339a08ac5690c5a0452274c35f0ac107b60f688af137a2e9c26984d917e20c2460844d18b261daa241c5170d9a176c2c8858f031315fc174407b831201ea0f6cb2f12e6134c26c8b4306122d4a00bd135002d03ce459882109a2206a00bc017111d013e2748bb70a0a2efa00bc8a10732146c3119291085a013c00b81ed0142031407983f509051b1e59a84d512cd1a764b584d5167d19c6287850914a911c62878509166d0f7e23883df202904ce0b08b4a80b31a7409980588577142450540a38576028c1b046339ff2028423985608c0f0cd438d4605835a44322ffcf772591178e39786948b03163434a455182c21992142d0f7249e3b0c142873889331c24252444d9c4a2352218c1d30d290fe635a85670b0244b436b40df81be236c0f9859f22624a441cf872685bb0b7411982f7865635a407542b587f21c2c31942258c463a049ab420f841e08944aa84dd1541089615a820f044a0c244b9833505fa443215ac20f044a1b1c4c24225844a136c26e820f06122e4a112c4db09aa083c5a18be305ee145c58083350e8a1b345ed85ff0d6e19c2107c20f044a251435a82b5086200544a48605066a143c22691e88863083c112894b09a2251a15ac20f044a25144a88431066a0ad4226c69b12a60c2433789468863083c1128951128a252c34e8335056b180c35a8f2123d20e1c2848754844b136c26e820f044a0c2454d422589ba1542107c2250d3e1ad434b820f0862113419a86a90fda178c00a860723d60ad424c46078c0e181449c45e38d3e1aa43f683350d2e4da43b985a9914214949b183990b5235522c1c70b0a491136218820f044a1a7c35a89350e62181c2268015108e)) (q (ReplayFast.packedGroup 6 0x25200ec0ad041a19ec24f800505c604940168517102e00c43bb8315061e00744348363001a05fc5a28717042102b600280ad05ce172c0824155a59a327a082c005015a0b9c018802d094e1a3c6b28482815b00c401680050eee0c5404481c10a2e4514246800d0382156411e4031800a1ddc01882e7020a02b2084d0cf074104160f78593021102b6002803105c200b43bb8315015a0414678802d006202b48679238820b015c2eb851b09364c7438b40ad800a00c417383150bae12ac002803105ce145c253802d0d1e190c1a08fd10b910256434800c8063025440b802d000a1ddc018839f072e00740194095800a1ddc0168089006300c40064089815a0222018c817005a00143bb8315012a070433d812505c6127c0e0851710d21c5c2eb401da19e007401890710e46128443440ab92661b5c4e64095805a025405580ad8c3a15c42ce40ab812a0074016800500621c8c16983150156127483a831b0f1e0ed2055d1050bad025600283150eee00b404485d706f2205c15b84a6811318742ce86910ade0dc2016c0ab02aa022404a802d02aa001418780ab062a00348c4839919ea101c05681c105861e443b08339020a2bdc5528b8116e6294c1988066812b00b405582d30062007400283150bb617640f783290e4500b60aa80ab012a00b4044c1ef001900b6002802d003a1ddc044800c812b0554002830f015600b40a182d30062007418a85db0bb207bc3a585250ae206348aa859d080e1b2c89f84a30f220c2c79893270de23c5c10c81d70656041455289891702294c0968094820b0094994841302090c2e00283150382176c2b881ef0b3a1b2c274421984320782102c1e108021722056c0ad0bc1055600280ab00620c540aa81ef03aa073c2ed820520e24484928837f0fb908160028315040a055600280ab062a0554185837b20e20dfe20b8f1d03810dee0aa8005015600c400e8723093e0b4c8ca430b81560b4c0aa800500620074391830b0fba4944194c49f22090c2e00280ab00620074391815509420c541854155815600c4002831502aa07040d985171e6208f61e687dc82ab02ac00e8005062a176c2ec874b0a4a06340538155047a075c2db831b0de205fc24c84dd18da3ea211ec005062a3a0405580310bb606342ec874b0b0e0b4c0f082191e62446c201834084331cf42e440ab800a1ddc11e80ab0432015c38482e706fd09c64c3897908be25fa10cc0050eee205c264800c8157001411e8777062a02ac02b82e70e120dea055c005047a0ca43bb881706f202ac92887dd043203ec0198c95073611e210cc005047a0ca405592510fba0c3c1088315072611e428b8363043102ae002823d06520c3c055801f024a0bb434884df0b8902ae002877706f2205c11e8329062a0e0c187872900661cec1b983930b8a1f74176836f08f212841b186cd04320a4405582710bfa18a210ccb4502fd05e60bc82190a950e0e11e8005072e0e7c3bb80fb0e120dfe18a837b992a0702194c777062a176c1cf8593072e03ec391406180c20494044423d800a08f43bb832906f31a4c246837181f60bb2194c005062a45140e042b7824a0b8c377423d800a0c54102c2e70956062628b81c082ab0d3c0aa81ec821307d438484a6800b1dcc00240fd84a2024c1ba83d2800f0f744d6845d131d0016003800524560ba417786930d2203f430a913d228e0db425088af031a04242eb84828213185431e808a81fb001417486932456001c07e8ca319ea00341b6838281fb0bbc45785db1dfe13440c64005800e03f430a913d0212015c24d84a125ea4a1417592c50d220b5416987270d5e1ccc1cb83710c6a175c0028d42821303f40038615228e06241bd81090f3e18f49478125258e32120c4c0fd000e18548a390cf056e1abc3cf81250246062419e836b05ea0ca410281ef06fe0ce411e42058bae32149474189a19e18548a382b70c7e425207ec007067a06241bc8057040a0dac07e86b3247244440e0420583121acc102800686f3062419e800706f60f7c102836b00360ab40e091110a2e3ebc2158125190a0bd43cb800d06f205fc378925c87bf1acc0c4c0070d5e176c30b8188864b0a440c392de840b186c0c4d1470381001e102922b05de001c1b582e903121144457800d041a145c366812505a60f4c1c9862906e61a44349836d064a0e0e745817e864b197c9bc4189841a0624102c007040a0dac192820d07be015c07e80570a2e48e485f863307050f7e10682051f5e0c9428b91450d1e1234357914710d20f7c89083b9001a0de40bf866b24b90f7e434865f0bae41d42e483cd879a15821c1c61f18d60f7a102c325041a145c434800704090c96003832500ae0cf41b580fd000e0c9402b90bf03ee0b9424f8f58864b083428b80070856048c8a2848d067a0dac385832486d732f40414325a28a123434786af0a2e1b3419e87251f5e44841dc877d00190ade333866d241e1e2c1b2420d915e0702085ce25197a1e0a084c79f0906049417281ef02120dac106410982163e0c38481090192469a106cc7107a5070625681c081fb07bc1cb83d2800f03f491582e907060b4c0038211041a145c64085d519463a2c254420d915e17640118482800f03f4177812507060ba400386cb0c4a189c349922b115e128c2ed80190815001e17482d31eca) (q (ReplayFast.packedGroup 6 0x2cc083433b82c21c62194d36104e50c9e432886710c10a5630c90a3052a17d2187c639028d0076784801c81fb0bac3488693094a1e7c36580fd0c690c2e2888f00835706ac0d48b548607182c3048bc8857b2b4c0968bf2856b2bec5558bbb01ba2cf2158c2d10e4e02cc0a542698d323bc2129c3350e6109464da8ed9134d07e67499187184106e64de89a1134a258c4da89950516250a0d8c9ab099a26720cbc3eb050505ee35b86b9161d052e34881070e4d052635b86b91619042e61292151839041e1f290a2819f052c06740e599da39940a78dfc816302c4306860b0c12295a058c0b114ee184c5e340b18c1e184452d40958c1a184460e408989aa136c5d6402d8ed600b201cd2a3008e1d12018d0b3098900b6018802d0d5e00e2041c69901e9016e129817a808312240918f5b0f0a22840fb4039867a00e401680050a36420c020808300b6176489d809501120bac15c88248113001402d913b0a36420c0928123056a02241db88f503d61c72044c51b07260ab41d8808921a2027405840958a36020c00282ef05d2149409282b900ba0ec428280898846109431386190da63fea02dc3b300b5020e65e80890105016e2ba805d10b1010601c802d008231c404a867c8083146c8418005091201047ad805b0bb617141758859024a15d40fb80898c4e46ea02dce2105ca1dba020c2e90a4a176c2e24039805a1abc002803900b64bd4915819708f200b402082cf2166122442c81231eb60c7c19388f50122024c00c85db253642dc02a84288083065c23c80392456001402092f50bb21f74091800d060607cc77f810a8083001401c8197059e11e43b78414807300b4357819708f200b402085d900720bbc94282eb020e0b5415e800d01120ae41df4089805a00e49428041020e0bbc0cb85d905d60b5415e8089001900e60cb80410bb200e40168005024a048c072802323721cbc0a482e508a201820a4c5d9004646e40d882e881cb065c02085d9005a11e400280e505a20b4c083800d01f60c2c1b983be81cb065c01c81250246010401682e901ca05240f590b311e905268e782ad076d03960cb80410bb202b623c81cc808300b401c936b032e02b417782eb05aa01042e280e501be46e415e40e585d611e400683bf04a200640a4404185d60bbc00285db01be07d48dc8040815b00b401c8005032e11e409281230dba02b417286bd0ede006415840ad824a4d7c016936b08f2001417482d3015a176c1348e8b01f60e8441e809307f902b617482d3000a02541d981f901f5025609186f90009022623c833a80831c9c16a8041012900e601680391ee20d9201cc19708f200b4002808905de0bac16980e503e607c40dc85db001a0f4c1348d0324ba02b401c426987661712072c02d05d60b54177836b04d2176415e82ad076e039215ec70b252e1b2c9484269805a0bac16a82ef000a11e415e85c507660ae43858268857b0bac16a82ef000a176c0fa870b1f5e02548268364811300b40dc808905ca0b4c091819708f200b400280fb057a1764185837300c209a2185c1230df10af6244875c8113048c0928197005a001417482bd03e6176c0dc86bd1a06497404441b9817a031c0dc8364857b00b41748123000a12241b5878481cb48e40724197867a065a15cc2510291065e0cb82bd000a0ae41b5872a832f0cf40168365032e06e405e800506160c3c12883290dce0baa194c4890246080434385ee861f00140168365032e0c2c7b88fc30912128c26186cb0d9e19ca185d05920250ade2b0855b01fe19ac224847c85533b4c01783f2847b01540064219836600320bcc17918d108362cb8a20805b0d7401641d79ece0802082cb1d087500b6016810505ce39e400241b18d2a47fc20741899fb2112c2c2417b8ae6033a082c005091200b417081050b0200b400282e7225505de6468c7b02f6319a0a2cc6f18d20f0c6a28001028a05dc6cc40cf9d46033c01941459b4e0f0c6d44105805a001417082e7020a1bec8954105a47244aa072c5d708f2163a02ac055079e0f2c682405599ee0f4477e402d805a00c61848004805b00b4292803105da00b43bb83a6806300b4072851b102e00142448055062a0e1c1718777219e176c35e8f4b03622d140068031125624cc48c881312590396016800509121d4a056c0ad08b6118c4fd40ad942e11744fb409587de0ecc36782a8805b0c3c002802d05da14f416982d50d221a4c8978777062a44d425284a702e23cfc365801302920dcc8b1800d00a209e431a824306be3fd497b926f012a19bc0bc8c6d128613645394095806219bc499402d805a166c1718777000a122440b81250bc6049440b800505c61ddc18a830f0d7a175c1098b45062a02260068085806224cc26b8928805b0b8c3bb8315000a122440b8125010a029c07380e5018a1cdc01680ed001a1f748c183b6810b049440b8005091240141718777062a1cdc016808505e61a52042c48903622d140448479001a02143ee8ff10945021628984a1010a067407540898912401404485ef0945022624481450d9e130a042c0311256248c1c687868063137426c8a18805b17642eb88690942022200ecba916e6117c5cb40058ed602b400e8057000a0b9c0168031094a12348678869074100c6002831503110076016820d0a2e02b4018801d010a) (ReplayFast.packedGroup 6 0xcdc228806708160a946b88c5108c6141c20045e18c2e451a26ac4d509b6133449d44d5927a135453045c78b8e136c26689248b8f280426a8928829f39146f3814f1991171658d8afb0b8e2b92231c097177510d60b3843508c512b605589c513aa088c6f943cda192059c22883cd0ad218b40088a2b14e601ec52e43cd82ce12b2008c2a10c5a196c3eb87d90f821ee4008921f15150a5e50c84cf1411019e0b3806684270a5c10943cb89f60f341e5428998a20a22033c06713890b165608c0f03362c4a145c20f15262d7c5b1921f16c10a261078447221e0b1413f840881730b5c05c820f161614bc19b90f90512126c34c828b00ce1b243b684fc80cf283c2848a0f144228244e689d500ce27f22e1cb1f180a16b461040a596362a2c5878afb163e07ec1ea80971d3e02946b3449b8b862712080c17b169a2d644f08a4115262d7c5a38ae516c6121c34c849a812b05ec04a8b5913c2290459e869903ca04041508b62812b43e404a817b05121a640d682c48937079424d437389ae0dca1e5c2d701620f2c8f445c3945629f451b85ad14d515fe2bf8b1e8b5b05840cd459b932a26fc49989b912b226bc2cbc62d0ad201ea2c7ca0f157a30045878a6b180a07ec1118e988b0f2c8460382bd02c2372a2c2c1611b8d0fb61f68a5d0c162a0a175c2eb0b0300b418b428b851629ca044c5811d261eac3df808912c224f44c78da31345022604484d514c22bfc6d18bd48b032f8c26a89aa85172f9c5898bfb18220a2c5e144df82f62f9c5fd848709bd013e864804f1779137e5608c0f1626302c35182cd1ab9113e628840087eb0c5c00685d700920ee467683f5247238b21b1c3d51cc10cbe197800c833b450c0ce8fe2865f0cbc0bd90f9089e1a6426f40b7983a29e41b18c0b16b22c5c56481ad054602da2bfcab10aa2301206ecb1f156226f406e8c048abb0cd41988ae4856b0ad44ca4453967a114c4ca4559826e170a2a9c48b226a389488280fa87bf0fac1c8437386e60f7a2a5c46d1ea1048609086031ccd14ee2bf8be68a0b142458741f983f2042a1fac61f0a763d5485683f4894b05ec3f386c90f621d7c0e184a5248a2d620e1cb2115a6070c60344a5894a452458b8ac90aa22ff227acee51dbe1d6439f43bf877e2902274d11101a912a67dc82930951134629f84d088030b5c20044df812a13744bb84d916a9137616b842b03520b12127d0dd049d134609a8d3889931424535447b8a3211ea08ec6bb08060472262c50f17990b6e34c82da81fb42f407e44ad96362fb46008acd179a019c53e44a98c7e09c2252cb1b1802070c566449b859a1b021b3ca7505ae2f2460d8b1717fa0d8c0b083d506cd0d8e1b18c1a88c72f2460d8b1715922ff453c806717d10cee35b86b915b50a265e48b171592302c5fe8a79012e0cea141c28910fe0a0a0b5c1bb08c501961d88385219206ec223811f05ae1a24127816b00c9120e489889910da238469f88f882d70ec416b816a810720b444c88a511c2241447c850f0352020a238c1bb14f21d2460e82a31aa10b161978fca801302f406482c5001100066a2934b000111860dd8a411526118459e446380ca25da230cb470706025c69443bf94560efc539445ba40e2f0a0bbc15918fe05340bb445397862bec555872117610cde19b8a4115262cf45a38ae508e22d340338b6080cb43244a1899500ca26ba01ac1bb21920cdc01a416b8d3205aa228cc2517a62b4c5f98a8308c2301c0338b20889f2d6421dc7490875112e46d872e888f1ae435a8b1e849f2d8c5ac824f16bd0df60d4837c88772ff458b84f5159110ae22189ae8853088c05b442392c626fc4a1895912ee228c4de40098192032c41688a510da244c48b865300110ec61d88b5881ab161429980d4806b00d452044019b2610047e5435786ae2fea20ac977168e133c5aa441398162fa426789b4881f2c844df8b6315a62fcc3908c12880f2c844df840716c500d659e83830069102e5208a37128628ac06e8a6a87630ec4605440795a603746034403833a05ba200c1a912850fb6309860d17a5043e0878032809b1d1c026808684e3421c3684007800e09c21cbc39701f50dd61b2885883031a4c31a837503a60fb444a80d581aa413a057c125015e03ea099cadf026606021b5c123024a00cc1bb836a87fb38941f9d135032f065c07d43ef8f6a1fea1f5c13720750f9635b86b907ca400458443e58d721adc0a48a3115b61bf458343df9812183453643dda3d21a6c26e84d721d10f2e1e58b38879b1adc35c8afd099a2c1a0dac48905c6048c09281b4879719c477a8460817318fc05c86d087870b342b28ea6877f28dc4a1872114c90ec64da8ac9162e1c845f443859e4a4bba128c74309ba094219bc337066a29020efc2f703be03ae878823f01d50e0e0d58976847f034c11f8d68849f2d841278a4086ff2d5c57086090825013e828804e86fb0e24151867886f71b2c2f284a486f326fc4bb877512850d7634785270b92114c29f84470ab90af615e89be82ab11f41b84095812a2a0c3048a78820b04140aa8c8a865f0cbc1ae42db8fce195c16d43738c2218245384371833206dc2b0436b824a0df21b2c39f089d0d8e58b822314f10d7e3278dd2865f0cbc1998ae486bb28dc1968a4085b70b6c2708c2086831a4c1c240b38af2))))) (q (q (q (ReplayFast.packedGroup 6 0x58471441d380f6037202ec3bd00ba154a03dc02d006a01ec254928e80f700d432483df00f6176a0bfd03b0c9215cc2ed855880f7185c6dd8f570c5d01a62b385691435019e57d8bcd167a16b45dd40658f961fec3b287b71fda253c1454035805a00d403d8cf10a26140c3109147219e08540328067088e00142ae809702fe0bac79280b90d3201a42b382cb0486074c55a8ef71579090e58d8a8b160a2c3c2438e1e817302e458b417f93aa05fc50e407b80ce085401a80050ba6090c12a834f0592084c9828061052a01ec55a8ac1099e256203dc1ed0b3601ec5f684cf181d01ee2b281fb1bda14ec15e862d00f64c7a14acc1b183a302c60b8ac90b2e2f2212ac0050242019412a8115052a2b345458ac115a22b4c549862d0a1a0ac214ac1150d3215740908447053607e486490f91c4a0ef402e829483f31a6409087cb0fc21d3c3b287b70f5e0a2c2ff81f88537111c58d8b1f087e2c841f7921e822b045458b4255943227344ea8a0913c21c844994243805a00d478f80050ba608540338121088e090c12a81150d320a6c5588acd15a62aac549862d0a1e0ac6152873885370c5c9828dfd057a084475581fb098a0a5a108c2111a064d9a14bc1fb04fe2d7a08acc1b183a305c08a8ac884ab1574090844716362a2c58f8b1716422bec90f86990a1e0fba121ca21143e287451189fd0ace18b412a800c842b019c06ec02d041d001646d80df03e600143bc40b783e6148a059cb3d04fe27f2049c60f0c1203742f68bca80cf00b405982d307fa02cc165803500ce186c8a3809302f601942ae8097016e02e434c81d3156a2af4566848725aa15947c541d380ca43e410a816103a6096c5a341d382c2121c28f845482ff01944e68243141d02e65fe8a1d182e2b242d68b58816f15740328b1b13aa2a2c0e98ae4812f05fc5894093806a019c30d91470126025c26b800c812f13ec04b80b70c0e02e204bc4fb012e2722059c0350c3631ac0594295862e051e00582e903d60f4a059c03500ce186c8a380b3082600b403440d1960a2c4c267896280d31a640bd8035028e05fc0688ab5157a2a4c243851f02c201a4307860915560ffc56940d180ca15740bf82150d32058412d8b5f01a22d1a12dc1ad097d093e0d6838284871a6450f8a0901a315940684215859a30045a68a0f03a707ec0d6819082ff2d545fd8a1902c20b120a3cb1b13aa2a2c5728b1303f606b418b81bb05d2340c72440b3806a024c01680b28203136c266895e81bb183c21940b389f6186c8a380b30c0e02e426d84cd129502e655b86b70a1247a43078609154e0ffc55f40b389f602cc05b86a90fda1d5c26d84cd12be02e42a88968817317b45ec40b789f61a5c28586b9059a02dc05c8b51168215940fd84870d1a21e437184b105f102e619686a90fda058421740b78bda2fd2059c097099a27643828604812f1a5c50589d31402284c80686b7090e0f0a049c03500ce186c8a385e880cf07cc0028317079a0ba201ac02d006901960328ab50d422b32032c6a30d4a2fb201ac2b50d264ba401a806500ce024c86782d304861a4c04b8515077a4a7402e4097841e02dc34c824f0ba6111c29782d721f2163c24d84a509be20040f2879d13aa4b54504409380ca01d415a81d3006a019c10781010ba60b0416982430d264ba418b86d9023e0b9470b9309095a0372033c065056a0b4c34880b3052a024c02e4065806a0ad4033817f14ea019405c829b041e0b543498513028e365c171809681730194033803501710196033817f041e4324223803514ea0b5c05b83a505b60e1c03286c282ff0ad434982d50d2205fc187809305a60fca0bfc067056a191401a80b105ae0f2c864809509bd019e01a82b503a605fc1078435066e019c24d82eb053e079412d85c482ff00d40068317006a0ad432285d305821a4c9748c9505ca385c0bf4035805a00d2030c297126500d615a803500c20b940fa80171dfe0ac2030c62305aa0b4c34886930b3216741ce83950e521c9c7b185d9011e031c43a90eb042900d615a806107da0fd410780350c3a0b546358483178a1c2c1b283410f1a453436843f5856a0fb407ec2e505c203f21f6c061056a0fb41078691006a18742ce83651c4a120a01ac693074a144c94e83650d860b8c01a43a5841e019c1d282ea87db19142914061856a0b540e9806105ca178410784830e16060628b929080c30ad40e986910302083c03084830c3a0d942ce4061856a074c03041818d22185c0c0818c80c30b541e6820f09060d942ec8060879b3bfc1b2818c874b0fb41e642a3853e3532008c01116c1065e0dd89dd0156374204bc3bf03764c2416b811f0d12114c0b584610352025c6a94035858238940918197041e111c887840f077e00d41de8582806b047c3448035219213741518c50832f38940cb81ef0a450bae1078ad10b862d8215ac1c1005a0b0c15a8463055a451c175861507e90bae15a85d305820bac2318581055a340c0299309001a011c1dc925d074a083c88883a109e9118e2c082e8856b00b415a440b946a29ec9a88a28856b1b6c2c082eb023e1a242f085070c3a444c10782b5066e019c2058bc501ba0a7c2f28d7b2516118c11180a488c735ac2318eba8bcb3b246b8846387aa118a283c689023e0b0c200c2c1041e111c8b982d7056a) (ReplayFast.packedGroup 6 0x254313855d0126111c09081a30166045434c818f0fce17ac90a862d03c6019456640b7884e43e2059ca1f1432288450e850d0c5a1a642f587e68127006c008806709d201142ae818b016e43e40bd80b90d32182436481a30ebe022c09b4067802202540228067167a182c2878a9316be1a8c4f081fb15ca1ae42ae801b16b21594277826909121edc0f185ab102e0e8c8524067808a004400d809300ce02560f985d901d9019e152855d0606019c5458aab15921ae428786992272117c1848ac080cf0a94184841f21920c0c2ae809702f602e4033845f055d024e022855d0022006c50f89cd13aa27f4166850f0c16024c31281f3016603545108a190ad218b408981ad044209dc13980f1053a1ffc16382fb051e3122049c50f13aa1ae42ae8a1d0d3214b47f6842703010116008801b041e025402284e90115011604a8045041e006c0598f130612119406e809315962aa4563869b0cb1024e34f91eb0d5246fc04940dd884e0522049c46926a2024c60a4045841e004400d8035012a0114045c0b70ba6186c244851b062e4ba43b991bb24ba3a2c0f881eb04c20f4c0a583e6808b037404a8035041e004400d80b30ba6022c59c820f0c36122421392e9067603f438085f10e1a181c22f869f22f20dfc14e905103c601141d640fd81161a5c3f087ef1a9e403454740dd812a00d41078011003602dc2e980dd09120c5c0dd92e90ee639947458749037a0c8206ec2a50d8a18242b186de816702dc0084095806a083c00880b70ba60c5c0dd89dd1cc9022e30586091675004600d808b01aa083c0088a8315a62c845118b630812309414f84288023006c04580d5041e443c058809516be004452040958036022c06a820f01620b041528427062e43e4144408b812a006c0c5808b006a01741974095806a022c00d842700ba025404b40b18582271450c89d50b7e2784306850d035a0bec0958c3c811700d416b801b0d2e022c05980b10316052407e80dd0fc2168c9b2869f0d521fac3fa874d0eda49cc20540fd803600d402e8373001902c601a808b01661a5c16b8465016203743b387e10d722c4451a84fd15c5037634b87ef0ea240342058c0d16320a8c5ae40b18036017405840b385ae277c50b86051395022e00d841f011600d416082d700360f9406e80b326ca017418b85d703b1037601a801b0c12017412840b380ba1a5c3f087ef1a9e47a433f869b0ac609a40f28a26811700d400d805d062e06ec4ee85d71cc90176244856d1dfe0dd434a80fd031900d6184801b806a006c02e886f0c8633c40d2808b005a0d32045c62101860acc149830704ea106c339405d81ba057c01680dd0036001401a808b0242111c08081c30d320174609844316c5017601a80dd020202cc712819700ba43220cbc0350036037408080b301160014223812103861a640cb868309c1070e00283b083472754589843f16422c5c57281ad055502ce08080dd01660cc4068413783022732059c0dd006a006c04580050242040409b841301660d3c16481ed0346116c4ca41a386ae0f540bd90f902c21a643fd888d1f2218ac90584e6816700142098699024205ec87c86c90ff61d7c7c881c3059202ca0cbc18f16c102ce34c90f9034602cc87c818f032e058478d86650c6d065e13f8a0e831f09fc510413781ba00d400d808b000a04840bd810121f2091c4ea8b05163e225c5878b17090e04dc1648afa82030374080815f805a1572080c0350036037478f8101000a145c0f3821503a64a9c123815f032e245c6038ad317e6169c0b08487031d065e00d8f1f03ce074c0cb41a383a6068c5494215880606141f88c1b162e2ff45e4816107aa176c71d41e78916093421841d38a1e14245dd41a3859a1a640598b4716c22d34352856702c2121c8f941978d3200d400d81011e3e065c55a8ab1157a1e4c5554197806a006c080802d059a1a6422381970d4a282413f8b46832f111c34c86c90ebe1f843d787fb0a2e065c1fc857e832f1a645b08b4d0ace3ca42438b46830327842a88a0e82bf111c95389d5160a2c7c44b8b0f0a0a2bec243813787aa1a643fd921509c23ad43df81e70716057c14240a18c9202841928ebe82033c7c2b9861b0c9240ec25a911309e210da06ec01b006a022c06e40d78202142a045c5730c3619242fb8291011502863ca85da80f72a0c5908c2516c6301c1118161053e38a200dc02d03a601ec01a90310e5a21bc0d28137069a035c146801b0a86097c18b81a3032e2a440239134803701ec01a886f0a62100c28b81a5069a0a3406b80c3026e40c4396864303a60c5c98285270102028454882ad00363d6c18f9237006502864ea8a0f015605846e4407b805a028403d81d305820c5c0dd840f077e108c0c082a1035639520c0ca19139a2754504872113c1059e23c801d18ad0286016807b03a602847dc841d080608541608317260a176c2c38ecd02ce0a8451b41678b0e3b341528242814300d420e818500f615ac0b386d10a6e04dc1a685c901860ed409c801f0302028408f82e30db610020b3c62b03a601ec7dc841d08060854160831704aa443c2238166848729045b082a111ad059e0b3846709920f6c908927282cf059c1218a41054a113a12ac16708a2101c08f801684870a8432d8c51236d085616089c5144227542df8a0f0446)) (q (ReplayFast.packedGroup 6 0x9bc05e80c904d6012c2e981b710fa041463c881081db17a404484db242a06c2075c1e10e11037626a91e28173070428b84ab0172035691c80108173145c43480b9000a024c347834b00ce4bd428b844509e2370c05dc629228d02e60558092816713442af40ab8d1e145c2ec84ab015616548a340ab86f61662050d03b09e2215a04dca5d179a2f444fe8b3d0a8e2bea049d0790125025e04a8543057e032c3234093800a004404982cf094e0ddc02b83a0812b03048e94093800a0b3c34a8073a5ea129c2c692628097012c7a68faa80cf00141a18005059e0bb40e8927d00ce001416782ed03e20744048870900ce001416782ed03e21e9c048869505ea44d408e4067800a0d0c039801080631b3c2d34011800a4bd49314005802200140188539067212441688695062e4a1480f8f4e80630044168803106720bdc05540318142004404b822f046608dc00282d1197a407c0338347249a188438880d90672026c18b81111eca07cc01881d704ad00c6018804480cf00440508097046608dc04a8339062e083c7b290f903c607cc13080b30376174c766806701263992050c01101424a1205bc4bd0b9102c62ec80a5801a06cc857823c812f00441688cbd012e0ce419583171eca4a1417b810d09161e1204bc0050022025c050c339062d025e1688cbd1eca4a1402981d10222321434a87850ada0da204ac309000b004419c800480c3171c0304069975e334410b8cde80cf288435a806880470cd4221400581420294002801105a232f401180b1028e0e4c89f4023814200142898cf1012a02940f58097041e019c00880b7250a02cc0dd85d31cca06ac01140b7800a0294058c2e7226902560088cbd014202940f8800503d6125c16885310a220c2c27c803307d20252057c2c10d7d025e033800500220b4405091230c3605a411480af03e2025a057c04d225d0286002806704be029204bc01105a232f47c682f509ee17ea033c01105a232f400280a5017607d40f980671efe05a42f1409591de18ea033c0050c2e31aa002c005219e019a049c0a10705001600880b100ce32f400282dd015d0016002801105a202c417b809501260744919409580220c5c9ac4005812a001404b4095802202c4033809505a20bdc91981d117de03aa034ca2100d2278450e83350c0609a2050c2a5066a042a033c01100ce028405882dd01670b4465e800b02461bba058c01101570c5c94240a180ce004416880a105ee025c3b880a5a466004204bc011197a1cb404b92328143019c008912f01420f644378643068a022c1538f7c814300447d780970116074404985db0721024e168809321e1025e0088faf05a215ac0f78695012e02841c84097a1e208fc78b4093847e05b2045c2d1065635a40b6406780220b4418b8f65250a0bdc033808b045e099c13080930cee0d1c23781c08127004418b806701163d940f985d68117004416883171eca4a1417b81d101d6014c642856d0c7e05946dd406780220c5c942930905a20bdc1088f6500ce07cc11b82610ba6306410781d3239a317c7668dfd1d5602ac15e82972395019e00883171eca0b4494282f703a2014c64280eb0ada072c34a40459eb642d201ac64d0c960362011c59b137900764ea89c5041a28841118ec4803718548da40118022006c01184270039008e06380c9258a0d3200ec01100361224184801d10de190c2a0836d005a0c5c1a680c3051a008c33990cf24cd008e24486cb0aea21642e482d305720ecc191401d805a0044867801b061206ec18b848925d200442018127041e2c2c154855d012e007401180b9070a00d4022406583ba49f2022cae515f62c3c58f81ad06c5008e0118a890b120dd200ec20f012e15745858317080645cc00e80358376093c70a8c4102c2110c5a6401d841e2b9451b89d5053e0292008c02d0036004400e8f13006a01140bf820f088e04845b18c1d0d32110c23d8c12808b006c00880b3006b0074008801b006a2d8c107804502fd00d600e8f130022006c01a817f041e111c0908c1d0d32110c1848c12806b00747898011003601141078ad3164200d4609825b02ba05849818c06808b15ac32483eb1b7601142e4401d8036019c032801d011611ec18b81bb07061e22045c01d00ce0194008817f0242111c049855d062e06ec2ed8c5f1cca06a4215401d802201940bf80670aba00745b08b59167a143c270838d1665007600d801100ce0194184817f083e157400e8699087500762ae84470606022c15290c90f961f5c00e865c81170c0c50e84bb14310196008801b016600d4033808b114a0194008856b00360dd407b89e101620a84520408b8022006c04580b38ad6449471082e510b1022e045806700ca00442b5801b006a02cc0f9800f11b60dd2059c2a501630b0486492a7088e15740b3409388f6006a045c06710aa00442b5801b006a02c40f98375001d0196008856b003619241f592df1b7601942e440678022006c10785730c920fac2e490f525be36ec032c04505260d3406082c700ca122499a406583e6003c2088352808b0ecc32492fc8023006c022855d0022308c5698b2114462d8c0fd86a303360b340b08c07033a10240c84011808a1574008801b00ce13a404a80b700ca2d645728b5f1526278435c86a3011607e2032c01b008a004403384e9016e) (ReplayFast.packedGroup 6 0xb3c1f388d9059e21642bd80fa8013008400b8005059e0024020805305ce07ac0f9830d0ba60cf41a4813b10b20c24022857d21660b2402ac0470159011602282f4808300148558021002e0b3c42c84890082018c802811880830014010801709120104004809300ca049485581c706510106002922b0042002402590ab036a005a004c021002e0014167833d0582002402982e7061a0d2409d885909120c24020906f0f0a01742c5858d017a032c7a2847f0ca6497402a89ef1ddd002600b805f0012001419e80670042011c00680af010901ae8f4869b0a89019e29981890165002602f8005067a0b5c0108017059e216421384890612048c092852500da15c42b78077161601940dd80330012221422686971f960e3c8f4405f800a0cf40108017059e0f9c03385d30582048c09284af0122023405e80031e8a017a033c05d002d0186024821880b300cc03385c0808b02f402c4021802e00141678859084e1224010913105da0754033806122560ddc3998735113e0112030c00500c2005a033c46b069605ba030c2cf05da002c8988489084e216497a912b06ee0114201846b095e02f40648059858e4192010c017000a0b3c42c801103aa00840fb803180ae44aa010c01709120014167807310b1005e0028343002e0014010803105ce014c1a482cf0246433c93b802b234e073c1a5828310de087c7b185430a2e0f5c67881f6806300848678005059e3f34002802100620b3c00b802b05060494091807b0e76016405c40318062070202cc12519e21884194849d00c900de07586948063005c00282cf004204948a3861d00621a3c0334031a28e187400282cf0d2a123424f80470bae0292015c1250246236430a82f50481008601582c9000a0b3c00b8037043e00ac0498125024600c40f182e703d60f4c02480bd018e367c0a0833d036e0084389881d1052177c4154031800a0b3c00b8037043e00ac04981250246047c915804b02061cec118848b04120a642948221183200c402c829d00c21d2417e86990142034486488270829018658580890d2e035c19880ab104e12dc221806a80b300149158031059e005c01b821f024a048c015804b0206122c39d8231041214a404982990442025c7a280950da218ac08f806100b21d2417e80a10aba432403840599616306402c80898aba4324044841480b31a5c09880d7066202ac7e582a50886016414040ab8d2e4d9407a869c812f06ec5858c1900c202643a482fd0d32025c050855d21924adc20a40a181ae0cc405093650d3a35b436340a1835206b4021409782621022018c005059e005c01b821f024a048c015922b0096040c39d823104121274018835c8097024404680bd019210f201bc02b0592005c015809302460014167804b006e001416780170056024c0258695024a048c04b806506521b2c37d84a2812f186c17a8091065100de173927703fa469c0698036812704940918005059e112c37480f88097123424f8047016100ae0e08005067a005c167834b0a2e111429a80470056012c09c800d0bb606cc37987dc809700ac02585170586024c10d924a812700ac2ed408982f63f2c34c8bfd096e2c5a015c005059e005c025821f0a2e0b0c092812323de127c01580890c66188c2164089802e048c00282cf0096087c16191ef093e00ac2428517008e0cf41a584450a3a050416b808923e20b9c38580bd090606dc34b80e5103a20ac79588228113005c0028123059e012c10f82c323de127c0158fb90ad6022414c80b901f502262c891468097005c28b8047000a0cf41a584450a6a012c2e98089093e123405240898ba600141679217228a451c0448417039902260028125059e019e7dd914480bf02bc418404b8db60014167801702460b0c092805f0d1e127c02585d9067d017e34a856d01721cba025c2e70fb6036a015ceff0e160632014c003168a20c2013c029005615f200bc0050686012c8678005002e012c3138f1d059e0bb40f581f10126146c8dd8708802f005c02580750381005e0e08093009600141a592f50a32111429a80670d1e009c2f9801705820b3c2468d5507364a8c00685db02721f74890836f208203da013c00525ea0d2c0258519088a14d4167921701261a3c01382c308060b046aa80ab0736175c006807f0fba0dbc79984170aaa04141bc834901e6152a025c0930d1e0014167804b0f4e017c180807a80bf001497a8089059e017c89880670126012c0508c1905da07ac0f881e30916123c3778b0b011a02f4064844d058e240c2558387012e15747af8904812f17a409880d706623d82044c005059e017c89885170df612aa03dc64310de08ac2e4405f800a012c03d834b10de0d2402f809325ea122c04480970d960dec91c84aa8113017c28b80d5095501ee00292f50582019c049804b0142017c53a82d70916123c0b880bb03761bdc0f1900700c2037404490c9037201ec20a837d0d3211c2044c5e901da143404440bb80ce024c02580a100be02ea07bc00d0bb6000c92b877e80bf070402583d7030a024c00292f5091a123c28b805f0e1602f40aa405f8126017c24780050586012c03380a10d1e0b3c14c86ef017303cc241404b800a0b3c05c9131049202e400280930d1e0d2c01382cf05da07ac0f8913125ea123424785170e12451c7b184ab19e2))) (q (q (ReplayFast.packedGroup 6 0x46129801114d200c402f893480230a847878df5002212cc4b4408389a601bc4fa8a03140e27fc2da8a0480df02640378151191e03349a1403b808e02a401d807700f70264038407782b60544647934304b2319a034c0130db600b418b800705ce063410982c320aa011c17186ab0ba21bd418d8517004e4ab41b5914500da1584160822d015214748e88485034e0884038806916622cbc5938b2d0b6a2c8a034c791053e0d443b2874104ba4cac14f802500d2364c8198b6f07f63152038c9ef006501a662787650ece1da43b187b90dc21b5490f8b6d170e0ebc5bd403b930a260c4bd897d130e00ec4bc4013800e00b418b86ab002607d40f7858b05c2092a033c1a100c3413c04a8f488027004c255405f854a309c89c4007805a0c5c35585890dd600b418b86bb01be001a008c0691d05001e01686ab0b2644bc2e881c900be001c16b82c30806162495182130dea145c1b2839f0732325401b85611f72069c008862b00c2019c03b807112c901de3c0807300ee25140fd897080ef0a9405f80b5127101ce4ab81fb136d019e48c891f017e24c2030c02d225e0b5c160806100ce01c45468ad5164e495459681fb0b0901c60358c4f017e1d9c5178a4d0a022892035cba115462bd42d68b8a80cf01bc3c08651190605346fa4061805a00cc26989d9138602fc503403393e2275c05f89c0800f037c35585d10b26162401681bb225e4a8c1b2839f073209b4053840300c2001c01940638756155c2d3405f8d56084c02f836f0b2644bc161840325461bd401685170b4e0eac0308179124224942d2892c80c30564634405f8d56164c2e8852508f1017648d891f123a096c494405b98d200cc1e38c6e80b3115c37f40178f4e014c0f780170325011616787a7008a07bc855403382ea38740ba8d491b39000600083c118dd005e347856f05b2005c0194055818a3ec2027cc5918ad012e324864122ca40ec42b83b325f5011693880ef24ed010683c83a1094d00d630d838121bd007630c8237010e027c04e801d011a0b7c6b4863b006a0f842fc403d8a1a0aea008c68f002100ee24385b48063143c49c402b8c923f62014c2cf0a79009e0f9859e80433e8c001401d8af2041a00bc13b03f9004623b85f480172ebc0348cc480131a9c00140058366198418d4003800a0d0c00b8005059e0024005833d00060c040088027003a33c41748859094216f42d88060803b001400b8009001600440138e6f000a002c18090aa8023001400583010f4d000e0058005059e005c0048209000600840f8801d1ca60044013820904160b3c8e28859061203ec2de85b123aa189c02a40218006001400b80090016004410482cf238a48ac02580fa8007001419e82c1001636cc00880090412005c16791c510b20c2407d80210b6206ec047808d000620c442d886b054a1772013c2cf0edd007630d805a8023001497a80090016082400b82cf10b212242de8011007a00840f887a700520c1406784410a7205ba005c017000a0b3c00491c50016009c0f581f303e200ac924886f19e20124006801d05ce0c34279813b0066433c25080bd24ce0c6a00ec00b004e07cc00b80090056190c006804910de33c42768005003a14e419e924903e207ac16791c500b202f404681bb219e499c37d86750b5e0512015c0170012002c01381f303d6001416791c50056047c07d8091011a02f406491b323860cf416382750c4e020c00b8309117900ae0028017059e0024005802703e207ac8e292f5005244d402c40298122023405e80c9058e240c89340278016002400b8021800a0b3c3b7848920de0494018401d816e4772005c0052456002400b82cf10b24a6c2bb801d0016205c377808d06c2012a00ec0052456005c1848009059e21642bb8489253600748e2803b0022049407d80bd23664a347a280210bb6357c00690cf11260b5c53a83dd090500860468028803b005c00282cf0ede00260048017000a0b3c42c81db24e1002600b8005059e0084004834b0692493400e82e7061a0cf409d8859084e122418490cf03aa00ac1f88245008218840f9857d004e42cc3888eb304ea1b3c3ad40418376075417380530f0a07dc34480bd251a16342c58f4524ba2774074883c803b01040048021002e12240928065003a18841648328803b00149158017061206ec0208009091201949268427059e2164760802106960d2408f82d7008a42ac867868914ea009c033938b200a0174027805f02d606ac00e86e5029d017e53a82d71616017a027c521177a013c0f2867080bf0f74006405d804200148559005002e00241a58349249a01041678859008a009c06c806701fe4e2c14e90cf14ea1a2491582d7061206ec2138ec1023e19a43668503094201740b583670136054c09e405d94ea0b5c585806300d6017c02e40678082001400b82cf10b2011400490cf14ea0084344922b05ae0c240dd848900ca49342138ec1023e175c03882d71616019a038c16b0356007472d8e4f042e3912033c0030ce201aa031c6970d9247a43b6869b06b5017e34b8a7505ae2c2c36487e723d21c7c3d8869b026636e45ad405d8d2e0b5c4ee852124be1b2417d871f075205f2022c00524560b5c00b83090082109c5858021024a048c16788590012149439783271abe120c1ee87828083001400b80090042) (ReplayFast.packedGroup 6 0x17602e8bef124501768f0892b0d323e3c49680230d5e0fdc307852b038a1ebc289805d0d16249a02ec315066a247a01ec5210d0a00f202dc05b142e003c26c8930806b367c01a4033833e046a011c02d00b6275c0dd80550046003401985248047003c4f481ad004a278c23c845f0c163114011405b800600be357800300b61aac2998fd9005e00c202dc04f000500ce01689d703c600340f989c100aa003c02e83890066016c3b2862b0e824b7c11087d080bb00b413e89d680b7000c0218070808b32f498e8078802f335c1678311008a173400b82e8805f1abc299805b1fea045c0178bdd0981016e26392f70b6633f202cd1e10005011618886b1008901363558002803b44bc00e804c806f002449940358006186c81d8ed70c9204bc75080350bce00dc38a40318abe3e8c35586af000a00c426084c7092a413202ac0030027004c355403180622f74357802f0926130c0ca82ff027d00fe01f83c9078a32e201fce6d07a232d2015c60d2401003e001800d00562bd4168800f0d6215ac18888590009003e3578311000a00fc368802b15ea0b4400686ab00aa07cc898901f05e6131c03e800e80ab0034029c2d110b212240ff856d0b12077c253403f93e22e841888aa303f6261c1098005005a2cc40158af5001a14cc5ca81af007e2944160829f0376391a01fc311000a0b44898901f05e62162015c319005a27c45988fa3154601545ca898703520164528829f06b21d943b387570ea200fc9a88ba5174200ac0294059805a2cc44f8800d03e632043128511263601aa02ac02d16623e8c55189f1065a00340d6805906aa29443b381f30c4a1d4498d805480b300b459889f1053e0cb42728043174101569a88ba080a7000c028c04b009f0c44002404b8d5e000a021d205001900d618885730f4e08d401a818300a6043a003c003000e1aaa01cc3332139001e897800305de0bb416a8ff500721a4434983150b42173c2e68005005205cc07184c322be2f742db8541000e00dc38a81bf010212040259167002243a420c8b0b0e26010404c854f05fa1d24206854d044a013c2b3821d04d101063898927123a058402e403985aa1a4c3ae80048033006498e907100f100de06180c1069900c62d9918c80271744006401182b200440a68157191900460ac847518fd001e8b6828d01820b1a002c02d062e1aac00882e1005a0c5c00280070b9a004c0069135005a06ec2e68049006e015c1bb83a100820b24842848f190a108420b808b02e200c402d40379f1e355423c831b006316cc9168138802700b418b80050b9a00440039135192a172c246851700ae1b341d0841705920c740cc8c85026a022c1a64011805a0c5c35580070eaa00b401b81bb00260b540a182d30d260c5c00285cd1f1e001c006803105821d141bd9085102a458c0084031a25e3e3c1bd9163005a00e40328030807319243814037800e19ea018c4ff04e603c41014013800e0bb2008c03913ba017a003c02d000e32f47064007805a0c5c355802d062e00147c7804726120b9c17185cd102e049439d869504da18c424f848d03d20034003801100260bdc16e8291047618a401b84591e6206ec01c89dd00620d7c26c8068807306ec03780990086132c987403786363d5c1da80550849004e0168f8f102e049439d826d00ce205c092873b008e1a5424f848d063616dc2d983b500b21b42008c5bb04ca0c6c2db8908800f00b418b800505c60b9c2e68817024a1cec34a826d0c6200340f4849f1f1e011c00882f705ba08e411d8629000e0d1c2364011902e049439d8695091a127424f8631008e00b4008855b0ac23cc400984730a6e11b4103820480271a5424e85610ab61124016847d264e04a2008c53f076a018c18d4007863600447ab8424800b00140638cbd005a03241a64005806e0b840308007219e00e401b82e7226a018486782e10092001c47b85cb07720034002801280734c748388734806f00e4036874500a244d4799837b225e01cc016831700c201d428d839b074e3d2c83c868f0d5619842fa82131f7200da03ad20f00ee413a036c051005a0c5c030806d094241d4355406d80a201848678073269a01b489f8005800a01ea028c02d00e601b4030800700ea44bc3a2837b24a21f74028851b07363d2c83c8709010612a448440839af6061c33940518e8a494489a912f005a4c7483881710e8a06ec02d88150e8a01449af912f05da006c051407585c6049400990cf1f7501ce33d80610106001c036802d00e601d428b90750365020e01680610a2e01cc0368007063606641b880c304c601d6171812506ee01d41d0407b8da201de04a926680e745341dd934d080901b6003800c80d327240968a0080c3001c2ea802d0d560c5a02fc1771252132c492403b8186423a009c0e1063500467fc831d0d11001e003801305ce0634171802d062e1aac2e886bb002200ec23c81a10c461674366841b0a2a436413c81df00c100ee02386ab0ba2084c37a831b005a06ec0c68047004e16a489f82c10d1202a401d805f0a9201dc4bf405f858201ea008c00700260b9c01683170d761b6c034845900c6039c35585d1031a0b0c36d804704261bd40168517004e451403685a7056e121428e803b01060044018c919123e3c3c4984011893200444ba899f136e2504039829f1d39)) (q (ReplayFast.packedGroup 5 0x5423c800b22560c6c17183e302c5002e00080030d5617547d186af000a12e42c4802910b1001e00186af1f46001435585cd000e00141738e79003244aa004c0030d5e0c540dd8fa3000a1aac004800b001a001e00382e3002e075a006c0030d5617347d186af000a0b9c0248011050e3fd2005c0030d5e0c540dd800100b600244ee802300161aac2ea8fa3000a005426c89f68017000c7d186af000a00041fb845d08f2007401f8cb909720f3c7344001800600b4025831100b201342e78005001a493400581bb000200244ee80370026006c26c85b9004227dc5088a150d960e343398c6b141618ac11340138006012c016804d062200140058661002609c4867803a8027000c0258311000a00d4168912f0056005c100400b8a663f64330803080030164001804d001a012c1888005006a00b40dd8001001619b401282d1225e00ac009831a8017000c0258311009a173c1098035005a06ec0008005249a0164006800b1e6e00ac1db82e311ed002e18880050052002c1e083c905da004c66e8ccf042e330a000c00300960c440268005249a016400685cf006a00b4825804700fe4a8c897801f083e00cc1db8000806f0164001804d001a012c188802d0cda0094275803f05a200aa01ac04b000600d4170837700ae4784084403580960b9c001831122560012015c00300960c44002924d21663e3c1db40258cc60a3413840218d5e146c73c8489225240142f7401da546011c895401385c60ddc1888681219e005c0eb85d4801f000c00e8013001d0076001802d004224dc00e89470082003200ec02b130a00944ae800d03e60072012c96500120a940158985065a139401a8982804300940108946804b195412382c112ca00ac4c280250a06442c006402580860bc43068009054a00944c181fb0426312c01c402b809e251c022800900aa003c01e8937000600ac3ec87b9243e00dc006404f809e0116022800c809f00f449b800900aa003c01587df0eda000c189927312c900f6016803c808b015400780030c5a00da01ec00d007a0154007800912ca0a9430080030b9a260c316865b0fb21ee490f8947008307cc0c1403d80aa003c0048965054a180400184e3130618b4356865b0fb21ee490f8311128d00de9028982802f12240284009801224cc3578023006e005c495804f008201747c7892f125a1ad4184924d007a16e413d851b124501060278489062200b400b86ab061217540ff804105a2075c8828e7922560114897403780a6000a00bc03700a20c2400b4053866a22bc48f4017806e008c49488110996249424486ab03fe005c457804100a6466406f8397004d) (q (ReplayFast.packedGroup 1 0x1c006800100061aac2ea8fa304261abc0028315003a122400584a7004e0b9c80282c108710036003800f0002000c35585d51f461abc002801d0912) (ReplayFast.packedGroup 0 0x1802f00061abc18a81bb0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31596 : (runProg 6 (evenMask 217) (s31596,get4 s31596 0) p31596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h44 h52 h64 h76 h84 h90 h94 h95 h100 h106 h108 h123 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31596 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z940,(R Z5158 u84 84),Z940,Z940⟩,⟨Z1936,Z5830,Z1936,Z1936⟩,⟨(R u62 Z2774 62),Z7266,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4360,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1139 7),Z5308,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2081 u100 100),Z6734,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2940 57),(R Z7512 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z386,Z4680,Z386,Z386⟩,⟨(R u95 Z1372 95),Z5555,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R Z2347 u125 125),Z6869,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3388,(R Z7821 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u14 Z677 14),(R (R Z4843 u76 76) u100 100),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u65 Z1703 65),(R Z5678 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2581 u52 52),Z7017,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4016 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z5188 u84 84),Z1023,Z1023⟩,⟨Z1969,Z5864,Z1969,Z1969⟩,⟨(R u126 Z2813 126),Z7309,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z294 u78 78),Z4440,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1195,(R Z5450 u100 100),Z1195,Z1195⟩,⟨(R u106 Z2180 106),Z6764,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3032 57),(R Z7586 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R (R (R Z4756 u76 76) u84 84) u100 100),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R Z1470 u31 31),Z5584,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2405,Z6896,Z2405,Z2405⟩,Z3472⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4874 u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R Z1761 u100 100),(R Z5699 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2613,Z7069,Z2613,Z2613⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4158 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1073,Z5245,Z1073,Z1073⟩,⟨(R u7 Z1996 7),(R Z6309 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2855,Z7400,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z320 71),(R Z4492 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1230 u84 84),Z5492,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2236 u108 108) u123 123),(R Z6796 u28 28),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨(R u62 Z3189 62),Z7660,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4781 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5618,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u127 Z2446 127),Z6921,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3528⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z5061 u84 84) u100 100),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u44 Z1820 44),Z5735,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2660 u123 123),Z7158,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4212,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,Z5278,Z1103,Z1103⟩,⟨Z2046,Z6679,Z2046,Z2046⟩,⟨Z2910,(R Z7447 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R u7 Z339 7),Z4548,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1316 90),Z5516,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2310,Z6833,Z2310,Z2310⟩,⟨Z3335,(R Z7749 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u14 Z609 14),(R Z4819 u76 76),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u95 Z1640 95),Z5648,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z6949 u28 28),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3613⟩,⟨⟨Z859,(R Z5125 u84 84),Z859,Z859⟩,⟨Z1900,Z5796,Z1900,Z1900⟩,⟨Z2735,(R Z7205 u28 28),Z2735,Z2735⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,(R Z5163 u84 84),Z958,Z958⟩,⟨Z1952,Z5840,Z1952,Z1952⟩,⟨(R u62 Z2783 62),(R Z7276 u52 52),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4380,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z5428,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6745,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2945 57),(R Z7525 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4698,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u95 Z1379 95),Z5561,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6881 u52 52),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3425⟩,⟨⟨(R u7 Z710 7),(R (R Z4847 u76 76) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1713,(R Z5683 u100 100),Z1713,Z1713⟩,⟨Z2589,Z7038,Z2589,Z2589⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4028 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1044,Z5219,Z1044,Z1044⟩,⟨Z1974,Z6029,Z1974,Z1974⟩,⟨Z2821,Z7332,Z2821,Z2821⟩⟩,⟨⟨(R u7 Z304 7),(R Z4470 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1203,Z5461,Z1203,Z1203⟩,⟨(R (R u106 Z2187 106) u122 122),Z6772,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7592 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z499,(R (R Z4761 u76 76) u84 84),Z499,Z499⟩,⟨(R u95 Z1487 95),(R Z5591 u100 100),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R Z2425 u63 63),Z6902,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3501⟩,⟨⟨(R u14 Z770 14),(R Z4884 u76 76),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1788,(R Z5705 u100 100),Z1788,Z1788⟩,⟨(R Z2635 u52 52),Z7075,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4168 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,(R Z5251 u100 100),Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z6345,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z2862 127),(R Z7413 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4502 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1234 u84 84),Z5497,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2241 u123 123),(R Z6804 u52 52),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7691 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z547,(R Z4802 u76 76),Z547,Z547⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5625,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u44 Z2461 44),Z6927,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3547⟩,⟨⟨(R u1 Z823 1),(R Z5095 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u44 Z1827 44),Z5741,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2665 u123 123),(R Z7178 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3809⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4240,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,Z5288,Z1114,Z1114⟩,⟨Z2054,Z6715,Z2054,Z2054⟩,⟨Z2917,Z7463,Z2917,Z2917⟩⟩,⟨⟨(R u7 Z343 7),Z4610,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5523 u100 100),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2320,(R Z6841 u28 28),Z2320,Z2320⟩,⟨Z3352,(R (R Z7757 u28 28) u52 52),Z3352,Z3352⟩⟩,⟨⟨Z644,(R Z4829 u76 76),Z644,Z644⟩,⟨(R u1 Z1663 1),(R Z5656 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),(R Z6969 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3617⟩,⟨⟨(R Z885 u26 26),(R (R Z5131 u84 84) u100 100),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1908,Z5805,Z1908,Z1908⟩,⟨Z2744,Z7220,Z2744,Z2744⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3980 u76 76) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R Z5172 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1957,Z5848,Z1957,Z1957⟩,⟨(R u62 Z2790 62),Z7295,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4404,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z5440,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),Z6751,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2962 121),Z7547,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4712,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 Z1424 90),Z5569,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2377 126),Z6887,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3443⟩,⟨⟨(R u7 Z723 7),(R Z4853 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1735,(R Z5688 u100 100),Z1735,Z1735⟩,⟨Z2599,Z7053,Z2599,Z2599⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4124 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1053,Z5227,Z1053,Z1053⟩,⟨(R u7 Z1981 7),Z6189,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2837,Z7347,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z309 7),(R Z4479 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1210,Z5477,Z1210,Z1210⟩,⟨(R u44 Z2196 44),(R Z6783 u28 28),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),(R Z7616 u52 52),(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨Z514,(R (R Z4765 u76 76) u84 84),Z514,Z514⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z5595 u100 100),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R u127 Z2430 127),(R Z6907 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3508⟩,⟨⟨Z783,(R Z4890 u76 76),Z783,Z783⟩,⟨Z1802,Z5723,Z1802,Z1802⟩,⟨Z2643,(R Z7105 u52 52),Z2643,Z2643⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4180 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R Z5255 u100 100),Z1082,Z1082⟩,⟨(R u71 Z2019 71),(R Z6493 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2869 127),Z7423,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4507 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5504,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u44 Z2250 44),Z6811,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7713,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u44 Z553 44),(R Z4807 u76 76),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R (R Z1627 u28 28) u31 31),Z5633,(R (R Z1627 u28 28) u31 31),(R (R Z1627 u28 28) u31 31)⟩,⟨(R Z2478 u64 64),Z6935,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3575⟩,⟨⟨(R u65 Z843 65),(R (R Z5103 u84 84) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u44 Z1836 44),Z5748,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2703,(R Z7192 u28 28),Z2703,Z2703⟩,Z3824⟩⟩,⟨⟨⟨Z162,(R Z4322 u100 100),Z162,Z162⟩,⟨(R Z1123 u94 94),Z5295,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2070,Z6720,Z2070,Z2070⟩,⟨(R Z2926 u128 128),Z7474,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4634,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R Z5527 u100 100),Z1341,Z1341⟩,⟨Z2332,Z6857,Z2332,Z2332⟩,⟨Z3359,Z7797,Z3359,Z3359⟩⟩,⟨⟨(R Z650 u78 78),(R Z4833 u76 76),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u1 Z1675 1),(R Z5660 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2542 121),(R Z6982 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3635⟩,⟨⟨(R u90 Z907 90),(R (R Z5135 u84 84) u100 100),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1921,Z5812,Z1921,Z1921⟩,⟨Z2761,(R Z7228 u28 28),Z2761,Z2761⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4002 u76 76) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,(R Z5176 u84 84),Z973,Z973⟩,⟨Z1963,Z5857,Z1963,Z1963⟩,⟨(R u126 Z2806 126),Z7300,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z270,Z4416,Z270,Z270⟩,⟨(R u71 Z1174 71),(R Z5446 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z6757,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7576 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4751 u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,Z5578,Z1447,Z1447⟩,⟨(R u126 Z2388 126),(R Z6891 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3451⟩,⟨⟨(R u71 Z740 71),(R Z4869 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u106 Z1755 106),(R Z5693 u100 100),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2608 u122 122),Z7060,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4144 u84 84) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1060,(R Z5235 u100 100),Z1060,Z1060⟩,⟨(R u7 Z1990 7),Z6273,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2850 u63 63),Z7378,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4484 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1223,Z5484,Z1223,Z1223⟩,⟨Z2207,Z6788,Z2207,Z2207⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7641 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z519,(R Z4773 u76 76),Z519,Z519⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5601,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u127 Z2439 127),Z6912,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3521⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4896 u76 76),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R Z1815 u100 100),Z5729,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2651,Z7145,Z2651,Z2651⟩,Z3787⟩⟩,⟨⟨⟨Z88,Z4200,Z88,Z88⟩,⟨Z1088,Z5264,Z1088,Z1088⟩,⟨Z2030,Z6515,Z2030,Z2030⟩,⟨(R (R Z2899 u52 52) u64 64),Z7438,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4532,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),Z5512,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2260 44),Z6824,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3322,(R Z7741 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u44 Z561 44),(R Z4811 u76 76),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5641,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6941,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3593⟩,⟨⟨(R u65 Z851 65),(R Z5118 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,Z5791,Z1894,Z1894⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7200 u52 52),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4348,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1128 u94 94),Z5301,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2077 u100 100),(R Z6729 u52 52),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2935 57),Z7494,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4644,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1365 u28 28),Z5539,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2342 u125 125),Z6863,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3382,Z7802,Z3382,Z3382⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4838 u76 76) u100 100),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1695 65),(R Z5674 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),(R Z6996 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3647⟩,⟨⟨Z922,(R Z5142 u84 84),Z922,Z922⟩,⟨Z1925,Z5820,Z1925,Z1925⟩,⟨(R Z2769 u125 125),(R Z7250 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z942,(R Z5160 u84 84),Z942,Z942⟩,⟨Z1937,Z5832,Z1937,Z1937⟩,⟨(R u62 Z2777 62),Z7267,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z194,Z4364,Z194,Z194⟩,⟨(R u7 Z1141 7),Z5310,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2082 u100 100),Z6737,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2941 57),Z7515,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z387,Z4684,Z387,Z387⟩,⟨(R u95 Z1373 95),Z5556,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2348,Z6875,Z2348,Z2348⟩,⟨Z3390,Z7824,Z3390,Z3390⟩⟩,⟨⟨(R u14 Z678 14),(R (R Z4844 u76 76) u100 100),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u65 Z1704 65),(R Z5680 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2582 u52 52),Z7019,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4020 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,(R Z5190 u84 84),Z1032,Z1032⟩,⟨Z1971,Z5866,Z1971,Z1971⟩,⟨(R u126 Z2815 126),(R Z7310 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z295 u78 78),Z4456,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1197,(R Z5451 u100 100),Z1197,Z1197⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),Z6765,(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨(R u57 Z3033 57),(R Z7589 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R (R Z4757 u76 76) u84 84),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1472,(R Z5587 u100 100),Z1472,Z1472⟩,⟨Z2408,Z6898,Z2408,Z2408⟩,Z3489⟩,⟨⟨(R u71 Z749 71),(R Z4876 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R Z5700 u100 100),Z1765,Z1765⟩,⟨Z2629,Z7070,Z2629,Z2629⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4160 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1074,(R Z5247 u100 100),Z1074,Z1074⟩,⟨(R u7 Z1997 7),(R Z6311 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2856 127),Z7404,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4494 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1231 u84 84),Z5494,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2238 u108 108) u123 123),Z6798,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨(R u62 Z3191 62),Z7668,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4782 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5621,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2449,(R Z6922 u28 28),Z2449,Z2449⟩,Z3531⟩,⟨⟨Z811,(R Z5064 u84 84),Z811,Z811⟩,⟨Z1822,Z5736,Z1822,Z1822⟩,⟨(R Z2661 u123 123),Z7173,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4218,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,Z5282,Z1105,Z1105⟩,⟨Z2047,Z6685,Z2047,Z2047⟩,⟨Z2911,(R Z7448 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z340 7),Z4590,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1317 90),Z5518,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2316,Z6834,Z2316,Z2316⟩,⟨Z3339,(R Z7751 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z615,(R Z4824 u76 76),Z615,Z615⟩,⟨Z1649,Z5650,Z1649,Z1649⟩,⟨Z2507,(R Z6957 u52 52),Z2507,Z2507⟩,Z3614⟩,⟨⟨Z864,(R (R Z5127 u84 84) u100 100),Z864,Z864⟩,⟨Z1902,Z5798,Z1902,Z1902⟩,⟨Z2738,Z7208,Z2738,Z2738⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3903 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z961,(R Z5165 u84 84),Z961,Z961⟩,⟨Z1953,Z5841,Z1953,Z1953⟩,⟨(R u62 Z2786 62),Z7278,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4392,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),Z5429,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6746 u52 52),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2947 57),(R (R Z7529 u28 28) u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4700,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 Z1384 95),Z5562,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u62 Z2362 62),Z6884,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3427⟩,⟨⟨(R u7 Z714 7),(R Z4850 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1718,(R Z5684 u100 100),Z1718,Z1718⟩,⟨Z2590,Z7046,Z2590,Z2590⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4036 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,Z5220,Z1046,Z1046⟩,⟨Z1975,Z6031,Z1975,Z1975⟩,⟨Z2825,(R Z7333 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),(R Z4472 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1205,Z5462,Z1205,Z1205⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z6779,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R Z7595 u28 28) u52 52),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z500,(R (R Z4762 u76 76) u84 84),Z500,Z500⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5592 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2426 u63 63),Z6903,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3503⟩,⟨⟨(R u14 Z771 14),(R Z4885 u76 76),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1789,Z5717,Z1789,Z1789⟩,⟨(R Z2637 u52 52),Z7077,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4172 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1078,(R Z5252 u100 100),Z1078,Z1078⟩,⟨(R u71 Z2013 71),Z6405,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2865 127),Z7416,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4504 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,Z5500,Z1235,Z1235⟩,⟨(R u44 Z2247 44),Z6806,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u126 Z3207 126),(R Z7692 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z548,(R Z4804 u76 76),Z548,Z548⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5626,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2463,Z6932,Z2463,Z2463⟩,Z3550⟩,⟨⟨(R u1 Z825 1),(R Z5099 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u44 Z1829 44),Z5744,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2693,(R Z7186 u52 52),Z2693,Z2693⟩,Z3818⟩⟩,⟨⟨⟨Z153,Z4244,Z153,Z153⟩,⟨Z1115,Z5290,Z1115,Z1115⟩,⟨Z2055,Z6716,Z2055,Z2055⟩,⟨Z2920,(R Z7466 u52 52),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z344 7),Z4612,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5524 u100 100),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2323,(R Z6843 u28 28),Z2323,Z2323⟩,⟨Z3353,(R (R Z7761 u28 28) u52 52),Z3353,Z3353⟩⟩,⟨⟨(R Z646 u78 78),(R Z4830 u76 76),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1666 1),(R Z5657 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),(R Z6972 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3618⟩,⟨⟨(R u90 Z895 90),(R (R Z5132 u84 84) u100 100),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1914,Z5808,Z1914,Z1914⟩,⟨Z2748,Z7221,Z2748,Z2748⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3982 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),(R Z5173 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1959,Z5850,Z1959,Z1959⟩,⟨(R u62 Z2792 62),Z7296,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4408,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5441,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u121 Z2123 121),Z6753,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2963 121),(R Z7559 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4716,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1427,Z5570,Z1427,Z1427⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6888,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,Z3445⟩,⟨⟨(R u71 Z733 71),(R Z4856 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u106 Z1743 106),(R Z5689 u100 100),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2602,Z7054,Z2602,Z2602⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4132 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1054,Z5230,Z1054,Z1054⟩,⟨(R u7 Z1984 7),(R Z6195 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2847 u63 63),(R Z7351 u52 52),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4480 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1212,Z5478,Z1212,Z1212⟩,⟨(R u44 Z2198 44),Z6785,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),(R Z7625 u52 52),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z515,(R (R Z4766 u76 76) u84 84),Z515,Z515⟩,⟨(R u62 Z1515 62),(R Z5596 u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u127 Z2433 127),Z6909,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3515⟩,⟨⟨Z794,(R Z4891 u76 76),Z794,Z794⟩,⟨Z1805,Z5725,Z1805,Z1805⟩,⟨Z2645,Z7121,Z2645,Z2645⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4182 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1084,(R Z5256 u100 100),Z1084,Z1084⟩,⟨(R u71 Z2021 71),Z6505,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2874,Z7427,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z330 71),(R Z4508 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5506,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u44 Z2251 44),Z6813,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3318,Z7715,Z3318,Z3318⟩⟩,⟨⟨(R u44 Z555 44),(R Z4808 u76 76),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5634,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2482,(R Z6936 u28 28),Z2482,Z2482⟩,Z3579⟩,⟨⟨(R u65 Z845 65),(R Z5108 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z5750,Z1871,Z1871⟩,⟨(R Z2714 u84 84),Z7194,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3825⟩⟩,⟨⟨⟨Z163,Z4328,Z163,Z163⟩,⟨(R Z1124 u94 94),Z5296,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2071,Z6723,Z2071,Z2071⟩,⟨(R Z2928 u128 128),(R Z7477 u52 52),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4636,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5528 u100 100),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2334,Z6858,Z2334,Z2334⟩,⟨Z3372,Z7798,Z3372,Z3372⟩⟩,⟨⟨Z651,(R Z4834 u76 76),Z651,Z651⟩,⟨(R u65 Z1689 65),(R Z5661 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),(R Z6990 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3642⟩,⟨⟨(R u90 Z908 90),(R (R Z5136 u84 84) u100 100),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1922,Z5814,Z1922,Z1922⟩,⟨Z2764,(R Z7236 u52 52),Z2764,Z2764⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4004 u76 76) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z976,(R Z5178 u84 84),Z976,Z976⟩,⟨Z1965,Z5858,Z1965,Z1965⟩,⟨(R u126 Z2807 126),Z7301,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z285,(R Z4422 u100 100),Z285,Z285⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5447 u100 100),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u106 Z2167 106),Z6758,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3020 57),(R Z7578 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4753 u76 76) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1455,Z5579,Z1455,Z1455⟩,⟨(R u126 (R u106 Z2391 106) 126),Z6893,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,Z3455⟩,⟨⟨(R u71 Z742 71),(R Z4870 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1756 106),(R Z5694 u100 100),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2610 u122 122),Z7061,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4146 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1067,Z5238,Z1067,Z1067⟩,⟨(R u7 Z1992 7),Z6299,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2851 u63 63),(R Z7386 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4486 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1224,Z5485,Z1224,Z1224⟩,⟨Z2209,(R Z6791 u52 52),Z2209,Z2209⟩,⟨(R u62 Z3181 62),(R Z7646 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z535,(R Z4775 u76 76),Z535,Z535⟩,⟨(R u95 Z1585 95),Z5602,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨(R u127 Z2441 127),Z6918,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3522⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4898 u76 76),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R Z1816 u100 100),Z5730,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2652,Z7153,Z2652,Z2652⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4204,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1098,Z5265,Z1098,Z1098⟩,⟨Z2041,(R Z6549 u28 28),Z2041,Z2041⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7442 u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z334,Z4540,Z334,Z334⟩,⟨(R u121 Z1277 121),Z5513,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2261 44),(R Z6829 u28 28),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3326,(R Z7742 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u44 Z564 44),(R Z4813 u76 76),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5643,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6944 u52 52),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3594⟩,⟨⟨(R u65 Z853 65),(R Z5119 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1895,Z5792,Z1895,Z1895⟩,⟨(R (R Z2718 u84 84) u100 100),Z7202,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4352,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1129,Z5304,Z1129,Z1129⟩,⟨(R Z2078 u100 100),Z6731,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2936 57),(R Z7499 u52 52),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4660,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5540,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2344 u125 125),Z6864,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3384,Z7803,Z3384,Z3384⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4840 u76 76) u100 100),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1698 65),(R Z5675 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3649⟩,⟨⟨Z926,(R Z5145 u84 84),Z926,Z926⟩,⟨Z1928,Z5821,Z1928,Z1928⟩,⟨(R Z2770 u125 125),(R Z7252 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,(R Z5161 u84 84),Z943,Z943⟩,⟨Z1949,Z5833,Z1949,Z1949⟩,⟨(R u62 Z2780 62),Z7272,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4372,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),Z5418,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z6741,Z2083,Z2083⟩,⟨(R u57 Z2942 57),Z7516,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4688,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,Z5557,Z1375,Z1375⟩,⟨(R u62 Z2351 62),(R Z6876 u52 52),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3413,(R Z7825 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z705,(R (R Z4845 u76 76) u100 100),Z705,Z705⟩,⟨Z1706,(R Z5681 u100 100),Z1706,Z1706⟩,⟨(R Z2586 u52 52),(R Z7020 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4022 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1038,(R Z5210 u100 100),Z1038,Z1038⟩,⟨Z1972,Z5869,Z1972,Z1972⟩,⟨(R u126 Z2816 126),Z7320,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z297 u78 78),Z4464,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1200,(R Z5452 u100 100),Z1200,Z1200⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z6767,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u57 Z3034 57),(R Z7590 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u106 (R u90 Z486 90) 106),(R (R Z4759 u76 76) u84 84),(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,⟨(R u95 Z1484 95),(R Z5589 u100 100),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R Z2422 u63 63),(R Z6899 u52 52),(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3498⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4881 u76 76),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1773,(R Z5702 u100 100),Z1773,Z1773⟩,⟨Z2632,Z7071,Z2632,Z2632⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4162 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1075,(R Z5249 u100 100),Z1075,Z1075⟩,⟨(R u71 Z2007 71),Z6329,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z2859 127),(R Z7409 u52 52),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4498 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1232,Z5495,Z1232,Z1232⟩,⟨(R (R Z2239 u108 108) u123 123),Z6799,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨(R u62 Z3192 62),(R Z7676 u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4800 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5622,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2454,Z6924,Z2454,Z2454⟩,Z3534⟩,⟨⟨(R u1 Z814 1),(R Z5071 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u44 Z1823 44),Z5739,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2663 u123 123),Z7174,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4224,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1106,Z5283,Z1106,Z1106⟩,⟨Z2052,Z6713,Z2052,Z2052⟩,⟨Z2914,(R (R Z7451 u28 28) u52 52),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z341 7),Z4592,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1322 90),Z5519,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2318,(R Z6837 u52 52),Z2318,Z2318⟩,⟨Z3341,(R (R Z7752 u28 28) u52 52),Z3341,Z3341⟩⟩,⟨⟨Z618,(R (R Z4826 u76 76) u100 100),Z618,Z618⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5654 u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2509 57),(R Z6961 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3615⟩,⟨⟨Z877,(R (R Z5129 u84 84) u100 100),Z877,Z877⟩,⟨Z1903,Z5799,Z1903,Z1903⟩,⟨Z2740,Z7209,Z2740,Z2740⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3918,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),(R Z5168 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1955,Z5844,Z1955,Z1955⟩,⟨(R u62 Z2787 62),Z7293,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4396,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5431 u100 100),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6749,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2948 57),(R Z7530 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4704,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1391 u123 123),Z5563,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6885,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3428⟩,⟨⟨(R u7 Z716 7),(R Z4851 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1724,(R Z5685 u100 100),Z1724,Z1724⟩,⟨Z2596,Z7047,Z2596,Z2596⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4044 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1049,Z5222,Z1049,Z1049⟩,⟨Z1976,Z6041,Z1976,Z1976⟩,⟨Z2826,Z7337,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z306 7),(R Z4477 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1206,Z5473,Z1206,Z1206⟩,⟨Z2189,Z6780,Z2189,Z2189⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),Z7605,(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z503,(R (R Z4763 u76 76) u84 84),Z503,Z503⟩,⟨(R u62 Z1504 62),(R Z5593 u100 100),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2427 u63 63),Z6905,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3505⟩,⟨⟨(R u14 Z774 14),(R Z4886 u76 76),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1790,Z5718,Z1790,Z1790⟩,⟨Z2640,(R Z7080 u52 52),Z2640,Z2640⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4174 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R Z5253 u100 100),Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z6425,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2866 127),Z7417,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4505 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),Z5501,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2248 44),(R Z6808 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z7695 u28 28) u52 52),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4805 u76 76),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u95 Z1600 95),Z5630,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u44 Z2467 44),Z6933,(R u44 Z2467 44),(R u44 Z2467 44)⟩,Z3572⟩,⟨⟨(R u1 Z827 1),(R Z5100 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1831,Z5745,Z1831,Z1831⟩,⟨Z2694,Z7188,Z2694,Z2694⟩,Z3821⟩⟩,⟨⟨⟨Z160,Z4248,Z160,Z160⟩,⟨Z1118,Z5292,Z1118,Z1118⟩,⟨Z2058,Z6717,Z2058,Z2058⟩,⟨Z2923,Z7469,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z361 71),Z4624,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5525 u100 100),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2325,(R (R Z6846 u28 28) u52 52),Z2325,Z2325⟩,⟨Z3355,(R Z7762 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z647 u78 78),(R Z4831 u76 76),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1668 1),(R Z5658 u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2538 121),Z6976,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3619⟩,⟨⟨Z897,(R (R Z5133 u84 84) u100 100),Z897,Z897⟩,⟨Z1919,Z5809,Z1919,Z1919⟩,⟨Z2757,(R Z7225 u52 52),Z2757,Z2757⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3984 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R Z5174 u84 84),Z969,Z969⟩,⟨Z1961,Z5854,Z1961,Z1961⟩,⟨(R u126 Z2800 126),(R Z7297 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z247,Z4412,Z247,Z247⟩,⟨(R u71 Z1171 71),(R Z5443 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),(R Z6754 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7567,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4722,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1433 90),Z5574,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2382 126),Z6889,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3446⟩,⟨⟨(R u71 Z736 71),(R Z4857 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1744,(R Z5690 u100 100),Z1744,Z1744⟩,⟨Z2605,Z7055,Z2605,Z2605⟩,Z3733⟩⟩,⟨⟨⟨Z35,(R Z4136 u84 84),Z35,Z35⟩,⟨Z1056,Z5232,Z1056,Z1056⟩,⟨(R u7 Z1986 7),Z6245,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2848,(R Z7357 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z314 7),(R Z4481 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1217,Z5479,Z1217,Z1217⟩,⟨Z2200,Z6786,Z2200,Z2200⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7633 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z517,(R Z4771 u76 76),Z517,Z517⟩,⟨(R u62 (R u14 Z1516 14) 62),Z5599,(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨(R u127 Z2435 127),Z6910,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3517⟩,⟨⟨Z804,(R Z4892 u76 76),Z804,Z804⟩,⟨(R Z1813 u100 100),Z5726,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2646,(R Z7126 u52 52),Z2646,Z2646⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4184 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1086,Z5260,Z1086,Z1086⟩,⟨(R u71 Z2022 71),Z6509,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2878,(R Z7434 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z331 71),Z4524,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5509 u100 100),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u44 Z2252 44),(R Z6816 u52 52),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3319,(R Z7716 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z557,(R Z4809 u76 76),Z557,Z557⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5636,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2489,Z6938,Z2489,Z2489⟩,Z3589⟩,⟨⟨(R u65 Z847 65),(R Z5113 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,Z5789,Z1879,Z1879⟩,⟨(R (R Z2715 u84 84) u100 100),Z7195,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3826⟩⟩,⟨⟨⟨Z164,Z4340,Z164,Z164⟩,⟨(R Z1126 u94 94),Z5299,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2072,Z6724,Z2072,Z2072⟩,⟨(R Z2929 u128 128),Z7489,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z4638,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5529 u100 100),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2336,Z6860,Z2336,Z2336⟩,⟨Z3373,Z7800,Z3373,Z3373⟩⟩,⟨⟨(R u14 Z653 14),(R Z4835 u76 76),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u65 Z1692 65),(R Z5672 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R Z6993 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3644⟩,⟨⟨(R u90 Z910 90),(R Z5139 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1923,Z5818,Z1923,Z1923⟩,⟨(R Z2766 u125 125),Z7241,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4008 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,(R Z5181 u84 84),Z982,Z982⟩,⟨Z1966,Z5860,Z1966,Z1966⟩,⟨(R u126 Z2809 126),Z7302,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z289,(R Z4424 u100 100),Z289,Z289⟩,⟨Z1182,(R Z5448 u100 100),Z1182,Z1182⟩,⟨(R u106 Z2169 106),Z6759,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z3021 57),Z7581,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z436,(R (R Z4754 u76 76) u84 84),Z436,Z436⟩,⟨Z1464,Z5581,Z1464,Z1464⟩,⟨Z2401,Z6894,Z2401,Z2401⟩,Z3456⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4872 u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1757,(R Z5695 u100 100),Z1757,Z1757⟩,⟨(R Z2611 u122 122),Z7063,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4148 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1070,Z5241,Z1070,Z1070⟩,⟨(R u7 Z1993 7),Z6305,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2852,Z7398,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z318 71),(R Z4488 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1228,Z5486,Z1228,Z1228⟩,⟨Z2226,Z6794,Z2226,Z2226⟩,⟨(R u62 Z3183 62),(R Z7647 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z538,(R Z4777 u76 76),Z538,Z538⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5606,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u127 Z2443 127),Z6919,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3524⟩,⟨⟨(R Z808 u78 78),(R Z4899 u76 76),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1817,Z5732,Z1817,Z1817⟩,⟨Z2655,Z7155,Z2655,Z2655⟩,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4206 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1100,Z5266,Z1100,Z1100⟩,⟨Z2042,(R Z6551 u28 28),Z2042,Z2042⟩,⟨(R (R Z2904 u52 52) u64 64),Z7443,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4542,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),Z5514,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2262 44),Z6831,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3328,(R Z7743 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z599,(R (R Z4814 u76 76) u100 100),Z599,Z599⟩,⟨(R u95 Z1637 95),Z5644,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R Z2504 u128 128),Z6947,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3595⟩,⟨⟨(R u65 Z854 65),(R Z5120 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,Z5793,Z1897,Z1897⟩,⟨Z2719,Z7203,Z2719,Z2719⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4356,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1132 7),Z5305,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2079 u100 100),Z6732,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2938 57),Z7501,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4668,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1369,Z5551,Z1369,Z1369⟩,⟨(R Z2345 u125 125),Z6866,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3385,(R Z7810 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u14 Z675 14),(R (R Z4841 u76 76) u100 100),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u65 Z1700 65),(R Z5676 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2556,Z7009,Z2556,Z2556⟩,Z3651⟩,⟨⟨Z935,(R Z5146 u84 84),Z935,Z935⟩,⟨Z1931,Z5826,Z1931,Z1931⟩,⟨(R Z2771 u125 125),(R (R Z7255 u28 28) u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z956,(R Z5162 u84 84),Z956,Z956⟩,⟨Z1951,Z5835,Z1951,Z1951⟩,⟨(R u62 Z2781 62),Z7273,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4376 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5419 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),Z6743,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2944 57),(R Z7520 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4696,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1378 95),Z5559,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u62 Z2356 62),Z6877,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3422,(R Z7830 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4846 u76 76) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R Z5682 u100 100),Z1712,Z1712⟩,⟨Z2587,(R Z7025 u52 52),Z2587,Z2587⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4024 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1041,Z5217,Z1041,Z1041⟩,⟨Z1973,Z5985,Z1973,Z1973⟩,⟨(R u126 Z2818 126),(R Z7322 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4469 u100 100),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1202,Z5457,Z1202,Z1202⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z6769 u28 28),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3071,(R Z7591 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z493,(R (R Z4760 u76 76) u84 84),Z493,Z493⟩,⟨(R u95 Z1485 95),(R Z5590 u100 100),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2423,Z6900,Z2423,Z2423⟩,Z3500⟩,⟨⟨Z758,(R Z4883 u76 76),Z758,Z758⟩,⟨Z1787,(R Z5703 u100 100),Z1787,Z1787⟩,⟨Z2633,Z7074,Z2633,Z2633⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4164 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,(R Z5250 u100 100),Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z6331,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z2860 127),Z7412,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4500 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1233 u84 84),Z5496,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2240 u108 108) u123 123),Z6800,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨(R u62 Z3193 62),(R Z7690 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z545,(R (R Z4801 u76 76) u100 100),Z545,Z545⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5623,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u44 Z2459 44),Z6925,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3545⟩,⟨⟨(R u1 Z817 1),(R (R Z5090 u84 84) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,Z5740,Z1825,Z1825⟩,⟨(R Z2664 u123 123),Z7175,(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4232,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1109,Z5285,Z1109,Z1109⟩,⟨Z2053,Z6714,Z2053,Z2053⟩,⟨Z2916,Z7461,Z2916,Z2916⟩⟩,⟨⟨(R u7 Z342 7),Z4594,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1328 90),(R Z5521 u100 100),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2319,(R Z6840 u28 28),Z2319,Z2319⟩,⟨Z3351,(R Z7754 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z625,(R Z4827 u76 76),Z625,Z625⟩,⟨Z1659,(R Z5655 u100 100),Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z6965,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3616⟩,⟨⟨Z880,(R (R Z5130 u84 84) u100 100),Z880,Z880⟩,⟨Z1905,Z5800,Z1905,Z1905⟩,⟨Z2741,(R Z7213 u52 52),Z2741,Z2741⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3978 u76 76) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R Z5170 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1956,Z5845,Z1956,Z1956⟩,⟨(R u62 Z2789 62),Z7294,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4400,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),Z5438,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6750,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2961 121),Z7539,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4710,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 Z1421 90),Z5564,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6886,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3430⟩,⟨⟨(R u7 Z720 7),(R Z4852 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1731,(R Z5687 u100 100),Z1731,Z1731⟩,⟨Z2598,(R Z7051 u52 52),Z2598,Z2598⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4122 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,(R Z5223 u100 100),Z1051,Z1051⟩,⟨Z1977,Z6043,Z1977,Z1977⟩,⟨Z2828,(R Z7343 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z308 7),(R Z4478 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1207,Z5476,Z1207,Z1207⟩,⟨(R u44 Z2194 44),Z6782,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),Z7613,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z512,(R (R Z4764 u76 76) u84 84),Z512,Z512⟩,⟨(R u62 Z1509 62),(R Z5594 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2428,Z6906,Z2428,Z2428⟩,Z3506⟩,⟨⟨Z777,(R Z4887 u76 76),Z777,Z777⟩,⟨Z1791,Z5722,Z1791,Z1791⟩,⟨Z2642,Z7100,Z2642,Z2642⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4176 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1081,(R Z5254 u100 100),Z1081,Z1081⟩,⟨(R u71 Z2018 71),(R Z6455 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z2868 127),(R Z7421 u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4506 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5503,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u44 Z2249 44),Z6810,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7705,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨Z551,(R Z4806 u76 76),Z551,Z551⟩,⟨Z1606,Z5632,Z1606,Z1606⟩,⟨(R u44 Z2472 44),Z6934,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3574⟩,⟨⟨(R u65 Z840 65),(R Z5102 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u44 Z1833 44),Z5747,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2697,Z7189,Z2697,Z2697⟩,Z3823⟩⟩,⟨⟨⟨Z161,Z4316,Z161,Z161⟩,⟨Z1121,Z5293,Z1121,Z1121⟩,⟨Z2064,Z6719,Z2064,Z2064⟩,⟨(R Z2925 u128 128),(R Z7472 u52 52),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4628,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5526 u100 100),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2330,Z6856,Z2330,Z2330⟩,⟨Z3357,(R (R Z7768 u28 28) u52 52),Z3357,Z3357⟩⟩,⟨⟨(R Z649 u78 78),(R Z4832 u76 76),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u1 Z1672 1),(R Z5659 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),(R Z6980 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3620⟩,⟨⟨(R u90 Z899 90),(R (R Z5134 u84 84) u100 100),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1920,Z5811,Z1920,Z1920⟩,⟨Z2758,Z7227,Z2758,Z2758⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3992 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,(R Z5175 u84 84),Z971,Z971⟩,⟨Z1962,Z5855,Z1962,Z1962⟩,⟨(R u126 Z2803 126),Z7299,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u14 Z267 14),Z4413,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5445 u100 100),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u121 Z2126 121),Z6756,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7568 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4724,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5575,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 (R u106 Z2386 106) 126),Z6890,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,Z3449⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4868 u76 76),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u106 Z1746 106),(R Z5691 u100 100),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2607 u122 122),Z7056,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4142 u84 84) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1058,Z5233,Z1058,Z1058⟩,⟨(R u7 Z1987 7),(R Z6255 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2849 u63 63),(R Z7375 u52 52),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4483 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1222,Z5481,Z1222,Z1222⟩,⟨Z2206,Z6787,Z2206,Z2206⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7636,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z518,(R (R Z4772 u76 76) u100 100),Z518,Z518⟩,⟨(R u62 (R u14 Z1520 14) 62),Z5600,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R u127 Z2437 127),Z6911,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3519⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4895 u76 76),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R Z1814 u100 100),Z5727,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2649,(R Z7132 u28 28),Z2649,Z2649⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4196,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1087,Z5262,Z1087,Z1087⟩,⟨(R u71 Z2023 71),Z6513,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2888,Z7437,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z332 71),Z4528,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1274 121),Z5510,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2259 44),Z6818,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3321,(R Z7725 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u44 Z559 44),(R Z4810 u76 76),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5638,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2495,Z6939,Z2495,Z2495⟩,Z3591⟩,⟨⟨(R u65 Z849 65),(R (R Z5115 u84 84) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,Z5790,Z1893,Z1893⟩,⟨(R (R Z2716 u84 84) u100 100),Z7196,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3827⟩⟩,⟨⟨⟨Z166,Z4344,Z166,Z166⟩,⟨(R Z1127 u94 94),Z5300,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2076,Z6726,Z2076,Z2076⟩,⟨(R Z2930 u128 128),(R Z7491 u28 28),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4640,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5530 u100 100),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2339,(R Z6861 u52 52),Z2339,Z2339⟩,⟨Z3378,(R Z7801 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u14 Z654 14),(R Z4836 u76 76),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u65 Z1694 65),(R Z5673 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R Z6995 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3645⟩,⟨⟨(R Z913 u84 84),(R Z5141 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1924,Z5819,Z1924,Z1924⟩,⟨(R Z2767 u125 125),(R Z7246 u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4014 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5185 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1968,Z5863,Z1968,Z1968⟩,⟨(R u126 Z2812 126),Z7308,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z292,Z4428,Z292,Z292⟩,⟨Z1193,(R Z5449 u100 100),Z1193,Z1193⟩,⟨(R u106 Z2171 106),(R Z6762 u52 52),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3022 57),Z7582,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,(R (R Z4755 u76 76) u84 84),Z440,Z440⟩,⟨(R Z1469 u31 31),Z5582,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2402,Z6895,Z2402,Z2402⟩,Z3458⟩,⟨⟨(R u71 Z746 71),(R Z4873 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u106 Z1758 106),(R Z5696 u100 100),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2612 u122 122),Z7068,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4154 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1072,Z5242,Z1072,Z1072⟩,⟨(R u7 Z1995 7),Z6307,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2853 127),Z7399,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4490 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1229 u84 84),Z5491,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2233,Z6795,Z2233,Z2233⟩,⟨(R u62 Z3188 62),(R (R Z7650 u28 28) u52 52),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4779 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5617,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u127 Z2444 127),Z6920,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3525⟩,⟨⟨(R Z809 u76 76),(R Z4901 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1819,Z5733,Z1819,Z1819⟩,⟨Z2658,(R Z7156 u52 52),Z2658,Z2658⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4208 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1102,Z5277,Z1102,Z1102⟩,⟨Z2044,(R (R Z6561 u28 28) u52 52),Z2044,Z2044⟩,⟨Z2905,(R Z7446 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R u7 Z336 7),Z4544,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),Z5515,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z6832,Z2295,Z2295⟩,⟨Z3333,(R (R Z7746 u28 28) u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u14 Z606 14),(R Z4817 u76 76),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u95 Z1638 95),Z5645,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6948,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3596⟩,⟨⟨(R u65 Z856 65),(R Z5124 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1898,Z5794,Z1898,Z1898⟩,⟨Z2729,Z7204,Z2729,Z2729⟩,Z3832⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4358,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1135 7),Z5307,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2080,Z6733,Z2080,Z2080⟩,⟨(R u57 Z2939 57),(R Z7510 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4676,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1370,Z5552,Z1370,Z1370⟩,⟨(R Z2346 u125 125),(R Z6867 u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3386,Z7818,Z3386,Z3386⟩⟩,⟨⟨(R u14 Z676 14),(R (R Z4842 u76 76) u100 100),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u65 Z1701 65),(R Z5677 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,(R Z7014 u52 52),Z2560,Z2560⟩,Z3663⟩,⟨⟨Z938,(R Z5157 u84 84),Z938,Z938⟩,⟨Z1934,Z5829,Z1934,Z1934⟩,⟨Z2772,Z7265,Z2772,Z2772⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31596 ok31596)
