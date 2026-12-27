import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s38179 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293449) (lf 7305766418486741418004) (lf 90117)) (node (lf 6375596055) (lf 1026937269984591883) (lf 6375596055) (lf 6375596055)) (node (lf 16711688377) (lf 1008905280094470196) (lf 16711688377) (lf 16711688377)) (node (lf 991329) (lf 1103496267042521096) (lf 991329) (lf 991329))) (node (node (lf 221195) (lf 3359035) (lf 8560181047596826542106) (lf 221195)) (node (lf 12148121765) (lf 810731501582188568) (lf 12148121765) (lf 12148121765)) (node (lf 106115557171377) (lf 7822284280641524072506) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709890896033) (lf 1103512763743715396) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 14026940553) (lf 3219847) (lf 8191210143922015158310) (lf 14026940553)) (node (lf 26941055131685) (lf 1008889887871205400) (lf 26941055131685) (lf 26941055131685)) (node (lf 581641) (lf 1026926276613275712) (lf 581641) (lf 581641)) (node (lf 1908841) (lf 7674638242969750470664) (lf 1908841) (lf 1908841))) (node (node (lf 2214797333) (lf 98965106901044) (lf 8191291221909447508030) (lf 2214797333)) (node (lf 12148170899) (lf 94565516886060) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 119854284357718) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 7305631306099873546252) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1204359) (lf 3162391) (lf 828753600967917590) (lf 1204359)) (node (lf 10625756950164884619280) (lf 9060728918) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 855787295844221082) (lf 8264979114614571089974) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245001371) (lf 1103478675661520916) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 13758472325) (lf 3342663) (lf 7674638256163890004000) (lf 13758472325)) (node (lf 11745419427) (lf 7084387477402337886232) (lf 11745419427) (lf 11745419427)) (node (lf 5033746499) (lf 954865383100809274) (lf 5033746499) (lf 5033746499)) (node (lf 1892579) (lf 5534689829625983565832) (lf 1892579) (lf 1892579))) (node (node (lf 12013723795) (lf 837753097467133963) (lf 7453340383171314171946) (lf 12013723795)) (node (lf 846771849111306380) (lf 9150395803058917769260) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12175256455500754599946) (lf 1035940071327055948) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040878283) (lf 7305793433487435923464) (lf 16040878283) (lf 16040878283))) (node (node (lf 828746454143238280) (lf 981884780365135883) (lf 8781650087062056714310) (lf 828746454143238280)) (node (lf 9002857885867424759972) (lf 9150620983040286703660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 8456634454) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 8560054939110678544396) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 7674737329858134196246) (lf 2483134469)) (node (lf 123708011454617) (lf 1117015861950873696) (lf 123708011454617) (lf 123708011454617)) (node (lf 69823350956091) (lf 8412634131997808754742) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810637) (lf 134702523777060) (lf 1810637) (lf 1810637))) (node (node (lf 1187979) (lf 3440987) (lf 7674728328156437577760) (lf 1187979)) (node (lf 15637880999) (lf 7822338305145354944536) (lf 15637880999) (lf 15637880999)) (node (lf 6778691653) (lf 1035930177333149754) (lf 6778691653) (lf 6778691653)) (node (lf 1099004218327990436) (lf 7010438362724686807048) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 12147957909) (lf 810742494416699403) (lf 882809992917844030) (lf 12147957909)) (node (lf 16040468655) (lf 8412553061706957799468) (lf 16040468655) (lf 16040468655)) (node (lf 121509793849541) (lf 9150621000632472748108) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826572574823) (lf 5534689831825006821388) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 120409073868947) (lf 102263910432826) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091751) (lf 837768494254080052) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 1026943867859796064) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315284664) (lf 8560181039900245147660) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1105927) (lf 3178801) (lf 7674638252865355120666) (lf 1105927)) (node (lf 15235113123) (lf 8456634379) (lf 15235113123) (lf 15235113123)) (node (lf 864796144299262110) (lf 100064014549046) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123160269373646) (lf 1103489672657010736) (lf 123160269373646) (lf 123160269373646))) (node (node (lf 1140957193) (lf 3309935) (lf 936849888569327652) (lf 1140957193)) (node (lf 1044936280432230536) (lf 981868287690981400) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 6912925767) (lf 981890277923536960) (lf 6912925767) (lf 6912925767)) (node (lf 131407277777063) (lf 7674566185375712411656) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 84023517546408279781031942) (lf 1026915279751708683) (lf 1044943977549987910) (lf 84023517546408279781031942)) (node (lf 11216124835161333678096) (lf 8412634126500250615852) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6375989323) (lf 1008922872280514644) (lf 6375989323) (lf 6375989323)) (node (lf 7584161841) (lf 6272568601973985820684) (lf 7584161841) (lf 7584161841))) (node (node (lf 12684796045) (lf 105562176995392) (lf 12684796045) (lf 12684796045)) (node (lf 12416639157) (lf 8265096207105371308084) (lf 12416639157) (lf 12416639157)) (node (lf 6510272597) (lf 1117019159881777254) (lf 6510272597) (lf 6510272597)) (node (lf 17249018049) (lf 7010483405318030360596) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 155659) (lf 3260685) (lf 7305793440084505690132) (lf 155659)) (node (lf 12819112095) (lf 116555749425163) (lf 12819112095) (lf 12819112095)) (node (lf 1531963) (lf 1026919678603984948) (lf 1531963) (lf 1531963)) (node (lf 12691900407449786155032) (lf 1103463281961631756) (lf 12691900407449786155032) (lf 12691900407449786155032))) (node (node (lf 1269899) (lf 3522875) (lf 8560226083593100328986) (lf 1269899)) (node (lf 15369412773) (lf 810731503327019032) (lf 15369412773) (lf 15369412773)) (node (lf 141300197695665) (lf 8486367067296275890234) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564941984) (lf 1103509465611436106) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 7674638256168252833928) (lf 3408255) (lf 7674737338654227218470) (lf 7674638256168252833928)) (node (lf 3020251173) (lf 1026904286380720152) (lf 3020251173) (lf 3020251173)) (node (lf 5436383241) (lf 1116998268758130752) (lf 5436383241) (lf 5436383241)) (node (lf 66528037642343) (lf 882806691161735176) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 84122774184073) (lf 1008905279020367879) (lf 7674737355146901635140) (lf 84122774184073)) (node (lf 12550824099) (lf 8412697176895033917484) (lf 12550824099) (lf 12550824099)) (node (lf 7583965261) (lf 1035951066443415638) (lf 7583965261) (lf 7583965261)) (node (lf 1108019663920054450) (lf 7453223273088327909388) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 1335435) (lf 3293463) (lf 7305703369191469744150) (lf 1335435)) (node (lf 12953329823) (lf 1008926169741606923) (lf 12953329823) (lf 12953329823)) (node (lf 12953559227) (lf 9150422830154240180278) (lf 12953559227) (lf 12953559227)) (node (lf 999920078253801626) (lf 1103490770289606676) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 139275) (lf 3244363) (lf 882806692772347936) (lf 139275)) (node (lf 15503581351) (lf 8264979098121896673304) (lf 15503581351) (lf 15503581351)) (node (lf 14161584323) (lf 1026922976333447226) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 6493920521460625080328) (lf 1859747) (lf 1859747))) (node (node (lf 7748434236364146507923) (lf 954846689523597323) (lf 909828291610361904) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 7527091331768779194412) (lf 3288719399) (lf 3288719399)) (node (lf 14698520779) (lf 8265123241897275113548) (lf 14698520779) (lf 14698520779)) (node (lf 15973761226) (lf 8560172030501967134728) (lf 15973761226) (lf 15973761226))) (node (node (lf 50031738740763) (lf 100063074762763) (lf 8781695136252470034526) (lf 50031738740763)) (node (lf 9002857885867424645268) (lf 6863008549512073887796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839151123) (lf 1008926170815397978) (lf 5839151123) (lf 5839151123)) (node (lf 16712130791) (lf 7305703363693911605260) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 6272613645666841002010) (lf 4630814725)) (node (lf 2617548835) (lf 125351842578443) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705591) (lf 8043735279319965663286) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701915) (lf 1103496268921569316) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1695889) (lf 3318163) (lf 8560226086891635212320) (lf 1695889)) (node (lf 15637815461) (lf 8412634115505134338072) (lf 15637815461) (lf 15637815461)) (node (lf 125908377247941) (lf 918839882871832640) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 8191029983444245594120) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 117110136316053) (lf 864785695515344940) (lf 999903583229689918) (lf 117110136316053)) (node (lf 12819226791) (lf 837764097147093036) (lf 12819226791) (lf 12819226791)) (node (lf 121510062301325) (lf 981901273039814740) (lf 121510062301325) (lf 121510062301325)) (node (lf 13503521126143398363182) (lf 6124985642184786214924) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12684894363) (lf 954868683179196480) (lf 12684894363) (lf 12684894363)) (node (lf 135802102669463) (lf 8265006135112823734324) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098995421161226388) (lf 9150621011627589025888) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105565) (lf 8560199054298754662412) (lf 2105565) (lf 2105565)))) (node (node (node (lf 581639) (lf 3309873) (lf 891813891624452122) (lf 581639)) (node (lf 29140078338053) (lf 7084324427007554584600) (lf 29140078338053) (lf 29140078338053)) (node (lf 35738356162593) (lf 8412724203990356328502) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269275294) (lf 134702926594110) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 2214731785) (lf 3391859) (lf 8560181053094384680996) (lf 2214731785)) (node (lf 10994466657705893576714) (lf 83570400608280) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1035941177349128326) (lf 105561572687936) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526567) (lf 7231862342004387381256) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 711652314142883974) (lf 94565516541963) (lf 1044949475108126800) (lf 711652314142883974)) (node (lf 12953460909) (lf 918828890439909420) (lf 12953460909) (lf 12953460909)) (node (lf 7449862223) (lf 1026937270790029396) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 8191029985643268849676) (lf 974931) (lf 974931))) (node (node (lf 990895282853200012) (lf 981896874993221643) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 106115288719513) (lf 981883680853770292) (lf 106115288719513) (lf 106115288719513)) (node (lf 794711) (lf 1103464381204840456) (lf 794711) (lf 794711)) (node (lf 3195139) (lf 828753600833699860) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548899) (lf 3211535) (lf 6272586621870053474326) (lf 548899)) (node (lf 14966579355) (lf 123151745466379) (lf 14966579355) (lf 14966579355)) (node (lf 1414164371814563866) (lf 9150620987438333214772) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275482) (lf 134702523580428) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 9887652990688889487364) (lf 3408193) (lf 7305649331493499338784) (lf 9887652990688889487364)) (node (lf 125906229436549) (lf 819738700836945944) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933595545776) (lf 8043699252721969889338) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859683) (lf 5460866824533992112136) (lf 1859683) (lf 1859683))) (node (node (lf 5570207763) (lf 3539327) (lf 8781650069469870669862) (lf 5570207763)) (node (lf 103915728511147) (lf 83571340345368) (lf 103915728511147) (lf 103915728511147)) (node (lf 860241) (lf 8043735291414593568844) (lf 860241) (lf 860241)) (node (lf 7584161893) (lf 999900281473581064) (lf 7584161893) (lf 7584161893))) (node (node (lf 101715094462601) (lf 98963563118603) (lf 8560199085085080240196) (lf 101715094462601)) (node (lf 29140480991253) (lf 8412724198492798189612) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085573325) (lf 1035953265466703958) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007221) (lf 7010510422517748121612) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1597603) (lf 3244315) (lf 936849887629803542) (lf 1597603)) (node (lf 123708011454623) (lf 119854284357639) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953559221) (lf 8265006136212335362102) (lf 12953559221) (lf 12953559221)) (node (lf 14832853205) (lf 1103490770423824406) (lf 14832853205) (lf 14832853205))) (node (node (lf 253963) (lf 3342673) (lf 999900283084193824) (lf 253963)) (node (lf 11879637157) (lf 7822284261949826400280) (lf 11879637157) (lf 11879637157)) (node (lf 15235342531) (lf 981886980865081402) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 7305577260705321746440) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10182981044251920580612) (lf 1008889888475185176) (lf 8560145030894435418160) (lf 10182981044251920580612)) (node (lf 4228243499) (lf 8412535047308448284716) (lf 4228243499) (lf 4228243499)) (node (lf 8043708269824413548682) (lf 8412724216084984234060) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857051963562) (lf 8560181037701221892104) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 85232590957989897410068490) (lf 918836583665713163) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 65424633159703) (lf 8486322028001467220020) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916691) (lf 9150612001129799385178) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 1044936278015803404) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 6272640667264605274138) (lf 13221568645)) (node (lf 11208532131) (lf 125352782102539) (lf 11208532131) (lf 11208532131)) (node (lf 106115691405471) (lf 954863184077553718) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825364451415) (lf 1103496269055787046) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1302663) (lf 3391845) (lf 7305658340891777351716) (lf 1302663)) (node (lf 12416589961) (lf 954846689658306584) (lf 12416589961) (lf 12416589961)) (node (lf 1026937276964839618) (lf 918839885556187200) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 108203214782563847118798918) (lf 7305604282303086018568) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 117110136283269) (lf 954857684640038919) (lf 909834889216999492) (lf 117110136283269)) (node (lf 35737416622125) (lf 8043645201829859950636) (lf 35737416622125) (lf 35737416622125)) (node (lf 990904631520952460) (lf 116555749441620) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911055) (lf 7010429357724455305228) (lf 16040911055) (lf 16040911055))) (node (node (lf 14832328853) (lf 105562445103168) (lf 14832328853) (lf 14832328853)) (node (lf 135802505322647) (lf 864790092957876276) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376054855) (lf 1117015861346893920) (lf 6376054855) (lf 6376054855)) (node (lf 1810621) (lf 5903633724897170210836) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1630343) (lf 3473717) (lf 1044936278955327514) (lf 1630343)) (node (lf 10773348923200854310916) (lf 8264916047727113371672) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691421881) (lf 1026920778115612726) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510338081) (lf 134704134553680) (lf 6510338081) (lf 6510338081))) (node (node (lf 5436088337) (lf 3252619) (lf 882806693175001126) (lf 5436088337)) (node (lf 11611234467) (lf 8412697165899917639704) (lf 11611234467) (lf 11611234467)) (node (lf 5436399685) (lf 8412724209487914467392) (lf 5436399685) (lf 5436399685)) (node (lf 131407143297191) (lf 7305658325498614562824) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1253401) (lf 1116987274916986924) (lf 1071984267011932264) (lf 1253401)) (node (lf 864788446912544912) (lf 8412670155297269645356) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966989007) (lf 9150621005030519259220) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 6272586616372495335436) (lf 679987) (lf 679987))) (node (node (lf 2214846491) (lf 1035940071326973963) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297241) (lf 98963563397172) (lf 136901614297241) (lf 136901614297241)) (node (lf 712729) (lf 1103473177297993736) (lf 712729) (lf 712729)) (node (lf 3318163) (lf 7453250299084138692628) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 7305631311597431685142) (lf 1204357)) (node (lf 1318945) (lf 7516897287) (lf 1318945) (lf 1318945)) (node (lf 105016045559963) (lf 7527109351664846848054) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350219) (lf 1103509461450686476) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 11611021453) (lf 3211591) (lf 828755800662294560) (lf 11611021453)) (node (lf 10846928735012479320070) (lf 8486322012608304431128) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9445602263833815416992) (lf 9150503897146556252218) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504023779) (lf 828739306377019400) (lf 15504023779) (lf 15504023779))) (node (node (lf 10403094675) (lf 126452897726475) (lf 909828291207708714) (lf 10403094675)) (node (lf 97318390243469) (lf 8043591158634331406380) (lf 97318390243469) (lf 97318390243469)) (node (lf 12101532530699875680264) (lf 9150539935839179931724) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 15638257893) (lf 7305766411889671651336) (lf 15638257893) (lf 15638257893))) (node (node (lf 101715631349897) (lf 918834384642424843) (lf 8560199086184591867974) (lf 101715631349897)) (node (lf 101716973740197) (lf 1026915280557473836) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912791199888) (lf 126451354222678) (lf 114912791199888) (lf 114912791199888)) (node (lf 8121147479) (lf 7010528436916257636364) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1409359877) (lf 3178785) (lf 8191210135125922136086) (lf 1409359877)) (node (lf 12953329809) (lf 1026943867054456843) (lf 12953329809) (lf 12953329809)) (node (lf 1548469) (lf 9150449851752004452406) (lf 1548469) (lf 1548469)) (node (lf 15101305037) (lf 134702523744288) (lf 15101305037) (lf 15101305037))) (node (node (lf 385055) (lf 3424599) (lf 7674701306558673305632) (lf 385055)) (node (lf 12416589991) (lf 8412580072309605793816) (lf 12416589991) (lf 12416589991)) (node (lf 1613893) (lf 1026922977138868282) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 5903633718300100444168) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 12147925139) (lf 83570400100363) (lf 8560181059691454447664) (lf 12147925139)) (node (lf 7449600047) (lf 7084387488397454164012) (lf 7449600047) (lf 7449600047)) (node (lf 5167996941) (lf 1026932872743518284) (lf 5167996941) (lf 5167996941)) (node (lf 827469) (lf 8191291192222633558024) (lf 827469) (lf 827469))) (node (node (lf 12550627475) (lf 981886982677020730) (lf 12550627475) (lf 12550627475)) (node (lf 11437512780695877238806) (lf 7822257255745224917044) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1744981) (lf 1117012562409291866) (lf 1744981) (lf 1744981)) (node (lf 136905775456441) (lf 8560145011103226118156) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 11074183301) (lf 3244331) (lf 7453250302382673575962) (lf 11074183301)) (node (lf 11476983971) (lf 136347495825415) (lf 11476983971) (lf 11476983971)) (node (lf 105015911309471) (lf 1008906378532274230) (lf 105015911309471) (lf 105015911309471)) (node (lf 105784551419033653416149022) (lf 1103489672254357546) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1695903) (lf 3539303) (lf 7010555471708161441828) (lf 1695903)) (node (lf 828759099600830600) (lf 8486457120597125791768) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412670172895966150788) (lf 8486457142587358347328) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407277777123) (lf 828750301493461000) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 84022336846697872777953286) (lf 94563771711499) (lf 1071964475802632260) (lf 84022336846697872777953286)) (node (lf 62126769446929) (lf 864785694911365164) (lf 62126769446929) (lf 62126769446929)) (node (lf 5436465223) (lf 8486484175180238897236) (lf 5436465223) (lf 5436465223)) (node (lf 7584210993) (lf 7674512144379207122956) (lf 7584210993) (lf 7584210993))) (node (node (lf 12684894357) (lf 1035933474257109003) (lf 12684894357) (lf 12684894357)) (node (lf 9076626847213796245654) (lf 918833287546896436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641470487) (lf 125352782200932) (lf 52232641470487) (lf 52232641470487)) (node (lf 1720444884563640382) (lf 8559964871516177481748) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 10268844169) (lf 3408183) (lf 8191210137324945391642) (lf 10268844169)) (node (lf 15369281699) (lf 9150359763266782461976) (lf 15369281699) (lf 15369281699)) (node (lf 106115691389089) (lf 1035927978309894198) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025212113) (lf 1103509464806129726) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 11879456909) (lf 3449251) (lf 999900283486847014) (lf 11879456909)) (node (lf 12550791339) (lf 8412724187497681911832) (lf 12550791339) (lf 12550791339)) (node (lf 663623) (lf 1008911878103760960) (lf 663623) (lf 663623)) (node (lf 8781695141208057757862) (lf 8781397851398063046664) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 18143619768329) (lf 837768490630152203) (lf 7674737351848366751806) (lf 18143619768329)) (node (lf 3959873587) (lf 981879282807259180) (lf 3959873587) (lf 3959873587)) (node (lf 16040714443) (lf 1117009264277127252) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 7674539165976971395084) (lf 2007251) (lf 2007251))) (node (node (lf 2080595991) (lf 112158642372619) (lf 2080595991) (lf 2080595991)) (node (lf 12416622745) (lf 981883682330198068) (lf 12416622745) (lf 12416622745)) (node (lf 6510256153) (lf 1103486371437723656) (lf 6510256153) (lf 6510256153)) (node (lf 3178761) (lf 936849887495585812) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3178765) (lf 8191210134026410508308) (lf 155653)) (node (lf 6375858207) (lf 1035944469373550603) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184537) (lf 9150593965840568942644) (lf 136902151184537) (lf 136902151184537)) (node (lf 794649) (lf 1103503963624030216) (lf 794649) (lf 794649))) (node (node (lf 352267) (lf 3391803) (lf 7674755346455666966554) (lf 352267)) (node (lf 11611185285) (lf 8264952076524132401176) (lf 11611185285) (lf 11611185285)) (node (lf 106115557171361) (lf 864793388808405050) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345375905) (lf 1103496271203270726) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 11879587985) (lf 3416479) (lf 8560145025396877279270) (lf 11879587985)) (node (lf 26941055131661) (lf 8486529178191163850776) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047012361) (lf 1035933474928508992) (lf 7047012361) (lf 7047012361)) (node (lf 62129454243941) (lf 8191147077034557440008) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1677893641) (lf 98961818288139) (lf 8560226103384309628990) (lf 1677893641)) (node (lf 12550856883) (lf 1116987273641639980) (lf 12550856883) (lf 12550856883)) (node (lf 6510223439) (lf 1117012562409111638) (lf 6510223439) (lf 6510223439)) (node (lf 1859795) (lf 7453205258689818394636) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1335431) (lf 3211543) (lf 7305658333195195957270) (lf 1335431)) (node (lf 87046201075363972919787536) (lf 8456421387) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 855787295844155546) (lf 8412553067204515938358) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 120410684874907) (lf 134702523645972) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 112711552835717) (lf 3457353) (lf 8560081971703559094304) (lf 112711552835717)) (node (lf 12282290339) (lf 7527109335172172431384) (lf 12282290339) (lf 12282290339)) (node (lf 5570617411) (lf 9150539925943575281722) (lf 5570617411) (lf 5570617411)) (node (lf 15504007363) (lf 5903624711100845686792) (lf 15504007363) (lf 15504007363))) (node (node (lf 14161207443) (lf 864774700399067160) (lf 8191210146121038413866) (lf 14161207443)) (node (lf 846773498580074636) (lf 810742499382820908) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13893214411) (lf 112157702930508) (lf 13893214411) (lf 13893214411)) (node (lf 16040878251) (lf 7453367386077380771848) (lf 16040878251) (lf 16040878251))) (node (node (lf 828750302635278472) (lf 1008906378532012043) (lf 8560226109981379395658) (lf 828750302635278472)) (node (lf 9002857885867424759956) (lf 1116987273641852972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107603027) (lf 136347898544214) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 8781415867995595816972) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 4630618117) (lf 3195173) (lf 8191246163922941165590) (lf 4630618117)) (node (lf 123708011454609) (lf 123153758814219) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738356211759) (lf 918834387058524214) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826911) (lf 1103486373316771876) (lf 1826911) (lf 1826911))) (node (node (lf 1187975) (lf 3490139) (lf 7453376406470775062560) (lf 1187975)) (node (lf 15637733513) (lf 918817892639277080) (lf 15637733513) (lf 15637733513)) (node (lf 117111747289283) (lf 1116994970223247418) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099005867796758692) (lf 7231799291609604079624) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 14295441557) (lf 819749699241558060) (lf 891817192172601406) (lf 14295441557)) (node (lf 11745452199) (lf 8486340038001930223660) (lf 11745452199) (lf 11745452199)) (node (lf 112713566560397) (lf 1117004865827897420) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574767) (lf 5682263784414951669772) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 8043618172539877081226) (lf 102263037575179) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015777091735) (lf 837768495193604148) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510330671253) (lf 9150612004428334268512) (lf 121510330671253) (lf 121510330671253)) (node (lf 1121531563521933496) (lf 8781541968785162420236) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 73735) (lf 3211569) (lf 8191147086930162090010) (lf 73735)) (node (lf 8338730055520019054755) (lf 6641602569237720039448) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 864796144030826654) (lf 8265123229802647207990) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708908190) (lf 1103490772168654896) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 2214731789) (lf 3342703) (lf 1044936279626416164) (lf 2214731789)) (node (lf 1044936280432214152) (lf 1008889885857857560) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 56630687883331) (lf 1026926274868330560) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805324288199) (lf 8191075019440519381000) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 100615582834835) (lf 1026915282369413164) (lf 1071965575314260038) (lf 100615582834835)) (node (lf 11879702701) (lf 8486421102795223040044) (lf 11879702701) (lf 11879702701)) (node (lf 7449731147) (lf 9150593983432754987092) (lf 7449731147) (lf 7449731147)) (node (lf 7583965233) (lf 7010438364923710062604) (lf 7583965233) (lf 7583965233))) (node (node (lf 846764701211852940) (lf 105561572507659) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 101717107974297) (lf 8412670159695316156468) (lf 101717107974297) (lf 101717107974297)) (node (lf 712789) (lf 136347898544240) (lf 712789) (lf 712789)) (node (lf 17248821441) (lf 7305631310497920057364) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 286731) (lf 3293453) (lf 7674737328758622568468) (lf 286731)) (node (lf 14966595743) (lf 116556688949259) (lf 14966595743) (lf 14966595743)) (node (lf 34638576050203) (lf 9150611980239078457396) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 1103472078054785036) (lf 1794139) (lf 1794139))) (node (node (lf 1400971) (lf 3326271) (lf 8781587012478017601562) (lf 1400971)) (node (lf 15369281669) (lf 6863008534118911098904) (lf 15369281669) (lf 15369281669)) (node (lf 141300197695649) (lf 864793390553235514) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445746397716005126304) (lf 1103509466014089296) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1204243) (lf 3441023) (lf 8191246172719034187814) (lf 1204243)) (node (lf 26941055082509) (lf 1035911484695953432) (lf 26941055082509) (lf 26941055082509)) (node (lf 860229) (lf 105561572900928) (lf 860229) (lf 860229)) (node (lf 7584161895) (lf 891813890416492552) (lf 7584161895) (lf 7584161895))) (node (node (lf 101715094462613) (lf 1026919677798285323) (lf 8191246189211708604484) (lf 101715094462613)) (node (lf 12550824083) (lf 8486484153190006341676) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192781) (lf 123152819290198) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040053) (lf 8781388846397831544844) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1597579) (lf 3326231) (lf 855785094336987158) (lf 1597579)) (node (lf 15100813471) (lf 1026940568519524363) (lf 15100813471) (lf 15100813471)) (node (lf 12685107381) (lf 7527136373262611120182) (lf 12685107381) (lf 12685107381)) (node (lf 990912328639266970) (lf 1103509461987557396) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 253969) (lf 3342667) (lf 891813892027105312) (lf 253969)) (node (lf 15503646887) (lf 8412553050711841521688) (lf 15503646887) (lf 15503646887)) (node (lf 15235326147) (lf 102262098280506) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 828743704423596040) (lf 1876069) (lf 1876069))) (node (node (lf 1220629) (lf 83571944112152) (lf 936849889374634032) (lf 1220629)) (node (lf 4228259887) (lf 7822239236948668891180) (lf 4228259887) (lf 4228259887)) (node (lf 13893198019) (lf 8412697194487219961932) (lf 13893198019) (lf 13893198019)) (node (lf 15973761194) (lf 7453376393276635529224) (lf 15973761194) (lf 15973761194))) (node (node (lf 50031738707987) (lf 100064887177270) (lf 50031738707987) (lf 50031738707987)) (node (lf 1499191) (lf 7084369478396991160372) (lf 1499191) (lf 1499191)) (node (lf 6107586627) (lf 9150593986731289870426) (lf 6107586627) (lf 6107586627)) (node (lf 16712130743) (lf 891813890684928012) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 9463472261) (lf 3211559) (lf 7453205266386399789082) (lf 9463472261)) (node (lf 2885984291) (lf 1117018059967332359) (lf 2885984291) (lf 2885984291)) (node (lf 96114251522628260181950494) (lf 8265096208204882935862) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701911) (lf 1103509463061299236) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1302667) (lf 3342687) (lf 8781587015776552484896) (lf 1302667)) (node (lf 12416491657) (lf 8486421091800106762264) (lf 12416491657) (lf 12416491657)) (node (lf 117111747289221) (lf 8412634137495366893632) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 8559964864919107715080) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12147925125) (lf 864785690750451723) (lf 1044939579503476798) (lf 12147925125)) (node (lf 16040452263) (lf 7527136367765052981292) (lf 16040452263) (lf 16040452263)) (node (lf 121509793800333) (lf 1008922871206690900) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503584177088541343790) (lf 6272559594774731063308) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 14832378011) (lf 954868679756480523) (lf 14832378011) (lf 14832378011)) (node (lf 105015642841239) (lf 8412580087702768582708) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002017000365523092) (lf 1035951068054077536) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105533) (lf 8781559983183671934988) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1122439) (lf 3375413) (lf 909828290133966874) (lf 1122439)) (node (lf 55528894341157) (lf 7822194189957278826520) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926223028272) (lf 8486511180285328752694) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610177917086) (lf 134703329247300) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 3288473609) (lf 3424627) (lf 828755801064947750) (lf 3288473609)) (node (lf 10994520702000933650442) (lf 1116976278525362200) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 126457193447558) (lf 8265123235300205346880) (lf 126457193447558) (lf 126457193447558)) (node (lf 127008828350631) (lf 7305649318299359805448) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 819738705199775878) (lf 94567329038380) (lf 1071971072872398928) (lf 819738705199775878)) (node (lf 11879686289) (lf 954857684774584364) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929465414) (lf 9150611997831264501844) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974899) (lf 8781325796003048243212) (lf 974899) (lf 974899))) (node (node (lf 990895282450497676) (lf 1008918473160097803) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 136902151184567) (lf 1008905279020646452) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967255) (lf 1103466580228128776) (lf 8120967255) (lf 8120967255)) (node (lf 3227907) (lf 7010510426915794632724) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 7305604289999667413014) (lf 77978150488493595035746308)) (node (lf 12819095703) (lf 125351037157387) (lf 12819095703) (lf 12819095703)) (node (lf 1414162721943142426) (lf 1035926878798266420) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224209946) (lf 1103489670241091596) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 9887797105876965343236) (lf 3440961) (lf 828753601639006240) (lf 9887797105876965343236)) (node (lf 8412526040113556504708) (lf 8043600154838469885976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545760) (lf 8265060181606887161914) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6913040483) (lf 5534653800828964536328) (lf 6913040483) (lf 6913040483))) (node (node (lf 1812127763) (lf 105562176487435) (lf 828759099868315690) (lf 1812127763)) (node (lf 97318390292621) (lf 7527082324569524437036) (lf 97318390292621) (lf 97318390292621)) (node (lf 663561) (lf 8265096220299510841420) (lf 663561) (lf 663561)) (node (lf 8121032805) (lf 1044936277747367944) (lf 8121032805) (lf 8121032805))) (node (node (lf 88520954912905) (lf 98964502642699) (lf 8191291225207982391364) (lf 88520954912905)) (node (lf 169328347856932) (lf 1008900882047959084) (lf 169328347856932) (lf 169328347856932)) (node (lf 123709085556881) (lf 125351842578518) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 7305658327697637818380) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7158066364012550996100) (lf 3277083) (lf 999900282413105174) (lf 7158066364012550996100)) (node (lf 10805780625) (lf 119854284357643) (lf 10805780625) (lf 10805780625)) (node (lf 12953559213) (lf 8412580088802280210486) (lf 12953559213) (lf 12953559213)) (node (lf 14832853197) (lf 1103509462121775126) (lf 14832853197) (lf 14832853197))) (node (node (lf 385035) (lf 3391829) (lf 1044936279357980704) (lf 385035)) (node (lf 12416508069) (lf 864774697110732824) (lf 12416508069) (lf 12416508069)) (node (lf 14161633475) (lf 8412724206189379584058) (lf 14161633475) (lf 14161633475)) (node (lf 13134550210374361710628) (lf 7674512142180183867400) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 10268876947) (lf 1035911486239457304) (lf 7305793455477668479024) (lf 10268876947)) (node (lf 7449468971) (lf 819749697698054188) (lf 7449468971) (lf 7449468971)) (node (lf 1679437) (lf 1008918474234003532) (lf 1679437) (lf 1679437)) (node (lf 925797) (lf 8781541966586139164680) (lf 925797) (lf 925797))) (node (node (lf 10671579283) (lf 954865381221548043) (lf 10671579283) (lf 10671579283)) (node (lf 11437260579116744491030) (lf 819754095744565300) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14698569923) (lf 1026940570264436826) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161192) (lf 7305766414088694906892) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 828753601236353050) (lf 10000375941)) (node (lf 11476967587) (lf 126451354222603) (lf 11476967587) (lf 11476967587)) (node (lf 106115691372719) (lf 9150539923744552026166) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364451407) (lf 1103509463195516966) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1433735) (lf 3359079) (lf 828755800930730020) (lf 1433735)) (node (lf 15637881009) (lf 8043735262827291246616) (lf 15637881009) (lf 15637881009)) (node (lf 954875284410613892) (lf 954868679890862144) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108203214782563847118798886) (lf 7453178234893030866952) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7822230218758660702340) (lf 954857688062918700) (lf 936856486981271620) (lf 7822230218758660702340)) (node (lf 62126769446959) (lf 8412580083304722071596) (lf 62126769446959) (lf 62126769446959)) (node (lf 990906280989720716) (lf 1117009263874195540) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16040911023) (lf 7231790286609372577804) (lf 16040911023) (lf 16040911023))) (node (node (lf 12684845197) (lf 981890277923356683) (lf 12684845197) (lf 12684845197)) (node (lf 7010591510958326464662) (lf 7822338320538517733428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7986733143) (lf 1035953266137808996) (lf 7986733143) (lf 7986733143)) (node (lf 140753864720572) (lf 828744804740546580) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 1122313) (lf 3506485) (lf 1071957876719599642) (lf 1122313)) (node (lf 88255274414894044026257412) (lf 8412490000317058220056) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691421873) (lf 9150611981338590085174) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332689952801) (lf 134705074077790) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 5436219409) (lf 3375481) (lf 891813892429758502) (lf 5436219409)) (node (lf 12550774955) (lf 8486484142194890063896) (lf 12550774955) (lf 12550774955)) (node (lf 581701) (lf 8486511185782886891584) (lf 581701) (lf 581701)) (node (lf 135805189808295) (lf 7674593206973476683784) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 18143619768341) (lf 94567060717612) (lf 7305793463174249873470) (lf 18143619768341)) (node (lf 1466419) (lf 954857686519414828) (lf 1466419) (lf 1466419)) (node (lf 16040730831) (lf 1035944470984310868) (lf 16040730831) (lf 16040730831)) (node (lf 1666396739890462770) (lf 828747003226963980) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214846487) (lf 112157702848519) (lf 2214846487) (lf 2214846487)) (node (lf 12953526453) (lf 98964502921268) (lf 12953526453) (lf 12953526453)) (node (lf 8120885273) (lf 1103475376321282056) (lf 8120885273) (lf 8120885273)) (node (lf 3449251) (lf 7305703368091958116372) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 8191075027137100775446) (lf 1335429)) (node (lf 53330676293657) (lf 9060614230) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015911276715) (lf 7822257256844736544822) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733373595) (lf 1103469879568367636) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 13758505101) (lf 3227975) (lf 7305676353091263610912) (lf 13758505101)) (node (lf 10847144907794593103878) (lf 819738702581776408) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1597507) (lf 918836587021303866) (lf 1597507) (lf 1597507)) (node (lf 1876195) (lf 7231754255613330292744) (lf 1876195) (lf 1876195))) (node (node (lf 12013707411) (lf 774702707851493400) (lf 936849888971980842) (lf 12013707411)) (node (lf 846773498580123812) (lf 8264952087519248678956) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1663051) (lf 981896874993303628) (lf 1663051) (lf 1663051)) (node (lf 16712016103) (lf 7674701293364533772296) (lf 16712016103) (lf 16712016103))) (node (node (lf 6789122479188201341064) (lf 954863182198259723) (lf 8191291226307494019142) (lf 6789122479188201341064)) (node (lf 101716973740181) (lf 9150611975841031946284) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008921229322190992) (lf 1117019159478976598) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147447) (lf 7305676342096147333132) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483101701) (lf 3211553) (lf 8560145016600784257046) (lf 2483101701)) (node (lf 15100813457) (lf 1035951066443415563) (lf 15100813457) (lf 15100813457)) (node (lf 1548461) (lf 7822338321638029361206) (lf 1548461) (lf 1548461)) (node (lf 1843421) (lf 1103509462792863776) (lf 1843421) (lf 1843421))) (node (node (lf 647199) (lf 3178841) (lf 8191210140623480274976) (lf 647199)) (node (lf 11879637129) (lf 8486367048604578218008) (lf 11879637129) (lf 11879637129)) (node (lf 5704818755) (lf 9150611983537613340730) (lf 5704818755) (lf 5704818755)) (node (lf 1099005867797004484) (lf 6051207670890045292552) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 14295408787) (lf 1116976279532273688) (lf 8191291214212866113584) (lf 14295408787)) (node (lf 11879702699) (lf 7527109346167288709164) (lf 11879702699) (lf 11879702699)) (node (lf 44535388872717) (lf 9150611993433217990732) (lf 44535388872717) (lf 44535388872717)) (node (lf 827437) (lf 8560226073697495678984) (lf 827437) (lf 827437))) (node (node (lf 14698111123) (lf 1026922976333217803) (lf 14698111123) (lf 14698111123)) (node (lf 11437512784544503480342) (lf 8264979113515059462196) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5704933397) (lf 119855224062042) (lf 5704933397) (lf 5704933397)) (node (lf 141303956185273) (lf 7453376395475658784780) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 13221666949) (lf 3260715) (lf 7674611231267590848538) (lf 13221666949)) (node (lf 12013854883) (lf 136348502524016) (lf 12013854883) (lf 12013854883)) (node (lf 7084410014100092207262) (lf 1026920777310191670) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 105785658223678075989245982) (lf 1103490771766001706) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 1695919) (lf 3162479) (lf 7305703376888051138596) (lf 1695919)) (node (lf 1044936280432230564) (lf 954846691403137048) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1026937276964839556) (lf 954868681635692608) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 128108608643271) (lf 7010483398720960593928) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 84023517438318590189256710) (lf 981879282806915083) (lf 909835988728627270) (lf 84023517438318590189256710)) (node (lf 11215908654132681342992) (lf 7822338316140471222316) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376005711) (lf 981901274516242516) (lf 6376005711) (lf 6376005711)) (node (lf 62129856913489) (lf 8191020978444014092300) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14832378005) (lf 105562176880704) (lf 14832378005) (lf 14832378005)) (node (lf 9076653869361651826838) (lf 9150503893848021368884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 1117018060370149476) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884563509310) (lf 7453178241490100633620) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 684626317392527492) (lf 3424567) (lf 7305793443383040573466) (lf 684626317392527492)) (node (lf 99517413499043) (lf 774702707247513624) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115691323553) (lf 100064014762038) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345490641) (lf 1103490773510832196) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 14026940557) (lf 3473785) (lf 1044936279760633894) (lf 14026940557)) (node (lf 12550758563) (lf 8486511163792654336024) (lf 12550758563) (lf 12550758563)) (node (lf 7047094343) (lf 8486529200181396406336) (lf 7047094343) (lf 7047094343)) (node (lf 9076843046387410583718) (lf 7305676339897124077576) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2214797335) (lf 864790088797028363) (lf 8191246185913173721150) (lf 2214797335)) (node (lf 12282405043) (lf 1008900880974135340) (lf 12282405043) (lf 12282405043)) (node (lf 14966972615) (lf 1008926169741606998) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 8191048000041778364428) (lf 2007219) (lf 2007219))) (node (node (lf 4228112411) (lf 116557292945492) (lf 4228112411) (lf 4228112411)) (node (lf 16711622837) (lf 981883683269722164) (lf 16711622837) (lf 16711622837)) (node (lf 991317) (lf 1103489669972656136) (lf 991317) (lf 991317)) (node (lf 3211529) (lf 999900282278887444) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 286725) (lf 3195149) (lf 8560145015501272629268) (lf 286725)) (node (lf 10805829787) (lf 116555749425159) (lf 10805829787) (lf 10805829787)) (node (lf 16711622809) (lf 1008905281033994292) (lf 16711622809) (lf 16711622809)) (node (lf 8120967193) (lf 1103509461182251016) (lf 8120967193) (lf 8120967193))) (node (node (lf 614411) (lf 3440955) (lf 8191264180520473935898) (lf 614411)) (node (lf 15369347237) (lf 8412526029114077249560) (lf 15369347237) (lf 15369347237)) (node (lf 106115557105825) (lf 8265006138411358617658) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214564942032) (lf 1103503967784779846) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 14027071633) (lf 3359103) (lf 8781505954281794551846) (lf 14027071633)) (node (lf 3288703019) (lf 1026904285441196056) (lf 3288703019) (lf 3288703019)) (node (lf 663621) (lf 9150620994035402981440) (lf 663621) (lf 663621)) (node (lf 66527500755045) (lf 8560081958509419560968) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214797321) (lf 981883680853491723) (lf 8560289153779092930622) (lf 2214797321)) (node (lf 12282388643) (lf 94566456410156) (lf 12282388643) (lf 12282388643)) (node (lf 7583965263) (lf 119855223881814) (lf 7583965263) (lf 7583965263)) (node (lf 1859763) (lf 6272631652368769122316) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1597575) (lf 3227927) (lf 8191102048734865047574) (lf 1597575)) (node (lf 10625756967207516176400) (lf 9329164374) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 846779546229620890) (lf 8486340043499488362550) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253867210) (lf 1103486372243030036) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 13758734477) (lf 3490121) (lf 8781442900588476366880) (lf 13758734477)) (node (lf 15503515811) (lf 7822257240352062128152) (lf 15503515811) (lf 15503515811)) (node (lf 13356277955) (lf 954865384040333370) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 6051198663690790535176) (lf 15504007331) (lf 15504007331))) (node (node (lf 12013756563) (lf 864774695634010123) (lf 882806693846089776) (lf 12013756563)) (node (lf 1433647) (lf 6863008545114027376684) (lf 1433647) (lf 1433647)) (node (lf 120410282221763) (lf 1117004865827684428) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040681643) (lf 7674728314962298044424) (lf 16040681643) (lf 16040681643))) (node (node (lf 828750302635262088) (lf 1026920777309929483) (lf 8560289163674697580624) (lf 828750302635262088)) (node (lf 9002839869819446395028) (lf 94566456623148) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933443) (lf 8412724223781565628506) (lf 5704933443) (lf 5704933443)) (node (lf 7986798647) (lf 828759097855049740) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 8560181045397803286550) (lf 2483200005)) (node (lf 8265006124671624741008) (lf 1035953265466703883) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738356211743) (lf 918834387998048310) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690034775) (lf 1103489671851704356) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1302673) (lf 3211615) (lf 7674737335355692335136) (lf 1302673)) (node (lf 12416589989) (lf 8043699234030272217112) (lf 12416589989) (lf 12416589989)) (node (lf 125907840311491) (lf 102263038017594) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 7305586267904576503816) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190661) (lf 819749693805658123) (lf 909831590682116158) (lf 99516071190661)) (node (lf 12819226795) (lf 837764096207568940) (lf 12819226795) (lf 12819226795)) (node (lf 121510062301381) (lf 112158642667596) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438291535) (lf 5903624713299868942348) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805797013) (lf 918839882200645643) (lf 10805797013) (lf 10805797013)) (node (lf 135802505339063) (lf 7822284277342989189172) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653364932) (lf 1026943868799320160) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153058410180968632) (lf 7674755338759085572108) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 188423) (lf 3244337) (lf 855785094605422618) (lf 188423)) (node (lf 1351717) (lf 6715389545532692463640) (lf 1351717) (lf 1351717)) (node (lf 860289795624386718) (lf 8412697182392592056374) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123160269373598) (lf 1103496269726875696) (lf 123160269373598) (lf 123160269373598))) (node (node (lf 3288473613) (lf 3482023) (lf 8560145024297365651492) (lf 3288473613)) (node (lf 1400875) (lf 1026904284635775000) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768159698950) (lf 105560633163840) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608413863) (lf 8560009900915381501960) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 100615985504407) (lf 1035922479140667403) (lf 936859785516154954) (lf 100615985504407)) (node (lf 106114751783085) (lf 918828889500385324) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989319) (lf 1008922873220038740) (lf 6375989319) (lf 6375989319)) (node (lf 62129454063665) (lf 7305586270103599759372) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 990879889287708812) (lf 954875276826345483) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 136901614297269) (lf 954862084565925940) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120885333) (lf 1103458883646619656) (lf 8120885333) (lf 8120885333)) (node (lf 141303889002688) (lf 8560009907512451268628) (lf 141303889002688) (lf 141303889002688))))) (node (node (node (node (lf 548875) (lf 3326221) (lf 8191246162823429537812) (lf 548875)) (node (lf 10671579287) (lf 119852807929867) (lf 10671579287) (lf 10671579287)) (node (lf 1414164371814629418) (lf 1026919679543509044) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909905947) (lf 1103475376589717516) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 1663115) (lf 3350935) (lf 8781650062872800903194) (lf 1663115)) (node (lf 99517413499013) (lf 7084369463003828371480) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197630113) (lf 9150449853951027707962) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214564843680) (lf 1103512764549021776) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1543675923) (lf 3473791) (lf 8560181054193896308774) (lf 1543675923)) (node (lf 3288703013) (lf 1035911485635477528) (lf 3288703013) (lf 3288703013)) (node (lf 565257) (lf 1116998269160849472) (lf 565257) (lf 565257)) (node (lf 8121032807) (lf 909828288926007304) (lf 8121032807) (lf 8121032807))) (node (node (lf 88520954929289) (lf 1026919680415924276) (lf 8560181070686570725444) (lf 88520954929289)) (node (lf 6863008549520194945170) (lf 981879284283686956) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7584096337) (lf 1117015860944044118) (lf 7584096337) (lf 7584096337)) (node (lf 2007269) (lf 6272640659568023879692) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1335443) (lf 3162395) (lf 882806692101259286) (lf 1335443)) (node (lf 106113677910169) (lf 1026940571136852058) (lf 106113677910169) (lf 106113677910169)) (node (lf 12685107373) (lf 7822284278442500816950) (lf 12685107373) (lf 12685107373)) (node (lf 999919527894007962) (lf 1103478675795738646) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 385041) (lf 3490127) (lf 909828290536620064) (lf 385041)) (node (lf 127005875298467) (lf 837753101091291160) (lf 127005875298467) (lf 127005875298467)) (node (lf 13624729795) (lf 102263037804602) (lf 13624729795) (lf 13624729795)) (node (lf 6778806309) (lf 7010429355525432049672) (lf 6778806309) (lf 6778806309))) (node (node (lf 46732801122323) (lf 981868287690473479) (lf 1044936280431722544) (lf 46732801122323)) (node (lf 7449485359) (lf 819749695953223724) (lf 7449485359) (lf 7449485359)) (node (lf 14698537163) (lf 981896876469731404) (lf 14698537163) (lf 14698537163)) (node (lf 15973564586) (lf 7674737322161552801800) (lf 15973564586) (lf 15973564586))) (node (node (lf 10404224882845061103626) (lf 100064014286859) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 30239992635415) (lf 7527091336166825705524) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698586323) (lf 1008926171754922074) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 909828289194442764) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000343173) (lf 3227943) (lf 7674566195271317061658) (lf 10000343173)) (node (lf 2886000675) (lf 1117018059967332363) (lf 2886000675) (lf 2886000675)) (node (lf 106115691405495) (lf 8412670160794827784246) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825498701855) (lf 134702523793446) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1433739) (lf 3490145) (lf 8781695102167609573408) (lf 1433739)) (node (lf 15637880997) (lf 918817894384107544) (lf 15637880997) (lf 15637880997)) (node (lf 125907840311429) (lf 918839884616663104) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808365607) (lf 828747002958528520) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 14295408773) (lf 918828887084204043) (lf 1071961177267748926) (lf 14295408773)) (node (lf 16040583343) (lf 7822284272944942678060) (lf 16040583343) (lf 16040583343)) (node (lf 990906280989769924) (lf 1026937269984608340) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 110621361578709332299202606) (lf 6493920523659648335884) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10403094669) (lf 105562176667712) (lf 10403094669) (lf 10403094669)) (node (lf 100617327796375) (lf 864790092018352180) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653250196) (lf 1117015860944175200) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007261) (lf 8191291194421656813580) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1237127) (lf 3391797) (lf 936849887898239002) (lf 1237127)) (node (lf 55528894275589) (lf 774702704563159064) (lf 55528894275589) (lf 55528894275589)) (node (lf 175926223028256) (lf 1008906379606097974) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843297) (lf 134703463465030) (lf 1843297) (lf 1843297))) (node (node (lf 5435957257) (lf 3473779) (lf 828759099599880230) (lf 5435957257)) (node (lf 11745468587) (lf 83571340132376) (lf 11745468587) (lf 11745468587)) (node (lf 126457663250566) (lf 8412697187890150195264) (lf 126457663250566) (lf 126457663250566)) (node (lf 135805726941383) (lf 828753600028393480) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 819742003801809030) (lf 1116987274648551468) (lf 1044957171689521246) (lf 819742003801809030)) (node (lf 106114751766673) (lf 8043735273822407524396) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448523) (lf 1026937271729553492) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 5903651734897633214476) (lf 811091) (lf 811091))) (node (node (lf 990895282853150860) (lf 1026932871938015243) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12416639129) (lf 1026919677798563892) (lf 12416639129) (lf 12416639129)) (node (lf 6510272537) (lf 1103469878763061256) (lf 6510272537) (lf 6510272537)) (node (lf 3260675) (lf 7305658332095684329492) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1106053) (lf 3260687) (lf 828750302432985110) (lf 1106053)) (node (lf 14966579351) (lf 125353654517846) (lf 14966579351) (lf 14966579351)) (node (lf 11584834533905444192282) (lf 1116991671688364084) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1558295504352788506) (lf 1103490769752735756) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 81000834017446539126980612) (lf 3522881) (lf 7010510433512864399392) (lf 81000834017446539126980612)) (node (lf 1368103) (lf 8264961083723387158552) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595480224) (lf 8412634134196832010298) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6778806339) (lf 6051162634893771505672) (lf 6778806339) (lf 6778806339))) (node (node (lf 5570224147) (lf 112159246352395) (lf 7010555475006696325162) (lf 5570224147)) (node (lf 103915460059301) (lf 7822230229749414133804) (lf 103915460059301) (lf 103915460059301)) (node (lf 7047094281) (lf 8412670172889455689804) (lf 7047094281) (lf 7047094281)) (node (lf 8121098345) (lf 1071957875511640072) (lf 8121098345) (lf 8121098345))) (node (node (lf 101715631349909) (lf 837769590141796363) (lf 8560226106682844512324) (lf 101715631349909)) (node (lf 169328347856916) (lf 9150593961442522431532) (lf 169328347856916) (lf 169328347856916)) (node (lf 123159329751244) (lf 1117018059967332438) (lf 123159329751244) (lf 123159329751244)) (node (lf 8523817079) (lf 8191102043237306908684) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1089541) (lf 3293467) (lf 1044936278686892054) (lf 1089541)) (node (lf 12953329817) (lf 119856096477274) (lf 12953329817) (lf 12953329817)) (node (lf 1581245) (lf 8486367065097252634678) (lf 1581245) (lf 1581245)) (node (lf 1810651) (lf 1103472079396962336) (lf 1810651) (lf 1810651))) (node (node (lf 647179) (lf 3424597) (lf 7305766425083811184672) (lf 647179)) (node (lf 11208532105) (lf 8043645190834743672856) (lf 11208532105) (lf 11208532105)) (node (lf 15235375299) (lf 1008908578629353530) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425541) (lf 8191020976244990836744) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 99516071190675) (lf 1035911484024225803) (lf 7674737344151785357360) (lf 99516071190675)) (node (lf 4228243495) (lf 9150404810258172526636) (lf 4228243495) (lf 4228243495)) (node (lf 44535388921869) (lf 9150593979034708475980) (lf 44535388921869) (lf 44535388921869)) (node (lf 925773) (lf 7674755336560062316552) (lf 925773) (lf 925773))) (node (node (lf 12550660251) (lf 102260353220619) (lf 12550660251) (lf 12550660251)) (node (lf 11437512784544503578662) (lf 819754096684089396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569875) (lf 1035947768579670106) (lf 14698569875) (lf 14698569875)) (node (lf 141303956300009) (lf 7453340366678639755276) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 11074117765) (lf 3162411) (lf 828755800259641370) (lf 11074117765)) (node (lf 12013838499) (lf 1117019159478976523) (lf 12013838499) (lf 12013838499)) (node (lf 106115691372703) (lf 954863185017077814) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825364418639) (lf 1103478677137915946) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1695879) (lf 3424615) (lf 7010528450110397169700) (lf 1695879)) (node (lf 15637815433) (lf 8265096191712208519192) (lf 15637815433) (lf 15637815433)) (node (lf 1026932878448541828) (lf 8265096213702441074752) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214755541699262988326) (lf 7674539163777948139528) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1237015) (lf 954857684640038923) (lf 999906881764573252) (lf 1237015)) (node (lf 35737416605713) (lf 864785693971841068) (lf 35737416605713) (lf 35737416605713)) (node (lf 1695823) (lf 116556688965716) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 7305577262904345001996) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14832328845) (lf 1008911876090232843) (lf 14832328845) (lf 14832328845)) (node (lf 9076653869361651925158) (lf 8043699249423435006004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376054807) (lf 9150621013826612281444) (lf 6376054807) (lf 6376054807)) (node (lf 69826438225983) (lf 7010438369321756573716) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 9739988966106397196292) (lf 3522869) (lf 7453340374375221149722) (lf 9739988966106397196292)) (node (lf 11611185315) (lf 8486276976612030644248) (lf 11611185315) (lf 11611185315)) (node (lf 106115691421857) (lf 1026920779055136822) (lf 106115691421857) (lf 106115691421857)) (node (lf 6510223393) (lf 134705745166440) (lf 6510223393) (lf 6510223393))) (node (node (lf 9731940489) (lf 3408249) (lf 909828290939273254) (lf 9731940489)) (node (lf 102816082649251) (lf 981868289167409176) (lf 102816082649251) (lf 102816082649251)) (node (lf 7047012421) (lf 1008911877164236864) (lf 7047012421) (lf 7047012421)) (node (lf 9076870068535266394310) (lf 8191102041038283653128) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13745439023113) (lf 94566456066059) (lf 7674728344649111994430) (lf 13745439023113)) (node (lf 3691421747) (lf 9150539918246993887276) (lf 3691421747) (lf 3691421747)) (node (lf 13893198023) (lf 1117009263874408532) (lf 13893198023) (lf 13893198023)) (node (lf 2023669) (lf 7010456379322219577356) (lf 2023669) (lf 2023669))) (node (node (lf 4228128799) (lf 112157702848523) (lf 4228128799) (lf 4228128799)) (node (lf 106115288703129) (lf 8265123228703135580212) (lf 106115288703129) (lf 106115288703129)) (node (lf 794709) (lf 1103478674856214536) (lf 794709) (lf 794709)) (node (lf 3547567) (lf 882806691967041556) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 8560009908611962896406) (lf 1597573)) (node (lf 53330676293649) (lf 7516897291) (lf 53330676293649) (lf 53330676293649)) (node (lf 105015911211163) (lf 837769592020877366) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066955) (lf 1103472078591655956) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 112711552868493) (lf 3260743) (lf 8191120068630932701216) (lf 112711552868493)) (node (lf 10847144912193109417990) (lf 9150404799263056248856) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4765294659) (lf 954865381355978810) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 7305541231908302716936) (lf 15369789635) (lf 15369789635))) (node (node (lf 14161191059) (lf 774702701744422923) (lf 999900283755282474) (lf 14161191059)) (node (lf 792728653582860428) (lf 8412526040109193527340) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12175202411205714526218) (lf 1008918473160179788) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16712016101) (lf 8191210127429340741640) (lf 16712016101) (lf 16712016101))) (node (node (lf 720660063086346376) (lf 100064618528822) (lf 8560226107782356140102) (lf 720660063086346376)) (node (lf 101716973625493) (lf 1026915281496997932) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329751184) (lf 126452293746774) (lf 123159329751184) (lf 123159329751184)) (node (lf 8523800679) (lf 7453250294686092181516) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 4630585349) (lf 3244321) (lf 7305793441184017317910) (lf 4630585349)) (node (lf 15101075617) (lf 123152819290119) (lf 15101075617) (lf 15101075617)) (node (lf 1564735) (lf 8043699250522946633782) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1103475378200330276) (lf 14832804045) (lf 14832804045))) (node (node (lf 647215) (lf 3359067) (lf 8560145022098342395936) (lf 647215)) (node (lf 15637815463) (lf 864774698855563288) (lf 15637815463) (lf 15637815463)) (node (lf 5704884293) (lf 1026922978078392378) (lf 5704884293) (lf 5704884293)) (node (lf 1099005867797004452) (lf 6493929528659879837704) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 117110136283283) (lf 83571944439832) (lf 8560226095687728234544) (lf 117110136283283)) (node (lf 11879702695) (lf 837764094462738476) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082885) (lf 1026932873683042380) (lf 114912724082885) (lf 114912724082885)) (node (lf 630829) (lf 8560289124092278980616) (lf 630829) (lf 630829))) (node (node (lf 14698373275) (lf 1035930175722176523) (lf 14698373275) (lf 14698373275)) (node (lf 105015777091763) (lf 8412553066105004310580) (lf 105015777091763) (lf 105015777091763)) (node (lf 5704818709) (lf 1117012562812010586) (lf 5704818709) (lf 5704818709)) (node (lf 1153058410315284712) (lf 7674737324360576057356) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 13221798021) (lf 3309867) (lf 8191120065332397817882) (lf 13221798021)) (node (lf 15235080355) (lf 136347495825419) (lf 15235080355) (lf 15235080355)) (node (lf 864796144299327662) (lf 100063075024950) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123710025195727) (lf 1103509463463952426) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 7600842271574581133446) (lf 3244399) (lf 882806693040783396) (lf 7600842271574581133446)) (node (lf 1044931881714614408) (lf 9150539907251877609496) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1630279) (lf 9150539929242110165056) (lf 1630279) (lf 1630279)) (node (lf 135805726957799) (lf 7231844327605877866504) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 84023517546404981246148614) (lf 981879286095626284) (lf 936857586492899398) (lf 84023517546404981246148614)) (node (lf 11216124835161333678124) (lf 8043699245025388494892) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7449747535) (lf 9150566961834990714964) (lf 7449747535) (lf 7449747535)) (node (lf 62129856913457) (lf 8559955859918876213260) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12684894349) (lf 105560632983563) (lf 12684894349) (lf 12684894349)) (node (lf 9076653868811560468630) (lf 918833288486420532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641372183) (lf 1117019159479058534) (lf 52232641372183) (lf 52232641372183)) (node (lf 1720444884026638398) (lf 7674539170375017906196) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1138699) (lf 3473719) (lf 7674728324857902694426) (lf 1138699)) (node (lf 125905692565667) (lf 7527082313574408159256) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197744817) (lf 1116992771602710582) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025113761) (lf 1103496271069052996) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10805715081) (lf 3539321) (lf 1071957877524906022) (lf 10805715081)) (node (lf 6862972516324592599178) (lf 1008889886931681304) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436399625) (lf 1026926275673751616) (lf 5436399625) (lf 5436399625)) (node (lf 9076870068535266164902) (lf 7231916385199915925512) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1677910025) (lf 918833285130780683) (lf 8560181067388035842110) (lf 1677910025)) (node (lf 12550840499) (lf 1026915279752052780) (lf 12550840499) (lf 12550840499)) (node (lf 16040714439) (lf 1026940568519524438) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 8781343810401557757964) (lf 2023651) (lf 2023651))) (node (node (lf 6375596059) (lf 116554004594699) (lf 6375596059) (lf 6375596059)) (node (lf 136901614280857) (lf 8412724202890844700724) (lf 136901614280857) (lf 136901614280857)) (node (lf 696345) (lf 1103490769484300296) (lf 696345) (lf 696345)) (node (lf 3227913) (lf 1044936278552674324) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 155655) (lf 3244301) (lf 8781505944386189901844) (lf 155655)) (node (lf 10805829783) (lf 116557293158484) (lf 10805829783) (lf 10805829783)) (node (lf 9150449853405433594008) (lf 8486529193584326639668) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 991257) (lf 1103512759717183496) (lf 991257) (lf 991257))) (node (node (lf 1155211) (lf 3506491) (lf 8191291202118238208026) (lf 1155211)) (node (lf 12148056197) (lf 8486313005409049673752) (lf 12148056197) (lf 12148056197)) (node (lf 106115288670369) (lf 8412580091001303466042) (lf 106115288670369) (lf 106115288670369)) (node (lf 1013431976714698912) (lf 1103509465343000646) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 14027202705) (lf 3383707) (lf 7305793449980110340134) (lf 14027202705)) (node (lf 24741897609229) (lf 9150611964845915668504) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047094341) (lf 1035933475868033088) (lf 7047094341) (lf 7047094341)) (node (lf 7047274597) (lf 855785093397463048) (lf 7047274597) (lf 7047274597))) (node (node (lf 88520954929301) (lf 981883684142137396) (lf 8781695118660283990078) (lf 88520954929301)) (node (lf 12282388627) (lf 8265123224305089069100) (lf 12282388627) (lf 12282388627)) (node (lf 6510223437) (lf 1026943867054456918) (lf 6510223437) (lf 6510223437)) (node (lf 1728691) (lf 7010501415318493364236) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1204363) (lf 3277079) (lf 828759098526138390) (lf 1204363)) (node (lf 10805829785) (lf 1008926169741606919) (lf 10805829785) (lf 10805829785)) (node (lf 855786745484361882) (lf 837769593765707830) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253867162) (lf 1103489670777962516) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 7527046280383705464964) (lf 3195211) (lf 855785095008075808) (lf 7527046280383705464964)) (node (lf 12282355879) (lf 837753099346460696) (lf 12282355879) (lf 12282355879)) (node (lf 13624713411) (lf 1008908577555529786) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 6124985639985762959368) (lf 1859779) (lf 1859779))) (node (node (lf 14161240211) (lf 954846692946640920) (lf 891813893100847152) (lf 14161240211)) (node (lf 3288719403) (lf 7084369473998944649260) (lf 3288719403) (lf 3288719403)) (node (lf 13758980291) (lf 112158642454604) (lf 13758980291) (lf 13758980291)) (node (lf 15235375275) (lf 8191237149027105013768) (lf 15235375275) (lf 15235375275))) (node (node (lf 1269787) (lf 1035927976698888203) (lf 8781650092559614853200) (lf 1269787)) (node (lf 9002857884217955877012) (lf 1116987274044571692) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107619411) (lf 8486511200076538052698) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 7010555458514021908492) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 8781541974282720559126) (lf 4630683653)) (node (lf 1335331) (lf 125351842578439) (lf 1335331) (lf 1335331)) (node (lf 69823350956087) (lf 954863182332723254) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034767) (lf 1103490771363348516) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1433745) (lf 3277151) (lf 8560181050895361425440) (lf 1433745)) (node (lf 11879620745) (lf 8265060162915189489688) (lf 11879620745) (lf 11879620745)) (node (lf 125908377182403) (lf 1116994970625966138) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616135) (lf 7674521149379438624776) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 117108257235077) (lf 837764092583575563) (lf 936853188446388286) (lf 117108257235077)) (node (lf 16040452267) (lf 9150422824656682041388) (lf 16040452267) (lf 16040452267)) (node (lf 114912724033677) (lf 1117004866230616140) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438291503) (lf 6051198665889813790732) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805797005) (lf 954868679756480519) (lf 10805797005) (lf 10805797005)) (node (lf 101717107859607) (lf 864790090273521716) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364884) (lf 1035951067114553440) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105589) (lf 8191264172823892541452) (lf 2105589) (lf 2105589)))) (node (node (node (lf 319495) (lf 3260721) (lf 882806692369694746) (lf 319495)) (node (lf 55528894275619) (lf 6862963498122637312024) (lf 55528894275619) (lf 55528894275619)) (node (lf 1581121) (lf 981884781841825846) (lf 1581121) (lf 1581121)) (node (lf 1008928926708908190) (lf 1103509463866605616) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 5435957261) (lf 3359091) (lf 7674737337554715590692) (lf 5435957261)) (node (lf 90067113590792198824411146) (lf 1035911484024733720) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113263053914246) (lf 1116998268757917760) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407143526599) (lf 6272631650169745866760) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 6715326495144419672198) (lf 94565516541959) (lf 999913478834339920) (lf 6715326495144419672198)) (node (lf 12953460911) (lf 9150503889449974857772) (lf 12953460911) (lf 12953460911)) (node (lf 7449731143) (lf 8486529211176512684116) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 7453160222693544607756) (lf 974947) (lf 974947))) (node (node (lf 990895282853200020) (lf 112155958018059) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12953526455) (lf 9150539922645040398388) (lf 12953526455) (lf 12953526455)) (node (lf 5839167513) (lf 1103463281693196296) (lf 5839167513) (lf 5839167513)) (node (lf 3162371) (lf 7010501419716539875348) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286739) (lf 3162383) (lf 8560181044298291658772) (lf 286739)) (node (lf 12819095707) (lf 123154362794070) (lf 12819095707) (lf 12819095707)) (node (lf 1414164371814629402) (lf 1035926877858742324) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909840411) (lf 1103478675124649996) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1155085) (lf 3375425) (lf 7010501426313609642016) (lf 1155085)) (node (lf 125905692565637) (lf 7822239225953552613400) (lf 125905692565637) (lf 125905692565637)) (node (lf 7121298999747529801888) (lf 7822338323837052616762) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1153045214430625952) (lf 1103512766159634536) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1812111379) (lf 3506559) (lf 8560289140584953397286) (lf 1812111379)) (node (lf 97318390292645) (lf 1116976278525575192) (lf 97318390292645) (lf 97318390292645)) (node (lf 7046995977) (lf 954875276960628812) (lf 7046995977) (lf 7046995977)) (node (lf 66528037642341) (lf 936849886690279432) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 101715631349911) (lf 1035926877187244043) (lf 7674755369545411149892) (lf 101715631349911)) (node (lf 1482805) (lf 9150566939844758159404) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461298487312) (lf 123153758814294) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007253) (lf 828753600296828940) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1597587) (lf 3195163) (lf 891813891356016662) (lf 1597587)) (node (lf 123705863954585) (lf 1035947767908483083) (lf 123705863954585) (lf 123705863954585)) (node (lf 1548475) (lf 864791189785149494) (lf 1548475) (lf 1548475)) (node (lf 15101305051) (lf 134702523662358) (lf 15101305051) (lf 15101305051))) (node (node (lf 647185) (lf 3178833) (lf 936849888300892192) (lf 647185)) (node (lf 8486322024707295297670) (lf 837753102030815256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161600707) (lf 8412697184591615311930) (lf 14161600707) (lf 14161600707)) (node (lf 7047258149) (lf 7231790284410349322248) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801155093) (lf 981868287690473483) (lf 7453340386469849055280) (lf 46732801155093)) (node (lf 3154468903) (lf 8043600165833586163756) (lf 3154468903) (lf 3154468903)) (node (lf 14698504387) (lf 9150566957436944203852) (lf 14698504387) (lf 14698504387)) (node (lf 15168258218) (lf 8191246156226359771144) (lf 15168258218) (lf 15168258218))) (node (node (lf 10404368998033136959498) (lf 864793387331960843) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 34638307581975) (lf 8264961099116549947444) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 1026940569324912730) (lf 14295916739) (lf 14295916739)) (node (lf 136356019617974) (lf 936849886958714892) (lf 136356019617974) (lf 136356019617974)))) (node (node (node (lf 11074084997) (lf 3260711) (lf 7453223280784909303834) (lf 11074084997)) (node (lf 3422871587) (lf 1117018061242564708) (lf 3422871587) (lf 3422871587)) (node (lf 106115691405487) (lf 8486457137089800208438) (lf 106115691405487) (lf 106115691405487)) (node (lf 52232909938767) (lf 1103489671985922086) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1695883) (lf 3514795) (lf 828753601907441700) (lf 1695883)) (node (lf 15637717129) (lf 9150503878454858579992) (lf 15637717129) (lf 15637717129)) (node (lf 125908377182341) (lf 9150503900445091135552) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 7231817306008113594376) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14295670933) (lf 918828891312324652) (lf 891820490707484740) (lf 14295670933)) (node (lf 1450033) (lf 864785692227010604) (lf 1450033) (lf 1450033)) (node (lf 990906280989769868) (lf 1035944469373567060) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13503584176538181550126) (lf 828743704692031500) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12684845205) (lf 105558888153099) (lf 12684845205) (lf 12684845205)) (node (lf 105015642742935) (lf 9150449850652492824628) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376054867) (lf 123153758945376) (lf 6376054867) (lf 6376054867)) (node (lf 2007229) (lf 8781650055176219508748) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1368199) (lf 3424565) (lf 999900282681540634) (lf 1368199)) (node (lf 10773132750418740527108) (lf 8043555118842196099096) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 175926222913568) (lf 1008906380545622070) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510338129) (lf 134703731900490) (lf 6510338129) (lf 6510338129))) (node (node (lf 3288604689) (lf 3506547) (lf 855785095410728998) (lf 3288604689)) (node (lf 102815948431523) (lf 8265123213309972791320) (lf 102815948431523) (lf 102815948431523)) (node (lf 1035941177349128326) (lf 981890279399964736) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941351) (lf 7231871349203642138632) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 819742003734659206) (lf 1116987273641295883) (lf 1071978769453793374) (lf 819742003734659206)) (node (lf 12953460881) (lf 8265096202707324796972) (lf 12953460881) (lf 12953460881)) (node (lf 14027448519) (lf 1035944470044786772) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 6051225687487578062860) (lf 811059) (lf 811059))) (node (node (lf 1302559) (lf 1026932874555457612) (lf 1302559) (lf 1302559)) (node (lf 16711622839) (lf 1035926877187522612) (lf 16711622839) (lf 16711622839)) (node (lf 991319) (lf 1103472077786349576) (lf 991319) (lf 991319)) (node (lf 3293443) (lf 7010528441314304147476) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3293455) (lf 7010483406417541988374) (lf 1138821)) (node (lf 14966841503) (lf 126450683002891) (lf 14966841503) (lf 14966841503)) (node (lf 105016045559979) (lf 98964503134260) (lf 105016045559979) (lf 105016045559979)) (node (lf 12765570287405265141786) (lf 1103496267310956556) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 9731940485) (lf 3547567) (lf 7305658338692754096160) (lf 9731940485)) (node (lf 56628540137507) (lf 8412535036313332006936) (lf 56628540137507) (lf 56628540137507)) (node (lf 9445602264933327044768) (lf 918836586081779770) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6913024067) (lf 6272523563778688778248) (lf 6913024067) (lf 6913024067))) (node (node (lf 10134659219) (lf 9060401163) (lf 891813892698193962) (lf 10134659219)) (node (lf 95119232770189) (lf 810742496698466348) (lf 95119232770189) (lf 95119232770189)) (node (lf 860169) (lf 954875278705459276) (lf 860169) (lf 860169)) (node (lf 136904835916005) (lf 7231979435594699227144) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 101715094446217) (lf 864791188308672523) (lf 8560289157077627813956) (lf 101715094446217)) (node (lf 169328347742228) (lf 1008900882987483180) (lf 169328347742228) (lf 169328347742228)) (node (lf 1008921229322190992) (lf 125352782102614) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147495) (lf 828755799320117260) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 872488965) (lf 3326235) (lf 7305766419586253045782) (lf 872488965)) (node (lf 15100813465) (lf 119855223881739) (lf 15100813465) (lf 15100813465)) (node (lf 12685058221) (lf 864791191529979958) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 1103478676466827296) (lf 15101305045) (lf 15101305045))) (node (node (lf 385031) (lf 3490133) (lf 7453340377673756033056) (lf 385031)) (node (lf 15637733541) (lf 8265006119719660945432) (lf 15637733541) (lf 15637733541)) (node (lf 8338874188302428700867) (lf 1008908579568877626) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 125909316706469) (lf 8559955857719852957704) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 117108257235091) (lf 83571944325144) (lf 8191246178216592326704) (lf 117108257235091)) (node (lf 7449468967) (lf 819749698637578284) (lf 7449468967) (lf 7449468967)) (node (lf 42336231399437) (lf 1008918475173527628) (lf 42336231399437) (lf 42336231399437)) (node (lf 925741) (lf 8560199052099731406856) (lf 925741) (lf 925741))) (node (node (lf 14698143899) (lf 981886979388424203) (lf 14698143899) (lf 14698143899)) (node (lf 11437512784544503578646) (lf 7084387492795500675124) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 981901281160872082) (lf 1035947769519194202) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 141303956299961) (lf 8191210129628363997196) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 13221601413) (lf 3195179) (lf 7010528444612839030810) (lf 13221601413)) (node (lf 15235063971) (lf 126452293746699) (lf 15235063971) (lf 15235063971)) (node (lf 105015911309487) (lf 981884780365398070) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364418591) (lf 134702523826218) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1433759) (lf 3457383) (lf 7453250307880231714852) (lf 1433759)) (node (lf 15637880969) (lf 8412670144302153367576) (lf 15637880969) (lf 15637880969)) (node (lf 1026937276495052932) (lf 8412670166292385923136) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214782563847118569510) (lf 8559982879317617229832) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 47832447000599) (lf 94567060389932) (lf 1044942878038360132) (lf 47832447000599)) (node (lf 62126769446957) (lf 9150449846254446313516) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465227) (lf 8412697198885266473044) (lf 5436465227) (lf 5436465227)) (node (lf 7584211049) (lf 7453151215494289850380) (lf 7584211049) (lf 7584211049))) (node (node (lf 10805747853) (lf 1026926274868150283) (lf 10805747853) (lf 10805747853)) (node (lf 9076653869361651925142) (lf 8412634130898297126964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839052823) (lf 1117018059967430756) (lf 5839052823) (lf 5839052823)) (node (lf 1720444884563640414) (lf 7305586274501646270484) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 10268778629) (lf 3359031) (lf 7674701303260138422298) (lf 10268778629)) (node (lf 12148056227) (lf 774702706307989528) (lf 12148056227) (lf 12148056227)) (node (lf 106115691389105) (lf 1035927977370370102) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457250336) (lf 134706147819630) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 10805715085) (lf 3424633) (lf 936849888703545382) (lf 10805715085)) (node (lf 11745452195) (lf 981868290106933272) (lf 11745452195) (lf 11745452195)) (node (lf 4765294601) (lf 9150593972437638709312) (lf 4765294601) (lf 4765294601)) (node (lf 9076870068535266394278) (lf 8560036922513145774088) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1677910037) (lf 819754091852234763) (lf 8560172060188781084734) (lf 1677910037)) (node (lf 3959857203) (lf 954857687458938924) (lf 3959857203) (lf 3959857203)) (node (lf 14966972619) (lf 116556689178708) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 7453178237092054122508) (lf 2007267) (lf 2007267))) (node (node (lf 6375612447) (lf 1117004865827602443) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184565) (lf 8412697181293080428596) (lf 136902151184565) (lf 136902151184565)) (node (lf 8120967253) (lf 134702523547656) (lf 8120967253) (lf 8120967253)) (node (lf 3383707) (lf 891813891221798932) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 3227925) (lf 7305649325995941199894) (lf 1138823)) (node (lf 10625612834976808763408) (lf 136348502523990) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 855787295844221098) (lf 8043618185729653817398) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245066907) (lf 1103475377126588436) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 11610988677) (lf 3293511) (lf 7305703374689027883040) (lf 11610988677)) (node (lf 88859811120685952352403462) (lf 819738703521300504) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5033730115) (lf 8412670162993851039802) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 7453115184498247565320) (lf 15369789603) (lf 15369789603))) (node (node (lf 10403111059) (lf 819738704125280280) (lf 1044936280029069354) (lf 10403111059)) (node (lf 846773498580123788) (lf 810742498443296812) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12175256455500821782538) (lf 1026932871938097228) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 136355080093924) (lf 8560145008904202862600) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 828750302635278484) (lf 100061329932299) (lf 8560289158177139441734) (lf 828750302635278484)) (node (lf 103915996881045) (lf 1035922479812231212) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734800) (lf 136347495825494) (lf 123159329734800) (lf 123159329734800)) (node (lf 8523800663) (lf 8191120057635816423436) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1409392645) (lf 3277089) (lf 7453376400973216923670) (lf 1409392645)) (node (lf 123705863905425) (lf 123152819290123) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738356244535) (lf 8265060179407863906358) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810645) (lf 1103478676735262756) (lf 1810645) (lf 1810645))) (node (node (lf 81605370723245044590002182) (lf 3391835) (lf 7305793446681575456800) (lf 81605370723245044590002182)) (node (lf 12416508041) (lf 864774699795087384) (lf 12416508041) (lf 12416508041)) (node (lf 6778626117) (lf 9150620990736868098106) (lf 6778626117) (lf 6778626117)) (node (lf 9003056068993060733092) (lf 828744803935240200) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10268876933) (lf 83571339624459) (lf 8560289146082511536176) (lf 10268876933)) (node (lf 12819243183) (lf 8264979109117012951084) (lf 12819243183) (lf 12819243183)) (node (lf 114912724082829) (lf 1035940071998275660) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 8781695088973470040072) (lf 1957999) (lf 1957999))) (node (node (lf 120409073901723) (lf 102262098051083) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107957911) (lf 8486340042399976734772) (lf 101717107957911) (lf 101717107957911)) (node (lf 1531270608053633044) (lf 8486529217773582450784) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9445854497302812360888) (lf 8191246158425383026700) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 7231862348606289805445) (lf 3326251) (lf 828759098794573850) (lf 7231862348606289805445)) (node (lf 12013887651) (lf 136348770959472) (lf 12013887651) (lf 12013887651)) (node (lf 864796144299327646) (lf 1116992771199778870) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025195679) (lf 134702523875376) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1187857) (lf 3285391) (lf 891813892295540772) (lf 1187857)) (node (lf 1044936279761125512) (lf 954846692342661144) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 6912860231) (lf 954868682575216704) (lf 6912860231) (lf 6912860231)) (node (lf 131407277777095) (lf 7305631303900850290696) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 84023517546408279848181766) (lf 1008900880973791243) (lf 999907981276201030) (lf 84023517546408279848181766)) (node (lf 11216124826914795126800) (lf 8265060173910305767468) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5302214727) (lf 8412724220483030745172) (lf 5302214727) (lf 5302214727)) (node (lf 62129856716849) (lf 8781316788803793485836) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14832377997) (lf 1116998269764829248) (lf 14832377997) (lf 14832377997)) (node (lf 106115288719541) (lf 954862082821095476) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038389123694614) (lf 126452293828710) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249018081) (lf 828750302298767380) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 106507) (lf 3522871) (lf 8560172040397571784730) (lf 106507)) (node (lf 125906229436579) (lf 7822230218754297856024) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197744801) (lf 7527136375461634375738) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345490593) (lf 1103509465208782916) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 11879456905) (lf 3187075) (lf 7305766428382346068006) (lf 11879456905)) (node (lf 1417261) (lf 9150593950447406153752) (lf 1417261) (lf 1417261)) (node (lf 860231) (lf 9150611986836148224064) (lf 860231) (lf 860231)) (node (lf 9076870067985174806694) (lf 7305703361494888349704) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 18143619751945) (lf 954862082686615563) (lf 8781541996272953114686) (lf 18143619751945)) (node (lf 12148170915) (lf 1035922479141011500) (lf 12148170915) (lf 12148170915)) (node (lf 16040845519) (lf 1035947767908483158) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 7010483400919983849484) (lf 2023635) (lf 2023635))) (node (node (lf 4228112407) (lf 981901273039798283) (lf 4228112407) (lf 4228112407)) (node (lf 12953526425) (lf 8486511179185817124916) (lf 12953526425) (lf 12953526425)) (node (lf 8120868889) (lf 1103492968507588616) (lf 8120868889) (lf 8120868889)) (node (lf 3260681) (lf 1071957876316946452) (lf 3260681) (lf 3260681)))))))
set_option maxRecDepth 524288 in
private def p38179 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a5a0f1c1e50fa2078a407c32b01de11a41ad458f90c6215a05fc0bf0ab619cc40788ff107222bc11183570b1d13be03884eea587082c3354833a58620ca993c1050b31125e3e487d10921123e24b87cb091d4c963258b7891572234455482d91fe20b295ec07f01ca0c2c020809090a3004c95e8850a64704340b98158a6430224108930aa63f00bc00c84d6a63b0464019531b840e037298cc16302514c5e02891cca4ab0c2c07292548537019c14d40bf81e6156c05f4815902a02fa98ac10f03594c4e2ea8c60a623019c1d79270a61f041c986c56f01b94c2e08393098ae20372946d28d01294c1e1b380dc843f11a410f530581064a8a981c82f11314c061f683d4a5ff14cc2cc52fda58a088a97dc4a10a4149c693880bea4af0cbc92b52f9830a088297bc10725e54bd644c88a79202229a979c08b0676037232dc7d50cb549ce05f927302b50f3e1e78464a5e301bc19e80dca5df0ebc93152ed875e4a8a975c0a50aa54ba601b80949033206405f444b8faa112a973c06302f2056a972c80f017d240e92c829a91d3240c4748772a58f05e496352e180c64b82971d2a710c94b8601d8074a5bf05e4074832924c54b763398a10a5b7018c928527f88d20d82931c06324fe23244288299001e0014931527f80c62004414927ea4e349c414e485d9192217296cc253063d228644688a0a51b4a3405f4811902202fa935c40b017e49ac0d652a9a552087a96bd2a7100d0b9e20582e6a5ab169c3228610a5a719146e252d1841e4b3e19f8460a59b020c17352cb888211aa964c9091107240c44152c780c603a40f9821f02b24b16412883ca587237c42d52c190ba232440552bf91ee224a95ec8c90fdd4aee3ca87b2a573242445fc903117d23de47c88f6902f205c05f48b3920622ca902c3770729215642a920506b5220623587f78fee220295bc79f0c961f6a95ac37707254ace1078464a5630de4224840e920b241c482924ca55f15cc06e52ad8afe199a950c377254149a617480bf24d2215a955c8ff10a92136478884ca55320f4953c8f10ff94a5e0339296a54b05e410f52a380ca02fc9398160a5430e4c915840ea53f241c440529d81b2119294dd2490f654a6642b886306bd47f602691fca52f00e403a524ba4961eca402c9011009494e929835ea507020c033824d25060ba494ac84b2527240442b5271a4e22132948c23d09314a3e0339282a51b203c47f8802a5170394185835ea513012c02681ea9027204c05f489b91e2226a943c8511192227a942c7f106bd4a0e126829aa50312842ee84e4a4ff01d40018158a4fb02441ad927b900a218e4808862a4f3023493bc56d01b949d693980be90d321a405f482591e22092939c82524e323c44094869902a1b6c0ac47f18fe221a2410c8ff1041494603a80bf24a21fe292fc8df1065212692f8848a4df07e40ac526d91fe2122417c901105d49ae417926992022042933c47b08c1499641c8220904f209c46f884ea4c7056403a92619042497e47f87f8a4bb20ec40ec9011039496e3f88850a4b3214405f87f1102d070e04481c2a4af093414c41c3823e070a92ac35b24a702fc430925191fe203a8dcc0c5018e119243fc0890385117e3ca91b888bb117c06b845c8feb1fd443f522ba456220212ec25b04ba1e2290bc4350c82485a927c09b0aa549363ca87daa43f487c440524b872a492647a886d920621b2922c79124891fce47b87f3112611aa923c34f08d549161bd83a2a487085c23080db0cd149060958394a47f1eac3c587e107d61f0291ec771072948ee8fa80328fef1fdc44752398f421f6a1fec42f02820ff291bc21b08d948d623683b72467223c43bc90710ed0ff63c5837d07fa0e8a918c233245f050c0f3486f90de11b43f98892a45b2414915c90710d548a61ba8394a44f18cc3e9522582ae0eda475c8eb0ee522d647c88b4a447049c0928788a443230c4678886917b241c45e521f920e23ca90ec7f310f60eda90dc8f910dd4866320809b047607a290bc239013607a290ac4350fa5484e1a282fc8b3f18cc294854c8b2b1654064859e8d771e3435d52118f42111c1da520f803200bc269520d84aa094c212431584a60c5417e51d9895a47623e2c7df0f89482e8ff8f3b09fe3cb2904c35f240f2124902c8ff10c1480e2168424a40310cc3e951ff8a2213e479844e780e2139a8fec06b01fa064c03d51fb913a1b6e46f882689d313a436d86e30f1147e6215837d074147de06780d5006547d612a82570f1147ce038857509cd47c603887bd0f5213ba8f7c57f01b947b631c854ea3d71f843e251e98f521f0a8f3c5570b1d19de3248676a3cb18e42a951e38f161f128f0c67d23bf15c42ce51dd82060dc28edc3410ea9476604685750a611a0634186810fa5475e33d86790fa5472e04684a7239547562b7866580e2129427446618cca036433051d38ade16728e8c20b0cfa15c433351cf80d615bc27451cd80d6040403d51cb8a7a15b429851c98ade139a13fc29104fe00ca8e3c641238b10ec3e951c38c821f4a8e0c25905f9234648188d0a37f18e43e951bd8de246b28ddc11d024e079a8dcc7b30fb223cc8dbc907120946d68da8d610bca362a8dac5eb0bee35428d9c5af0b6200ca8d8c76b072546be1bc843f081946b612c8343055d46ae2c4858d1a69) (ReplayFast.packedGroup 6 0x4fb648c807d085e4fdc2108425068a03749f3921903d227c404c93eca7ef0dcc1be93f6a80f10f42105403a80617dc50154058c6614a431254018c6a5002a01c1430c0a24d2a00c1bd0c4d4ffe34f8032a7fb18fc2e246138c92184a9fdc34508c14fe634d80a50f960bcc39783211ee2149c147827d037200ca9fbc395131d4fd60a685caa7e71a7c34e8032a7e316b431253ef8f1a1f4a9f6c73d12c94fae21687d2a7d34afc23653e7847608ac06e53e5829e0e9a9f1c1430b8d4f8639a852913e14f7e21e846ca7bb27c439a8a52a7b71ddc39453d985e61caa9ebc73714a54f5634d86bca7a70bcc20f53d186ee104a9e7c369092110561bc844908294ace2d18614913f0d1420e92b29137019c44f889b24b6204c005829aa79b18cc31548ad91ae22b29e5c20b020a4c228fdc0650bba23e48fd8160a79300fc03280e3012223b44108802a78f1a8439453c58c7607b2899c5010a1a44ca346c68d0f921a1a9bfc09126fe0882954c46903ea4aa29e1c1ff075e05629e0c4a526dd4a66180824b25314efe06d8598a77b082412253bb83ba1f4a94bc6a9252d4ee637386ed0f114ede31f87d2a76b12c42578788a4d7020c198926aa76710e41d053b1875e043492b882702b1121624684850fa54ebe2b784eea75b054c31f81e8a75717540ad53a984924b844248298a74f1df43df53a586f60e829d1c57b09dd4e8633e8244a73f4b5c049539d86820dc29cdc47708b54e6634d86baa71f1184231842f271d4c6e036931aa72f14cc049539581c200dc03a53938c7a1f4a9c8c40b066220b49559391001e0baa9c8c40b03f606b29c7c38308494e3622880dca7170cfc10b930aa713085c8f7527f84960ba493f8270a70f1d549c2c6a10e5d4e0e4468852a703045c0b75329842601b4994537f900a20ea9bed2df09ad4dee2bf933aa6f30ca4364875d0e9147be1a691eea6ef15ec27653758d361cba9b9c81f100d4dc635086faa6df15ec273530f860e4c3a973c81f104a4b9a97dc0ef007e4bea9b6c37708194dae29d8092a6d30eac22d53678c7a171a97dc30325f54d961c9886d112211aa9b1c67504414d860ad86db0fd94d7e2b78596a6bb03dc1ed535b818e03142305359843206729abc4a509a54d5601884d4a6a71ffc41f8220a58b19c42ea8221258a056a9a8c3290d921d74904d20905354d3e0ad882110354d1e0789346a69b17740b0534b827209dc01953498b7a04c29a3c67524cb233c9325345842e4a0a9a1c72f0d361aa414953418812116a99fd1f505254cf62be8664a6770d343aa4a738e6629ca99cc34d0afa037299bc03f01214a66193929905d14cd61a68460a6671ae426b53318812119c22d532fa54e01d2996c0fb0a8e029a991c4a509ad4c3e020824b25f7024496082e8a5d3020c180824b10a94b9e09885e302b54b9644a846ca5bf12ac2548788a51b01d4930926ea5070d34231528190ee21aa93fc84510b1482e07280410616482a93ec1050b2d49c6072832900820924185829910962014048525582f249ba1edc6810b390f4e1e9878107b502fe07980be90ab0c9c42a520b80fe49f28ffc07f24a947c603f928c9207019c481490780ce49c2274c07109d10b9e04182e692030cac93f48ff810a4bea32dc5690cb523e62b0928091e31e2c8f848ef8e02482a476c1f3264523ae038930e91cf07cc97348e583e64b7a471c07f25d12386197928291bf144c8ff407580c601d20d6c08103590a660338298812b01fc04a42e981060ba20d7c081035d06c604081b0812301fc048451d810a1472272c06909c90a7e033829e853b019c14e416180ca05820adc06502b50576032815c82bf01940af415980ca056228fc0850a3d024e03f809285d7020c1754521810a148246dc8f911d5235647c88d4917323e445c487b91f221ea3f5c8f10fd521164788844903f23c440f48cf91fe4b923f3c8ff0fcd225e47f88da912b225c44a4889912e222243ac89710e915ae467856a919b233c46648c3919e230a45bc8cf116d229646788a491af239446b48a391ca228a3f7c9070fdd234e48388d2911b223447148cb911a232a458c88d1161232646488e0908f232442348c791be231a41fc8df107d1fa648087e890872404421477391de1dca456c8ed0ee51fbe47387728ad722b42b540138fde004a3f6c7ed00251fae3f580128fd31fa400947e78fce004a954c0e900c64aa292bc06724ad49be089806524dd48c631f9230a62b07c498a52138116484a3e2c78b0f8947a63c591e8862b022c18a51eb8f1647aa8e4c07123914cae08091d2a3c304148f04531811a14c2053c087014d1af63c686bc874b1e441d243a78f220e9a8dec06f23790abe03782ae85fb022c17e51c1811647023dec78b0f79171e3c785c682cf01b40b3416d80da05b20b7c06d02dd01ee035807a82d701b40b5416980da05a2361c78d0d851afe3c686be8d831e3436045cd8f1e17322e4c78f0b9117163c785c48b971e3c2e543a38f220e8a1d4c79107510e863c883a08f7f1e2c3df47c38f161f0a3e0c78b0f8113ae03884ea89db01c427651f98f2247e28f9c4ad23e546b603791aca6530d34957485590aa0ba2954d2a900e94c560409314a52f1a9c01948af8a8e1662431c7e50fa51ff63fe88f110ca0d6c39b836090af0c1440741e581d6)) (q (ReplayFast.packedGroup 6 0x545c202817d12553bd60368a2101a60344037806b1dea40940be892b08060fc44e68463133a111c880551780d65454788951500e214048af551581aa0344334551382f63afa7efcfdf02f205fc7e94fdf9fbe05d480a5511853e209c0b051a9886a0912888c06d00d63b241d78f1c9ff73c4481981751ff5443e8d0910f22161b1c88851a1a352467c36491a0a3531b2c36791a8a2df457c367916eaa1f111c91c950d88d6542e44a8910a83f10eca0f55098c6a06f40f355078872470aa82c6350fa5540e038806d00d640bc785817921555406038806f29ff1a6437d54fd81aa030c2ce54fb8652240a91ac1f903f648d2a7cc7830f0e098aa7bc1250236079aa7ac42d084153ce12494f1866e0a6aa77c04b01ea01eaa76c01d004a00ac01891b30b9153ae2be84eea9d31d4435086f4879f0d241e752c18a8621762538530906b0cb4072881285cf187c43f41ad88160c0c17381ad0006003c96042e7906a497c42e880905ce001404854e7814e539621791c2a9c7183c0d8444b84060ce422552c1864e4b02a70c1f902260582a6fc0650402205a25ac4b50f11537606180c1094e016c0194187830e05a2a6dc62123b15366197829ea9af016c26a54d5824605baa69c88d0e9134fe69f873d173d53460828688a84310a4a1054cf88521f4aa66c70f257548063f19200a99716bc26a54c98f560fbc3e054c787c650aaa62c2092881295634d937514aa1ca2a61c5290aa1500e35e86bb00ba500aa60c7c90a46153aa5fc381027a0e9aa5ec43b014a0c7aa5dc44708d94e16046808b270952e63d494b78fc21efaa5ac281075152ce88f8fb1060644b2a58c08d01161df439754af88620e82a49c0cf018202340439492a953090424c48b7811a022c9ba80870056005ca544773916e1dcaa56c6410a9d27be39e89eea9571cfc3ec4963811a022c9ba494f92c6253aa54c4d70aa1258e046808b0e724dd44b154a3886a021c04494a2a94f112422f4fa7860e0c047d354a591ea21b495a50d99f0e0c0c86c54a38c7608f40f449ef811a022c39d89eea94302340448631293d48963d39224a75b021c013801701124eb40f1549f8b5a18aaa4ec4352937021c04583208db31b643c45499886e5262a4ac3b7292a1eca4f7d37513dd52661408320a92f487448554958fea23f24d3c791134d524e2ce854ea9231924308548f8f360de41ca9281076d523611a8492a917021c044863b046e07a2a44c7cb03d150662199418a90f1f4424c548580ae029aa41c25f04c21e22a40c43b281951fe33480c50b354bd62af84a109ca4bd4290547d80ce09243f3547b8ac6128436784e4a8f3044c9395477810a158446754758ce219d479c5473849209baa38c145075151be07c8313014d51b63ce87d8a8d7082406e546984160372a33c57d09d951962b78598a8c70cec187946184a60bf2a2fc04f00f5241648288f2a8bb510406e80890849516e21787d2a8b305f47a05457a5721842823c10501ee3d621ddd045208e1b2481143b387661dac1dd54558ebe4a62a29c0370a6a024a960c3032581514602c8152a583024496092cca89f1bc4157544d8fbe1f4aa25c209287551260fc81130359511e9978806a88b4e7c03a5443900a024a9cbc0e1006e19f49cb8596a693011c9a4544181160d1406e543f81d601d2a1ec10d02263d0aa1dc33f08c550e6092887ea86f0824231527380ca49caa1ac05d006550ce35187ad0f1102761b68433013a0c7a2c7c32706b6163c9665431864e092c18082e8a85f1d7c1b0542d841a047c0b749658aea259293ac1f324ea057aa15c37b08720e8aa14c20f083a0d1422d5427883a484aa12c0f9014d508e90d8892a84311341c1841ea83f190405281eca83b12649c5868e919b2334487541b8c761a22a0cc3690931505e0a083a2a82b0a041d054138fc21f4aa08c6370b89503e3c186baa7db0d1423153d78b5a171252ac347062928ee2bf8754942f03ec2cd4a038fc2100c3e04965895a13ba45ac8b514aa25943ef8a3b0bd2285a4b2c96527da18fc5014965a7ae259421d88b514aa1e2c3e944db814a0c8a268c4d1003a136aa06c0fb014d502602b85432807129c26953f98f7a1df435e53ed8bea18ec51d4a538c6216b42e34a4586fa109245aca53116a1ccc52253e18ca2185a9eec5ad0b95295e2208410945f13242e548b5916a28ec2f58a16916b22d49ee49f186ea111c1db49bd8f061af435d805d0952134a45ac8b50c7217ec50184c90b99269e21887d2931f10c41d1493589921b0245ac12b280628ec4d38a2f126a263c45a89bd28122466442921b240922d631d891900fa020403f8083085e22d4501878f0fa6294c39a87370e6627c44b293f9148922d652b87950102021495985a31182486c47b88b5072e1ecc2df82650e021abc25c86c3148924d60a78141140617fc49a49d985e6480a4d3c9a70b5a280c2f28a16934f500c51d862f0256269c31293e114a5269e3178a570f2a190c50b93ed12121f6c4d389bd088227643f192150f1e179450149a794ae190c3ca93ed1212269c3ed540b8d361ca24d3c43d0c5e295c21781bd08421dec1c187d3134e1f8c22389d8a7db197432f862f10da220ca0489bd037a4fb2a04ca570102020c20992b108220ddc4d3843d0882263c4ec83df08721f8c9fbc23d0925) (q (ReplayFast.packedGroup 6 0x142473d49438c8601c4036806b1dbe51d476285d5141d16161a7807100d60b4c46f858513b63cb22c2c4ff0a023cea240c5850a02120249ec0e9126f05e40f98912926709344814913a6a601d21cfc01500460e7c14944819d6a54b42c2891300e21204286851323123a0ca9c953492470cbc9474481aa5a3ad42c289430cfa244c06a80d300e201b403584810346540c49b892b0bde24ec3e087a90eaa24cc49e874122c512062c285172a5a3ad44a1867d0cf2244c0388923218e3a1c24087d312a654248be495380da01c482281f302f203a40379525221912060368071208a3a1c037910d01a6030c1d588e522721f4c2408e9692471614286952d1d6a250c33e8679122601c449190bf12a60b4c899495380e201b481e8e7b00de441c47283ab075e45cc4a984710fa5254e0388e7b01a60344a2d845a9247030c06a85990a6654b475a8585128619f433c89131e060b342a387d313c210d421d89532a7a17c449b892306ae246a4a9c025002a050c26b89c912a610142fd896c939327242fd871d13bd27264e48357140d277e52d835713bd3b8e075807100de43447c9803b0616511c4714e8585ca46ba4f0c07100da0b4c814909f1f52436c0be80e9006e4e7c9704943922601c4742850d0a26462c8cd953b2a6d244e03889130a02250c4ed867b226e145c169919e93b701c480482d30a2644d2489c50100e201bc4a18913221619ec77a4943a2be144c33d915c92270ca44a180eb0a2e05f4289891303fe4bba489c7df0fc6034c06880711226118c4ed890507da24ea4edc3ed1279250e038806d2086144c33d9040922745e433d917a8b0b54b475a807100da01ac771894311de3ba44f08ef51e5a3b1479885051e420b3477582491de61f8c3ef867f05a63b7c77f817b01e2552493a8469122616144ed527580d601c406980d124b33c641f684629de701ac03895391bfa54d2489c32903e601841d784690532244c92c49e19dd201c403588ef1dc6034c068806f00da13e42798ef31d8e3cec79285d72a8e1f8c3ef867f05a63b84780817b2a92278493a954b13bd278606980d100d62784aa5c46907da118c78d527581de01843ca92bb11e646dc3eb87db0ace11a44899274aa93248c49e893b08d2241648292baaa8f54e40358e012a6b54d43475539804a00542e1952b8c72134a774c07100d63b9e78584f91e1d250e75a952d1dc601c4036806b0cfa250c7858ebf1d373b640d1952e9287035406189430b313a56038806b12e73cc42798f289293213414d4943aa563ad4a968ee32a725514773867d0cf619e4038806d00d6250c7628edf1dd63c840bd80490a161f4c03580711e620b4c77f80ef00da3b140f981e1085e3a7474a937e928719f4036806b09e613fc7618edd1dd23ca40bd82d31dfa475c21d806b12860c2c0f08e9a928701ac48d83ff07da54244b989491286111c78b554580e201ac6fe84f31bf53b9e038806b059a3b9c702954389fe37f2773c2cd073a005401191d708764e641494e9788760dc274ac0d300d6008c17f82fd1dce3a541808e96aa733ad4781952d1dc6475c2179538aa831e6ca9fd29b245154e675a8f032a5a3b8c29e953923ad3b9e181830b1dcd54f650d89cd06ae255aa9cc0d1039e0354a9c85c1279a19aaa9cc0d3004a005401184d708760bf49ba4f03804a00543c7878d09ad3b8e06a80c300e201ac7888f2f1dc613e427f84f31e723cf479382cd2a7654e43e587e305a627342cc8a1b1e06151c1ab832312ad54ee01280150a8a170c269553980d6380ca9bc6892a6b07643e95533804200543c8878f02a554c60de83830841430685f84fd218154b6a958479148217bc50750e791ea21b49144ef580e201bc77a9108a01b144c87350098a26145c8ce4eb59d6a01c40358eb12012402e289900aa01301ac0388eb51d6240340368fd701aa030ca7e867d033a05f428690091256178c4938a532a5a22bc0f14eb58a023ad2a96c0d501a2030c010887f085e22bc9e2535981aa030c2cc4eb580d63ad49ac891f00d601b4750952d1d4654be0bd85d7125554b633e8eb389f23aca9acc06b1d6a01b4750952b26b23a8c27c85d71d6619f4507535980d601b49ac552b8cda5472a94c4f51e49549e34c86bcaa0f1e44a835525866a4bba37ec86d072d1be637e877d0df1548e28b850122c14cce012801526653f8e038806d203205d47f14a2f8c7a28baa90c7950fad547e2948728a4eb0ebc19a9274aa3b11e430085e9143d546e38f82d3059a1b1477e8ee92a330924a7d551788824932a3cc1f928f1542606980d108e2118a9b9c86d07254d960499373026144462179508a2031eac1f594b6a04b0dd49b24ef580e201bc03584f90a263bc2498c5f50bc6283a23cd51508f1247e48f85f10c06283a48fc9310bd224aa23cc479123e3b8c03680710a02410a48fd517080211e42eb8ee302fa545c77a83ef00e20344037910b01a6247c1d7846322f53bd620295169dc701c4036806b1d92175c7974479aa2e034c0688a0f1dea409423c89cd1dc624ac1f8846322222672771c0d1018601ac0b8821b048a3b8a23cc06d00d63b2420183eb125626740bd911108f23b8a812d517080201b45108a0f2a2e034c06889cd204a440449583f108c626742239038a2030344061806d02e2086c122901aa04b) (ReplayFast.packedGroup 6 0x344038806d127607cc0f881f5205e404c81b89fb08e2106423049fb927607cc036807103ee410c71891d729f924ee06a80c30b3a120c1ac817f01d200e449d89dfa65e20f249dc66d09060d640bf80e9044123b62ea892a890701c403583591e16120c47649318ce65472493c0e3012523b649385b9004a0054038806b0b7a3c8426985f500da3b140bb810d0c8224ec498806b00e23a740958edf03da038c4764931925608dc498493b804a0054269806f00e201ac778806d1d8a50242a38f2b1e5a021446f855705a63bfc19480f324e607cc0fc8edf038e3b42493c06b00e201b476281770256249c49d8e9d13be3b440e389fa93bf04ac493806b00e201b47628177021a07e40ad8823103a20bc49d8e9d0256035409881af008e3c849608f2b0c1e3cbc4ef89fb833a24aa4efc06b00e237f406a80d103be07743e9867f0cc524ee035807100da3b14086893b1da207e49a78ea4927700fc035807100da3b14086806f1de20344010887f0262206c40f8821100e4f0c0ad8f190156107404889df1df5249e52989fa89070d64035807100da3b14086806f1de23c2c0958a21124e3cb40bb88df0baa17bc2f185051e5e3c8474a893b0d1e296c2418f192786208c40e8e969d4b00fc0984e9780d601c40368ec5021a0774098803f1d39120e241806b00e2034c06881c91da21184035807100da3b140868dfd01860054204842d29ce3a7401f94490262207c4184a5b9d2a01c40358a5a927701b403587bb0cfe067449d4e95804a005431b952a94b737f43e948ed80d601c40368ec503e604340378ef101a603440308221107a20ec412882f11da4f0c1d58f1908e2116c2048419262a3b42493c35900d601c40368ec51442296c76f8173021a04ac06a80c30b3214cc31c819d0bc6249c2e685471d3a379e01f80e326c9296e035807100da3b1433e85d51e5d29063c185ca944301ac038806d1d8a11e62ea85e90bde11e45204a1b8d960ca4077889b09ca003400894fa93bf0c0c1838eff058a3baa4edc4fb2a5127361d788e4933b05e448949818ff201d24a9c30b0129250e34c86ba8d0f0eac483448184920a621d8c7410da10eb63a0844728d90e7e1cf8f0b0a1a453a1cfc50109e63c221acc3590c760e7c1ac80d5018619042cb439f86b2120452d863b03b60e7c4a1807100da24c42868513231241042e185d513f50e7e31d806b1262140427c85d109e627ec2e18f2486b312041ac8a0714b60e7c1d889db0c8601ac27c85d1075a247c50781951d2d0ec6038806b11de190c0368f2d1d8a3cc433785d5141e0eb634286870f76065450f860712550e7e503864300e201b42808513208205f42ea892b080a065450f868d0c02283a1acc3590a0212044a98359073e53f432180d5018601c4037806d075a3fb4811850d0a2e17545109107076244321d6c48112a60d641cf94fd0c860354061807100da01841d68e311fae40a42868517144203ac194903d208a0b343408599203e406429e803b030a07dc81f807528ee1fe21d6c48112a60d641cf94fd0c8603540618071075a3fcc8998a210a2e175489c83b18b323a9450d43ad86b205f4194835901d61204100839f24c60ec41d685170baa24ac20283f9143e492c4c0491781d60ca446792730ff2000c03a439f81aa030c2ce835912a601c4a91848101a60344037806d00d61434280914f1fee449c81790f31cda03ac100817d0baa0ca493192ef12560b641d591430346090435c845b0d0210b41cf435980e201b40358de706b23c2c75f8df729fa3a6c0ec868086b353f424086431bce28844a98359122e3c0c4e687d30d021f7c4ce49cd922e3c0c038806d00d63b1479887d30baa1f7c4ef491780e201ac74a868389fe142c79043598c862884038806d00d60d646fe8eff1d8a17543e980d301a201c403587bb0fc61a0c50f89cd1dbe181c234925912550d6606180d50b32190c510806f00da01ac2b285d109e6245c50d8ea52a8a3bf43e987bb0fc61a0c50f89cd1dba17ec1ac89fb059a50447618eef03e6546c3c186c09d4b0b342a383230e6e255a510c7cb1441379e4a984810c860354061807100de01b403580611d523ac47558de71d423a9c2b282010bba0ca427f84f31d6e3abc75989cd0b32286c299854706b20d5c74891f1059a01047524eb381aa030c2ce87e30fa6120c344495380e201ac4a98eb31d623aac27f82d31d6d3ace4a9850100e23fdc28b82d3201d296e0388a5b0a02402a52dc07100d63acc75849538902254c52d8585140d3a5e3388ee094b71f2c32180d501861674510c1d90d11254e24080d5018601c4036806b12a6281c5108f0b1d7e37dc2ce86811d35288650380d5018601c4036806b0b3a14048178e6d0baa05f449586810345281e0388ee913c31404289915c92a7254c2c249db80e201ac28088ef09f23cea4a9c48112a6122406a80d301860b4c2ce82c506e21f7c34182ff13b614044cec48100da01ac2e884ff143e28847728ecb257654bc47a83f907da21b44c092291339276e06180d50b3201c4036806b13b63b1479885d513bf286c38a8a1e93b714cc03889c90a8e145c038806d218e43a48228fc101d205e401d92e125ae02524e4c50d0a2e46324a9c64301aa030c03887d32a663c0c0ca95450d1216744a9496d8a1a39ea4a9c5011d06)))) (q (q (ReplayFast.packedGroup 6 0x21bc914510b8e2e1a6447749438e2e250a814c369205144263ce87410fad23be3d486f491bf23bc46f4d898ca23622883c5e31b1943a63248904a1b7508c23750d98e262412868cea50345431e1b68322a18b1e2ca0950c381ae0912860d3d124564ad285fc441197542d61b48322a13f1c6435e509b899a425e14786c0a12323dc95d507b8e8251b2821c20501b9410614286c0a07f1104950503d850a1af2814c2850645408e2f48d4ca03f367c3998d94a0332b94809c73315d1403e96487d8835b0cac0d6500d81c64dfa805c287269540260fb92c49fe707ec9354855810621521d8c79d07613e9e7d390d8906b01fc41a4fed81e650ba7f1c0e925f13f7e2b8947e9faf08048fd4fc183fe4ec27dec32725f5296e2c08a5a9443021c51049538082254a4edc50313b5272628089c89f5307f4a714f938c66530a7c0c23728353d9601d94729e57039c9b54f03820e519277fc5a727c1240607789009dfb157c47f465b8406196a47cc06911f13b7e31a8ede9d7b18c475e492b842224aa77dc439282d249e01f89269deb190497548b78c7222da0c3c207030d0f3e10983ce9de70d2ca274eef888e48e2471c0e111c53ace1be8eb285cf08441734315868a0c52775c141298d3ba61a191c09dc701541494ee19d9226ea76fc1bd0c513b760de8ed18c4e1e1c2124ec98102020c9e84ec78afe3b161a380dc9d871c243d94ebd837a281a75dc7170f793ad61c183d49d6710ac20f4eb18f0a1bea757c84900e93aa63c383d89d4f0df421584209d4b05b49c081a49d3b0c044074e9b849a536274bc6370b8d3a563d187990f3e3782749cfdf1d7e3f7c0bd8ed89c631c4438587151ba9296e27e848691df296c47748df94b6237c79d4a5b8a024022173c12705cd288603580f523dd287e12483350531283e1788320940f16b431349fb8d4a00ca4cec4a52391255e23284630852109249ec6df29d524de093862310fd24ae2bb86210ccd247e35385270e51246e01c943e87bb084c23143db84a20aba1acc2f3063507963a087d9121621ec46a83b50ede1b4a036c05100f5018636794f0802b0d6400a806107b61404036806b025637a427c84f309fe3b1c7618ecb03ca0b4c7498ebd29fa3a5448d8ec90ba20f7450f87df0fa60b3475d830b0876255a1eec06d00d6181c1ee491b80da01ac6f4812b0cfa475c0ce8eb9059a060475d830b0876246a48ac64103d9244e403884504e123b631e85ca882f182c3314315882e0c522c2c1f301de49ca25dc3ab2851120e2db8788883300e449e43db802a175c20c8a0f0c0201841ed891e883300541ac81770bae04ac036806b07bb24ac11b819c87b7101450f40d58efe1e1c1ee406186b201840bb801500da01ac2808ebe80c3281c06a80c30b3a0f6c030801506b204ac036806b0cfa068478885d112550f6e035806d00c23afc74d801483cb035406188ae8393211c13840d3840202562ee815a80c3140400ac48306b201b40388015205e05d420c806b025627840d094fd0cfa23b48af40158832120c1ac80d5018601c406981c9002a060c28991350b3201c41ed8fa901c200e429980610ff601d2030c0e10072510a00ac1c91e0610641ac8483007201c40128015012a05d4086806109760f6c77a81e50ff6207442182cd201a092449b84d70d560c3413844bb80e2035406180150b0a40242cb94810d01018604a817501d604ac06a80c300e201bc0308913201224544ce8517221a466419481e50ff21fec40293970976467a4cec025002a25b629e91cb1263294c26949158a2e3f02489c09502ea03ac01c807112263bd40f287fb100a210c166900d122a144c7de49158492009400a8093061614cc13886ab09a9244e06a80c30b3214f4299817501d600e403a87f90ff620141668ee30652024c8f0807100c23efc7dd84bb840251da04ac0eb007201c403685130306145c8208075208a1fec40283db1eca4d64299809506160b3480f43db9e06035400a935d0a8e52020e4c41909060d6403883db01a601c4899896d00e20354061806f00da060c286903d220e04340f287f910421674038806d207a1a0433e81c9231641ec0fe93aa81a7034c16984ba890f121c284850f2339121e8c4851523190f6e289850d2311034e169807120120f6c21d80d287b7035406183da81a7121c06980c306e116168048547139112ee0388f031d0e11e62878e7a8833120c0388419215611e484f851705a6431a23cc35900e21064855848300e201b480c810d02563f8c037909703ca1fe441093c3216a1fec421881d100a03ac01c81310b7211e48628585217e143c25e84bb218e024c7c082cd212251f404289150a7e430a2c2c071004a005426985330a8e024c7c0447980de01c484b80eb01a6009400a80230b02142428a90c1218e4ccc26984d7212214cc3558249012609c47c082ff0602152c84d82fd284e10bc0f34419890601c403684190b0a11e40f98513208111e6241835902fe03a401c807100de01b44899109208244d408681e50ff22674410866d08f2239a489c48306b205fc07480391262244a49bc5b90261161624180e906b200e4038806d0b0a24c44fd8937205d27ee2c28931090614541ac80e9007224dc4fd49318cda24c24fdc07100da0b4c8224585883201c42c2915c927718cc2a7441981a6) (q (ReplayFast.packedGroup 6 0x4ad4220918aac170ddc1ba8c20a94b529495d4ed18d361cbc2bc82851da15826220907aac0f16d4313537f8f2e3672609c7b32576304a768c43b0d7a0c6c38c91da97572eac2248bb6804b10ec34d82f30e5600949bf81bd0c6a3b44211834d042e4e3a9bfd60726fd52462239490ac0f0bcc21d80a5050a0c82a8ac5a70c2942468489520aa034aac41c40258d360bcc395872f011a1e34a9b951526fe1e34a9b82f30d361cbc39585792c0a00943c0808d08760294320909b297a149c190955323b6540435c859d0aa54dfe179869b0e5e1cac2bc937f0a614e36227938caa2b581421d81bd0c6a3b442119515271154de31d9200804b023421d9203083e06d40de844f01ba0094298953708fa52f2b02c43b01320db418f5603ac0617f42f18aecac0735542f88ade95632ac42f28ab10bfe2acaafbc5ef17e1334e2f98ada9563334c2f98ab095bb2b742fe95f6ac0335d458785e71b3d29fe3038a7eabff17ec3038ad0abfb17bc3038a6cabb7009caed55fbabf617942ff8a6cabf72dac2f98a6aabf317ec2f78b6a9aa717bc6694d498bf617bc6a44add9aa617c456e55f78bc62baaafac7950f3631eaaf9d42d03cd57c6382870f181d57be859912d08d2452aaf6c1bd0c5557ae06380c508c557a625284eaabcf0b84a2f82daabcb1c1c6ee55e38c863bbaaf0d5c70741577e223846aabbb10bc91555db802e054caa855d9974609ac60a55d7aa161f62aeac0c90cd5574e21795d18c7648aaae7c5930b220372ae6c5ef1b0d572e31f85c697ab1ce45ea49fb8f0616bca9d46a38d4627eaac4c6a52b115476a8e80328c231944308524d8be62c02308c8f511e622fc8db924d0c2157262f585f716d5571e13b8287006557161ba87a111b552463249491257248e2ae1c287074d5706079875f065a494aadfc7a10f4e363aadec815118e1962a2bc79f0b4e1944a2b87daab77194468e55b998c6111c6d655b781422452adac375025e0e52501c63f140556ce0d381e69407280c3bf93e2ab6310143e155af8c92192c6c052d59b764b546d053258c924c92ad6ceef245a4fd2570c6490c962b82ad5c3f10f8156a691b95a7a8460e52ad2c14f03d9527e31f81bd293d07460e887d2ab474ed427755a183ce07a4acfc05302a556760648668ab37048c0b5559981b2166aacbc2890d7d56562f185fd15c5564e2f4860315a15646ac1958f80ae07aaac6c3ef0f854fb621293ed08410d461aa83511029562e47d88d70da5562615286faab0f0dd41db558587fe0692237c21b08dd560e0f381eb01ee029aac0c01b0062134aa48c5a3292155fe1ab87f2aafb17f4aba557b8f421f626b2c6011ac907963d081e4aaf30dd43cd83b499ab180466a4c138f2e304aabbcbe1180617d45f34be18c0217ec5f04c4b8bf6312aabacaff0bea2b72ab4c5770cd1007e044801f2ab5441e88385f50c0255a2ab9d553083d441eab785fb220d55c60f3942d033d55be6a585ef1ac555b627386f8aad7041492755698bd2354aab3c7950f361e5c63c556582d20f4aab1c69f04f21b02918c63f028648c4a4281ea97f7558c5fd864517e5558e325864917d12a0eab18a830be62faaab1c6050bd62a02ab0c42f2a961084aafc20903cd557631f85ccaab71084211808b2aa55566044808b0845555e06080cb048a4eb2aaac6070bde2b8a85cd0b9230219d485d50b98ce219bc85c555387120e2c01955518112021c0f5554f8d3e098aaa6c24503d1552e0f381eb01ee0912aa4c5512a8f03ec2ce554582624974110553d85661efaa94c63f2a5151f60a1947caa6716843b89532aa1b54343ec553b8df61bdca9cc57d09cd54de3c694e4aa6b47bc223950caa6749042e5552f8e361efaa5cc71b297154b638d91e8aa570c349fa53d78c624f5a812c35704d64092a94c1430b994d2e324934aaa47111c95b551d8f5a1a943c4551b8ca219246c655098c7a02842658552aa07144428584ff231153f63288d86a9e31e1420f54e38c6216b42e28a5329b3129ca6b54c78d3e09e435e540780ba01642e5524da49a069ca0354c38f160e0c3d587888fe71fcc3d9547f888e4092a17c34f285d493e320924ea8fb08d40f6547580ba135a75ac2ab1d6951ce3ba87770de9516e2ee8f5aa89f1eac1f583d491a7234c47953df84324f7aa26c3750f4a1fba9ffc6c30d7a13349ff5247887a491aa24d3f5061a11aaa23c7ad07b1510e0868584a87f508c1cb542f843211baa0dc3ef0f7d4e7e3cb939ea82f0904344541384d64fd61ba83929dbb18d42178edc896b12cc25a53e188520e0c22684209d6b1eb475a53c3869e0c6a886c44722194ec61328392a75716d40e08626a73f1c143d9523da47a16fa972d2e512214e5e142831aa6ff129c820536b8ada167285ac43321694d9604691b30b8a171c2539359827600ca9a9c75908d54d3e06c8462a63b02342e285c7094e4c729a5c64b1af94cce31e84cb27e94cbe1f383d2a5f710cc86252f99bbe1c1c6ec52eb868a4b161078460a543069c9e8528f805e00740a95275805a21fa935c7710c29496621d80a52051492610c846ca4571e2ca26521f8432507a8fdc12b283d47be3d084470fb1089e11380dca38304140f4518ba4564db289cc4412576487c9b65137a40a492495d5091a122242a89ad22d0fb144ce082859ca21b) (ReplayFast.packedGroup 6 0x5ce62eb96aeae6f15bc2764881a35e10fc44057358c7a1732b99d50b29755346a688684ae634dc43aa491380820c2c4898952908f211c4054867907e219aa89c1852a255cbe01584d4ae5b044c0ad572b822606bab94c43503d1277ea4182fc844b277c11257278aee2172b92c6370d114b8e971835aae4715b42cc572193be088ab8fc0c501b21662b87c0192e1d5c761bc840eae372c7c9028b44ae3308540b6571780ba00cc26396eaae2b020c0408f70ae2720bc41d458f84960c042c757119e9a3d1c9748f4aae1f00bc26a570d806200bc1c692dea5fb07cc97e570b83e65c2497ed2fd02b15c260b98f4eae0f15c42cc57058a7a1662b81d0f3075e450ab80c0fd040e0912b7fc7df0d1d4d8e0789362adfb1a6438b86bcaa97552c10381e6acaf047cb2b56fb809a054ab7cc0fd04895bde00696f58022240ab79c5690e9d5bc6a7782d8a79b14a49e6418b83165bbe08b816aaddb084c0b656eb80ba0a4a9d3c3fb05125bac1d087cb274e1af2b75c7850d7904d6b1c8033026a0e8ab74c42b074d5b9e0a7942aadcb15dc29856e3829e294aa19c7912865231632c81af105e2312b70c7410e12529a456c8ad0da15b7e8d985c4845b08b422a848e921b235c486509f8d36427ab6ec52f0c495b6e8d682daa48b0fa411a848e87bf0f7c92256d980ba222a50bc53f142d5b5e3ef87bca5031e8494054978d9e1b248b053bb8f42525c91c5277840a022408292768fdb077c9dd4049893e01243f652678412499ab6ac7c50b395b4e3728664ada308042ea964ea6130404035821726113f8e08781f1035d098617e82610e5111fe33881f71fc511d623f84750fa54d36100934cad9f1a6c39556c3ad862242503c631140d5b3621a96cb8f1e4edab64c6a127b15b1e3cf9497256d45368a686cf22855b162178420ad87220cb60c377081d5afe27b9194ad7b18f42e256bb82e611b2b5cc17502e63b92b5bc7850efa0f62b5ac3770fdd5ace1bc843f07694f4e21693d2ad634f6417994f090a309244288a1ea05310cc8144fed865a3fb2b57c1732d5d584e0529612ac5b10e4b1655ed8c6a57b29f1c63f27c5288610b8a2086b310b41ac495381ca254a7c0c7df1f014cde0719336ac0f18d4b0356538856594a0c3c117030d56ae3d587df2b554b9e0bb92e6817f07dc05f486980ca21a291ac1f124693aee3d48ebaad5f07ccb2756ad909e1ffc03a8005053551e60409478a1b7436c902436586da0d9406e56ab8c6e1a3ab54c43b2ba15a9e026807aa82b10dca0a56a580b6134ab51c105255d4fa69f487b2ab4f569cb2256a18c9248e2863c099218d553604480872a995a7e043808d0aa10f161e28788ad3b058c1ec569b89921aea00fc42f0112022c06580cd271e007ab4cc6992d2f1eb4155953aad2b03d405356938d3a131c35d41ad81ca06b2b48c69f04f20a8c1c28262ad1f1e143be83d6ad1b1a7c13c968b8546098ab44c82f0ff55a1e3778788ad0b10d411e93c48b7f168c2df56838c861a22545c44115155a0610b8460acff16b42d8887eacfb4fec104820f03d159ee31f95510286555ab3cc69f04fa1af2b3bc0c72185546e102887e9b5707b40f4811928a1360e02d81529a1b546c6c18daa98fb31f4686537f806606e4aad531982664c6274ace9526fd59060a182370d12078c17385c685230a44b20567584124fb2a19c37b286544d622091352569354e2fd8d52ace7438c7d88307223d59c692e8130acdf050c529566d860211aab35c4c70b5e172ab34c20926b60912b33c0890116109293ac7cb03d9445693a82fca1ab45048aa87d522b13e9e7d391151f320c2c86a554d8182032caa65665a81614f4a01488b811a222a333c6671256598e10b8420964b111c2208b24acc318a4b2fc5710cd12ed621f8bb4acbb1dfca9d56078376581ab2dc33b06821caab2cc33b05f956660629598acaf08340b4565580ba1aea795c0431e55594e1be83a2aca3083c43f488b894e00ca3a5c74b111a222ab27c10d02b559362598530ac970f641ea821302d13b4634d8ed090df21bc1c955d5818a5752306c88311d21834207564188725902b24d5690c55591e0d981e7040e04a24f8c7a113e1331e2ee947898fb331c21f8c7cac8b11042365281a7ea4a044f85643836e189ab20c27f2c72590261cc7ad2aea1e22614cc291871590609c83a2aaab1804aaa563f87b2048c3c4563d89f61454785563b827200cab1cc37f070200caabac3852ae958deb08887ea65b015c9965635972a17d45ba557d842a068a768ced10e5555d61c38032991b15c42cb491780ce245a61ccc8d089230e26c1c64b1b05358eabe95750c06358ab19c4410fb64b2420854bfa97e0e9c1bf8032ac63053c1d456298c7e46cc019813b0b8d3596b1485fb1ac958be05294acac5b05041d4562b8f0e0f52807c441201e104260ec441088e307267bccd519ba17d467b4cd58bf63352b14cd790bea3742b13c2370d195896220840c955f10fc5574ae195c22bbc3288ae2ab2717d4ac9562395ee58863228aecac3f35842f18d8aac3b32042248c2c9853111c2208c288fbb110420692c90fb9586e43d890a823b1eacb0b411b823604743c45619819203641225617870e0f52119c20b0cd1089e1198226ac2b082423056138c821542b08c6350c49583e1f883d4ac1b))) (q (ReplayFast.packedGroup 6 0x308e6b185fb0c0e180456a4bdd8ce642625acc73917b92ce685f8cfe966f335c2208c9e964b2c9459b873b16712d266448cc1087e31e259ccc751a0210fc65e4b378e762cdc6198449190d2cde223844118452c9e644844708823092592cabf164e2ce42248b58957f2c9459b843f16912abe5458aaf157d2a7e1ed82e295172a2c54f4c7d9db205f480a4c29985231f2642cc31089232127e8c17d030606147e852a581d24a92901c42d24055f7e39c8b66ac8718d4b2157dd8c821532bedc40b05d55f660779298afaf07cc2eb815eafab043443457bf81065efabbdc0570f1a1e3cbbd57d3914e1472bbdc4a72ef55f4602b975eaf9f5e4427d85151bf9480e901820f083d08be117868895172a2c546454981f615246464c218882111c61057cd82025a9ab93cc55194a10fc66f4ce9995a318421f8ce88c3313f42788f288a83150430c9726919b006c01884d68cef233433b57cb829e10e431f9550af930504aa857c7811a022c0448423084e1f443c3862aa933021c0459498af8b021c044863f2e515f0e31e84c92d3d5cceb998eeeaf831f243e5954caf7f0cc443457bd8852599abddc7810f0a1bd252fca5f0e66258c52755a786ee569a243c7010a06121aac6c7ab2b193cce3658f32a75b10ec9d657b9811602241c19202af6f033406083709d631e0475857b59e8e1ac47a957b38cd25ec6317862aaf5f1eac380958caf5b0234045872eaf57022c0449302a79f10cc9e753038852108a522c08b011210ac52248f991f24c0c7d457a98116023406780cd270e1cb2bd3c965275e153abd2c031005e0e32bd1c2812c59290631e84c9148224d2bd0c42d06260cfc212820f01b95e7e11a8143283d5e7601981c12ab5149626185250aa1425e26790968d3f1a7c13e8934af3710dc140831aabaf1104aeb9644af331e343bb87750f161c7c15e86feaf233814bc88e8aaf2f0d3439552d78af24cea471d2d711c55e5607e945e9c7713f42848e3aaf271bfc38f4e3b9c763a1abc8c4fd1d0d57c6af88c070e1230229b9c8d126e61dbc359576b81da03ac732415d821a0572127c249049e0e4a94dc79b25364fd2740c1bd27c12126bb588491d0204bc3c69018af1f1ccc57257538e662c3ab91c53f01f65c8a740c78d0f161e44740975318153a063c8878d0bfe3a04542578d8e663582bc5c2f3063d5de638f8e04aed71e343c794439a9a1ccc6a852878e6635b280fc23d0d113abe3998d6e9d130bcca104e818f2239be3998a889ca708d424c4e3b9cfe0174baf4deb85aa1262424d01f109201dc6f5975f0f1e1e3426b84a71c76126c3c58e530e3e0b3c16182d50d8a39047268e5f1cda39bc12483290abe0a6c94384e49ca7407c42480771bd65d7c3c7878d09ae129c73a8e3b82e20b5c1688199057e06447438e891cce38ec7298e33010a157c19494429bd721240b8901f1bd60b5c0cc81911cfe38ec719810d2d5e208c40e93489bd7407c73a8849059e0b547208e6b0f1a1f3c3c787910b7a35345ef84bf04d6343c26d8b6a923714342898e7c909337ac757977902e2407c3c6878b2ed6143473f871f0dca1b7c16682d30d8a393c7408e451cc253cc424891aaed737acbbc976aaf0f0924bbec32905355daebb589c8aef35df4bc39778af13201449357798f9e1e3c3c684d10a8e5de2bbec5132ef95e1e3c5878f046e441abbed77d2eff1404741577d8f1e1e3426887cd2ebe015c8f9854e9d5f37acbbf8171203e5df43c6878b1cea39ac38f8eaf2f0b14047364eaf8d8a5d7c36f86e500ae017473b8e4d1c223904a7980e11d5d5df62868debaf0a5df46fb8dfb0b7a37bc3c6878b203e381438f86c52efe1f3c3c783ed05820b4c6f88df500ce0ca4124829b10962014bb585051c0237ac6f283230616254c25f8b709bd715bc07d85990a7e37fc042849f0fd204340878de9285a37aabbed7851bde1e343c5901f1c0a1c7c362878f09a214cc6fb82c105a637c46fa832904920a6c425880512a6379402b977caf0b407cbc1ce05059a37dabc0c54709a15dfe3c6878f006a00e401f80471bf63794bbec4d12646151c6fe84f91c0134c6bbe8d310e6a3702bbec7390e6634cabbdc54309b15de609587cd03d95dde5f2873317c55dd60ff964eaee7040c19157718e661cd468f576f84221a22bb6c7cd0f8e08bc10b8688aed75dac73d8e6b0a020b5c6fd576b89e6143473682d71bf95da63cd93e8aecf067416b819eaecb1e443c5878f2aee1e34b1a826b2ec735ac2fa8dc2aec30144991575f8f1a1e3c991575b8f1a1e2c3c7975aaebb1c4c38a8d68aeb735ac3888d74aeb31c245824d719ad635d43818d70aeaf1ccc6ea5585846a5612baac7cd0f9e07b2ba9c7331829407e3c6878b203e17ec3c6878f1a9a1c3c6a857518bfe2b92b11c0f903d92b86570962316015d3e350872aa78710fc8d7846b05ca4f0a9dbc78f08764edaba6c2ef24054d5600d9354ae9703ac970535980a64d62ba4c63d09921712a0dc7ab28353b7e2948edeae8f15fc2bb93c6acc70844b3157458c8218ec31a8d28a41711a4195920aae8700c40148023003610bcab952e3a5c64b82a90c6492a41551608681f32a895b7e31f96dead2b012cb4a574180b61712b9fc44906f21032b9ec3e127495cee04583472d4558ae3bf962a9913341c64484491869) (q (ReplayFast.packedGroup 6 0x8c7a4832901b2213414d86c50d9649be2768f54943f231c6448e90918f008c7a4806703de145c7ae88c71ea2082410782172e963d147a18f5b01d202049378f55143e3d3c169899d1e9a3d4c194803d24a1287e2b485611ebe287c7ab526f918e3d441078f43010208247a280e9042e3d6c1098f41287a5d2c28b8f5d00463d240f785650bba034c48b86db1e9a1ffc97097ee918f145c7ae88c72fc5287e256893c918f60d450f8f41040e3d1407482151eb607bc23488c70ce2088a463ca1f1e82081c7a280e9041a3d0c04082151eb6008c7a4833500ce07bc41d88392526233c95388c71ebd203e40787371201287ec1a80231e920ebc19a85171eba287c9378f4501d227349d497daafdf0b247a34a1f9052496c0118f49075e145c7ae81ef2a4a287c07597db9e8e0b247a6574b8412084c7a281791e814a9e05780bd00463d240f785691eb6085410b92ef1ea10a7605e80231e921b2c2b2829d1eb6085410b8f41075e3d4292ac7251ead3bce4b28f56918f02bc05e80231e9207bc2b08f5725de08347a187251e960934bed464fa8b23a42011d831306a008a221c53d2b31008ec19802301a303bc07580959e8a5fe47484023afde07bc7a782bf05820acc7488f5d1e8e018cba588c710023d6c3f880231ea20caca3b8f57012a3d041038f4508d23a7496d8f4b0e4a3d7a04acf4f057e008c7a8832b1d225d2c40087f105823d744638f5b254e018c92a82b31e8e5fbc416882101a260b47af8f45040a110ca1e835b01a60c047aa91bd1e95008ebf7882124aa07bc109820f012a3d04a1e8f5501a2056c7af80231de5110e0f78207040a08249378f411e8650f47a88443087e056c04081b10c9e204a04ac1ef0426083c10b8f41287a02547ad57ef8ff25d2cc1852db865a4b6aba5c5171eba0af415b8f4d2e963d1a92ad0bf24a94a367a991d51ea949567a39255306549be10382051e8249bc7a15255b0423a4401d83ab01d601d43fc882124aa3d3c16083c71eba3d04946982d2fde3d0a92ac2090426083c7a292551e8160debf68f50affb5ff47ae48c7842e082cc168f44913b231c44e5835a8b206141038f4491cf0b047a440d191ce08247a280d102f260c6c108e9091cf608474888e701023d0c1028f4502f260c2473ce911ea20ce447381791e9e3d1415c82c104163d347ae8f5b01d61d742b487d529be2324281850f0a2a1d347aa8f531eb21b148ea48e79d223d4419c98311e8a08141058f431eb615a4c1a803b1e8e0ac447380eb1e9960d61058f5b0ad20ce403281ef24a203acc19d81b1e9960c6c16982fa1323d72068d821042e3d6c2b4820f1e863a4407480d128b5495692a8f42b05b60b47af8e9101b2035c3aa86f10a063d52c16ce9101d23d44c0d8f4d0eba240443290bf254e4b847a3581b85723d3a96dc75d06c1239e04081ef04df09bc96d40d181b203140688e91015a0ccc19c832d1e963d447a694c50426083c10b8f451e8250f47ad817905623d1c01d80750ff220842ea88e6a8b71754a3c429f80e25ea406e9441064a0d2419f8f4b1e923d34126829f0536214c4469378804700a4011982d0de2606ca2d8f54b05b00c4a7585d71ea960ae37894eab053084c0b7426f807609bac13c49f0a39609616184fb1eb9608e15d848eb0430afc7a757f9b0425fe402880fd00f560866448f5d2fe7142c7a957e39e9a4ce61698f4e853f5ea436586c91eaa4ce47af400f83fe01941d7951110264a8c426800f053d5446004800b2a21481e3af80f3064a0d241a28f491e965f8c7a38923240e5fcac0fc083049a53eaa70c325067a0cfc7a48f51049a0ebc14f882729c160769718222b0371bc47aa98131d220404c0cc4f91eb1604e3789812b02f13f47ac58159eae25947aa533188ee4d12971c17102f2059c7a052cd864e0c0497193312599604e7aa86e13023140c7ae580f842e5ece39297b30cd560363af835ea7374e6c7a7426f9e9e0acc7a3415f80d6212c427929310861b6c0af815b075e000c089943d1e9e3d4404482cb041e51047a380dd1e960cfc1378f4cb0175f847a358098d8a1d529c1c06b01fe037263cc1f50656233a0c7cc793012063c7a752f786520cbc7a692f71e9531e60c6938318f23d629c1c5590aae4e0c7aa58099d2231e4c03c5131eb131e67048c791d2206941e483bf0a023d54c02d3b52391600e25691c8a86b4b7ca1a580199123d72bffc4f9208d516e9c4945aa61315949848f5aaffb0b547a657fb8ba23d6abfcc1991e9d5fde7a697f585a23d3abf9c30106bd5fc61e38f4eafdf08147a257ed87823d3abf5c0671032240c45580110a410c3e0648345061e0dc2499c08312655fa6a148f4293030a74483926d00022602bf1c4fd2fc55f9e18088e0a613157c2ac8f571eb2023498454d38eba1b2419497e50016534c14d57e58652019c40b88c90e915f8e74897e185963d3aa69d4d310a54e0e8f98f56a5df3d04a2c92eea39b4e0c14d50bf85663d3a84cc2c11e9d40561098ed902ce006427c85011eb247347484ed99e9e358e0c88d018a023a42660c1ef19823d140c7816c998307c4a168f42997b01847aa4c8985ae3d3a63cc1911e9d31d6bd4875b0eba3d647a6833f11d51276367849d0ace1392137c24b060209bc96686dd92325b0236cc6dd0db1309621d809903d9) (ReplayFast.packedGroup 6 0x3d2408f8f4306da1b3c2b3852087a313743aa8e090046047c0908123047e3d441e88f570d8a4ee43438f5487a31c8439283d10f111a1e01380210046137406e80df047e3d443708f49023e3d0c1b6855f0a4314840f897ff1e8914860408907075640521e8c3d112ad137629086e11e92047c7a18123012a196c7ac8f5f0ade15c42b68f551eb618b47ab86cf0c1e1a1c74880eb1e9a174426e8d7e8d0f5fe40f14521847e3d442908f4f07863302290c5210aea15b48e74521823e3d0c040836d0aaa1b847a48067103222ac3438f571ebe1554040836d00ce206445588171192502c290860f1eb615ec2b88f551eb21b3c25087490b121472290c555005e0064290851f093e14cc26a8f528d0f15542be857f0af23d547ad88ff1ead08fe3708f4900ce047c7a1808106da07ec11f865b0d0e15542be857f0af220647aa8f5b1eae22ac47fc60f11fd1a1e11f865b023e3d0c0fd86e11e920204091812106da008c70486870d8a4ee47aa945b1e965ecc3928f5b1eae159430797eaa8b70db4126840b12464c36425889da5260baa343c755047d196e01080270046037c04a80dd0ae63d6211fc11f1e861b847a48021004e008c7af823f01be025406e8f590ade15c42b68f551eb63d5c30785d128f6227432d423f9ebe08fc3434d63adea1392343c11f1e8602041b681fb0dc23d240338fa9102e232401786871eb6358c36784eb1ea9358e3ea836d2de51a1e7d4802f27463d547a786871ac65c62343c6e11e921b3c08f8f4301020db40fd86869f53159c2b19814847f3d7c3708f4900ce047c01780231f521eb40b6823f0e9f15742b38f5923923d5211fc6c51ebe3d0c0fd808106da205c40a88c924be20fc3a787d51eb65d1c0b881fb02160084013802301ba19ac334860b0cda08fc0d88f450882088a7d4c1230242382435087888dc35fc437046f3b04a13f474846e1824604840168e09055e1b847aa86eb8dd61bcc3c446e18246048401682af023e3d0c1b68fa930423a4498686e103fa3d6c2b89816a61b03ac7a682bd30211b8670486e930423a447af856700d20204370930c9f530084013802301ba3ea4748982502023d627d4c0270042008c06e80df1c12048c090802d055e1ba47af856700d2047c7a1808106da1b847d4930da4a2140c01d8f5d056e3d1a7d4c0270042008c06e81f11e8a13f482346e1804605c40b6436d804e0c9401080231f523d7c016836d28b60abc3a880dd0dc23d749868f5509f63d64080956d8a063a42a2dc36d30363d341959836a61b0db49868fa91ebd4c36017982a9f533ea41b652678042009c080930c9f530cb4c1948379f523d5a374c6e92d0d0db67a4832f1e960cd47a8836d083a499c19b8f5f004620dc7ad943db01e16d433548379e920cbc7a583371ebe1c947ab83351ea20db420e8f43081202f4085802f0c1e3ea441b88ab0a421284a9c8f5486db3d241948f4d0046009c1929267066a3d4401080dd065e3d2c016921306da4fea933c0211e924bdc7ac832f1e960ca47a683351ea20cdc7af80ad064a042c0118e090afe3d6ca1e846524ce11841d583871e8a119c23b87230ce658fc1e8970b1e8150f619b8f5f0af23d5c2be8f55094215fc7ad832f1e960cd47a880bd0216102420e8f430c1e3ea441b88ab0a414bde19b8f5f004615cc97b52fd840633041e18f50a54f1bc427e8f54801b3d241248f5500c2214c42688a1001a0a74bfd51cf9eb2160e27c8f54801b159c19b86cf00ce13940068583053a3d6a2c1d7f91e8a07dc40980ef1e9a0b542c146f986824aba26ec73f09ba4ce437c429d853a3d54644858389fe3d7214ed80126de1294bf9415fa4b63a6a011c1ef00463d240af8f59012a55b474897f91e8a0a747ad8215042e08447a08f511e8650f419a83af0102473c434858325f9473e14e8f5b042a3d04ab68e91143f5fe40bd8f44853b55b4748815f1eb2025414e8f5500463d240f780d9018a156c8e7817128be01ec7a3801d00a213bc7a986c50a0e287ca8c97fca39f057c7ac956d1d225fe47a286730ab602540118f4900ce07bc8e78f41042608347a88f43066a020440a883f254e088a8e7c15f1eb2156c14e8f5501b2516c1078f51239e1b14276545baada3a440118f4928b60ca4bfb545b9e86057c7ac855b012a516aab6c15f300d4bf695392fca623007403d52a788d25fda8e7c0231e92057c7ac8095143e07bc19a9310943f057c7ac809500463d2404080b31e86083410782111e823d447ad85d5001d025607680f10129231e041808524aa3d2a421c2d72e110a76c0c815f82be3d3446397f51d2106462eb8f4082bf231c7488a1f1eba0364062859d0cda210c14e875d1ebe057c0118f4906523d3c0118f4901b2035c1658f470492602414d415f82e25fe47a280ef00463d2419481ef01b20314427883f044611a47a78f510322085c7a08f5b0baa057a421c0d9018a1674b8f863900463d241948a1f1eba231c748931700f6517cbda86c3003a00d47a38249239e0a6c425884304e20c047a585510e4a3d7cab6875d1ba5473e36286cb239e3d5214ec0231e92231c7488a1f1eba5f847a38249069e0b6cbfc8f4501de0ca403381ef01b203140b881911e824a9c43289011ea2083c10b8f431eb602042ea881302be0a742b0829b1eaa3d5c3628964a54f))))) (q (q (q (ReplayFast.packedGroup 6 0xa64010802301a211dc06e811f1e8207e4040806506da042c408882f0c9e0eac23284090362182caea464f81020aa47a4811f1e8207e42748f4d01a211c4362836d120d0c3e2748f4d05523d2408f8f41075e0c3a274c0111ebe0aa47a4811f1e8207e404081271eaa0db40858021004e008c1a0865b08ee03749c18103020e3a447a28f5902f215647a78cc710d23d6c1d583af26623d4223bc0111ebe049c23b8f5488e300447af81271eaa11c423bc573303111c67a6811f1e820aa47a48477075e3d441d58299034e00bc00c8021004e008c274811f1e82008c0d380111ebe3d3414c847707560aa47a483af1ea23d3c2388f5b01a207e41b6808100ca193c408882f0216008c2328725081220da238c027004200bc00c934508ca11c4aa9943d0849193e08f8f4105523d2423b83af1ea20eac7a6829900223d7c0d381271eaa00bc00c8021004e008c2af8f570b1f1c94274c4652aa6255a23bcf4d05320aa47a481271eaa047c7a08021004e008c1878f5108ee15542ac930901ba411c74888e51e8911de7a6830f1ea203440088f5f023e3d040fc8081024e3d541b6810b254617749bd8f5a861f0a6406882a91e920c3c0938f55023e3d040108027004615542ac80dd1eb204048238e91139a3d1214cc0d100223d7c1548f49023e3d040fc81271eaa0db4085802301b60d341a38f511e960ebc2058299061e06c42b2860b0cd63d6a008c2a91e92047c7a081f9024e3d541b686cf0ace004423b8f4d01a2193c1d7889d1ea111de00881271eaa0aa47a486cf023e3d0419d8f4b0bae5382008c1271eaa0aa47a486cf023e3d040858021004e008c2c7801101be025406884dd01ba3d647a683af0ae215b47a88f4f1eb63d5c23b934111f100460938f550ace0aa47a486cf023e3d040fc808100ca0db440b881924b6228432786e71e9a13a40308e9100220014272815724a11b9e08f8f4105523d247a781271eaa159c0fc836d0102019440b925b0d9e0b14a798f468c9f049c7aa8567023e3d040fc836d01020aa47a486cf120d163e0938f550ace0aa47a486cf023e3d040fc808106da0eac48384dd824e3d5408f8f4102160084013802301be025406e8f590ae215b47ad8fd71ead0d8609386f31ea90aa6154982e861f049c7aa811f1e8202040fc810b06da175c95142a9824e3d547a782bf2ad9049e08f8f4100ca0db4704858f0c9e1b14390830f1e921bc43728f5f1eba049c7a1808103f20aa440b87f111920d847a8981b1e9a1d7496d83d1888e1d321b0c11f1e8201943908e090c9e0c3c7a481271e8607e41b680810552205c46486e51eba1bc47af86c5004631d43a442a98c9e0c3c7a482a90042009c01180df012a03742b78f58824f049409386ea861f1b9c748811f1e8200bc704830f040207e47ad8f430af6049409384dc861f00bc013811f1e82163c1d78f5106da193c3628721113a0eac0118f4f06c23d3423b88eb1eb202544998f4b28523d0c040890304923d1c18784e686c300bca9c836d01a21c8432786c512663d2c08f8f410b1e0ebc7a883ab1ebe0f44bf283610102119cbf443d19ebe00bc3af83d086c30344bf2836100162524432489d867e0d147a68f4b01a224ca373c58f023e3d0444e874f0046193c390811f1e825fe47a281f311fe499c7ac80950d8a38247a782d105960b5c7a68f471eba5464a6980811ebe3d0c37686e7244523fe362833f05520d147a68f491e960344c0f489d9ea20ebc3a7d8211e911c86017855509cd1b867a894411e951a1e08f8f410042009c01186868c9f00bc32784ee8d0f4e2c0838f5125e20ebc7a4464f823e3d041b6810b0aaa15ec2ba856f1eb63d5c7ac8201010a02543279273084f109c7a0464f823e3d042bd85d51eb5163e08f8f4106da042c2c785550af615d42b78f5b1eae3d641008085012a1754951458f805e139a290d6d31eb9109e50f864e853f209c74d429990622134126823f875e0a6208fc02f053e3d7c290811f29d63d5208fc23f053e3d7c1a58f490d0e0d1c7a5824d06da0d047a6829b0d963d741a68f5124ae3d3c1d5811f1e86102c0688121084e0b347a3831d06022afc2c74687847e0a7c7af834b1e92047c7a1834d1ea20d1c7a5840b049a0db49864521847e0a7c7af834b1e920d1c7a5834d1ea2047c7a186c528b50a7e11f829f1e9a0cec19e8f4b1e92148442586870d8a248a343c521109608fc14f8f4d067a3d2419d8f4b049a32f411f80db005e13ba290c11f1e8608fc14f8f4d067e3d4419d8f4b08160cf47a4824d06da227214fc29f1e9214847488063023e3d0c11f83491ea20d0c7a580d102160aa47d48ff28a43047c7a1823f053e3d241a48f5106863d2c2058f512ff23d1423480d10b1e0ad47a344e981a21b3ca8c980a89bb13a428b8f5c853f00bc3a7829500ce0344290823f01b6047c7a18081024604841b6802f1c12205c3f8925b053e3d4426e8e912ff23d14480875d1eba0b3c7a384e90019137611f80db005e139c26e429f81b6031c1a28f4b049a018414f8f548a4308fc06d80c7023e3d0c0918121005e008401380bb03fa07c40fd8f5b1e8a3d449c497f91ebe3a4414f84dd8a023d5214fc0231c120a7c2748f5c847f00bc26e823f09ce3d521e8d1c91eb108fe1e88f5f004e008401184dd01ba037c11f8f510dc2) (ReplayFast.packedGroup 6 0x14247a9407186c23d5425283611eaa139c0358f5906da0d847aa8167061e3d24068857d0aea3d7c7ab875f010a13ac36297e480d70d847aa806b0d8a5cda035c4771eae0d847aa856f004601c4035849d28823d2c1878f49049a0db40b38329001e248c4259293114e0bac20485990a66147c30581a9017501ae23b8f57010a0d847aa856f06da01c40b3830f1e920ca4068802302c224cc03586e082c3003474886c502c101ae1b68167061e3d24194800d1d220344031800f0046240c483800507560ebc928806b1e8112767a8820303ea3d6c8f08f4488ef0d84238d1f31ea90db61b08f5508e20db47af85631de50db601183611eaa01c4238855502ce0c3c7a4832901a20034748836d03223d44a20974e88e311c47ad8167061e3d2419480d1001a3a441b681911ea20d847aa80712f524e22238c167061e3d2419480d1001a3a441b681911ea20d847aa80710046156c2b485611eb23d7c7ab834d24f10db6007802302d2063c0b743438ada5c12057c503015d0c3e18783431e960d2c7af816701a242647ae875d217e4a647a3430f861e0d847aa430f861e3d6403780230ade5ea406e4361801a340214ec29d1e9d0c3e0068e910553426414fc5151eb90a7697e82011e81059e7a6810b82ce042a14cd2e31e89059e00685171d2101ae0b88166801b5fdcbf0829d1ebe5ea403582991eb20404011800d0ade03747a3874f19123d743ae832501a25fe47a286c904920a6c9a8884d060221947a58901068a3d4214ed7a900d60a647ac8101004600342b780dd01a20d3cbfc8f45068e0d347a884692fc25c42006c2991eb20404bd497f91e8a01ac0118f55053a00347af857301ba0d2c1a3834d1e923d2c7a88923109a219474e980a801b5f847a3982100190a760808c891eba5ea403580230d961b1c7a48f5f06964aba14ccc890a223d720d8c89f091d06467a081ff25dd0586280850d2519057e34d86c0815f3d3c7ae88e71eba042c7a68f4f02be3d14068802300ce0ca416b82cd1d223d1c124818527524b841d587f910024aac93687f10536058440786c51ea24dec9668f5b1e9602bc92a4161869a0d1c7a888571e95057ebfc8e910ae614342808f531eaa1b7c3324127802a5cea08fc4a51279042e99c8f5c817b166431c859c817721fc7a140af83ee51da055c1070df1004600a8010812b54947a44011af52008c0088341261500467a28e911e9a00442aa80951e92604c3aa409582f202bc05d80bd001e008c47289cd07563d449a28467012a19b4c0e937b107e1b14b5640958aaa19a2008c34b069a3d244e68f50801f008c0138021005e047c7a081271eaa00447a1800f0aaa159c2b2855f0ab23d7c7ad8f571eb2188429891d112563d14ae7834b06820d347a48f4d1ea20a744e68e90801f00447a1811f1e820db40858021004e008c14c8f5b0322003c04a8f5f118e15fc06e80ab1eb2411c99081011e8a3d3474881790b0902ae0938582812b049c7aa82a91e921b3c14c8f5b001e0a7c0c8811f1e820db40108027036207cc7a297f92796605c748400f83220aa47a481271eaa047c7a0836d061e02541b08f5f0d9e003c7a8833f068a3d347a5920712463d6442988a128f612747ab91cb1ea5025606d819105523d2414c8f5b024e3d5408f8f41021602ac04a80d11eb23d343438341067605847af8f4b10521b3c0af436183220aa47a4811f1e820db4085834d068e3d447a581ff075e4c12187c19105523d2414c8f5b00223d0c08f8f4106da042c3108f57010a0c3c1b08f5f069a3d440ff92ec86c300447a182991eb618847ab860b03220aa47a481271eaa1b3c97a430f81b6064414c8f5b023e3d0408580ab012a03447ac8f4d0d0e058441188a7061d0aa614c8f5b05520d0c7a5808306da0cf47a680d1023e3d0403283491ea207fc40c88ab061e036c011866a861f00447a181271eaa182c3108efd1ead0aa61b082a88323049c7aa811f03210aa614c8f5b053e049c7aa811f1e82008401380231eb24f2c2b88f4501ba07cc0808e9102f2175c14c8f5b00223d0c0938f55023e3d041b6810b24e6021427b8f571ea618848e5429f8042009c01180df012a03742b88f5885330a641548f4885330a647a681271eaa0c3c7af86cf053e047c7a0802308ee11c426e83ab075e4e6c7a8429f824e3d5408f8f4102160cec19f8f4b1ea20ebc14f934c88ef00440dc8f4288e3049c7aa830f1ebe1b3c08f8f41040217741b681b0861f0a647a6811f1e8208040938f550bba00447a1836d0216008c1a0865b118e4a8c18783ab075e3d147a8847b0372116a187c2991e9a0d0432d811f1e8208040938f550bba0db4085927302f25c241688e908533047c7a08201024e3d542ee836d0216034414c8e912ff23d1450d8f5d061e3d7c463884324e50c3e068811f1e8208040938f550bba0db436781b08533034408f8f410402049c7aa85dd06da06c43678f5f118e047c7a0836d0402049c7aa85dd0216516493941b191365bdc2724011824e3d5408f8f4100ca0db404081f905523d242748f4d08e2034436280111eb617742b288191142358a008c30f1ea2009c2748f4d05320084011847701ba00447af82a91e92047c0d381271eaa3d0401780190362157c2ac93091eae411c7488f4511ca0eac2c741b1861e3d4401384e91e9a)) (q (ReplayFast.packedGroup 6 0x15cc2ce486590962134402886512a61cd49454d4b9aaa17fc576490d8d26442448683b09a031cbc3948cc7868e1d52660c5ef2bfd2b56ac9959515aa17c46a54cbd810649a2644c103048931f6bd293b48773055c1dc4c7585f6098a567c71d2201102e875840b21dd2afe1a482ae87cb0f949d24aaf88620fdc1d087810f812a863218a0695171c749ea4a1fa4660ed250dc66d0bea1804b1a871d0e662dc23b3c6910ece52ac39549cd88824ada377c63f03da078c217967e8dd30aac37786e904ba0e324c0c4c1097e345a4abc1f3044125260c0936292671f8c3ef8406922f158cc13490780b64a3c26b4901a76a139a47fc02d006256049ff84d691f3016c9be48ed873a5142473c7e3299d23961f4948c918f15b429848a183024d8c92e9348913b07a402981e69137016402a81ea912f608c997485786f650cca8e4853a76a13aa421cc1d185d20de39783210af24b02419cd0d1ba1200671888010e261c346e948019c6220046eb465f8cbe590a407c775240120063558e312bc91ff601882fd068e247a3a7c3f92c591d369f986be8e430bcc21683208cb7052c32d46f987ce0f5a379c7ab0f851bae9fa922d23dd1b9e26588ec87c71f242a943a586f60f8c0a283a48dc310ec0f346d78e6636ea027c059009e0682343c43705025cf232dc28d001d193e046857728d105d68188ff902ea3c3a308c611234a1d7489d461b9a5a1ce46d746118eb61d7c89f458f8c92362a2c1c6451b41159639a87331a55156e6bf864b1b4d15666d495af1b7514863998d968a3f10a424944e99dd21caa26ecb0f0e6a2b3a25dcaf1093b1ccc57a447788ee3f4c0c18ebe88ef05f40bb8eaa88e31dfc3c383d6884f138436b43df8fc610d49fb418f8fc24404a2782bd092101be037818e87a3544c63e43c987060a621dfc73f2d9d0ede2d3861086db10e49f2430f8a5e1ca214cc42f05310bae1db85d524710aa6b9f92b105d220cc0d7429fabe6066a14cd401053257b214ecdc50e66373a14cd6632ad109be3998dc4847f085c334419185e61cba0b3cf930986058601986a905f60566294872e8217130c2e440df885e5b2a068c285213d030e1a6946a815f2a2c557844708922a8204ac10d075e2142038c7c924e901ae21883de806b015c44540238eaa15e43974011810e10bc050937e801b148c9e340058a865212000c0231e92606c0068e91000a00040358f4d02120cb40088f5f015e3d52011cf4f000201ac06192f71eb20ca47a6800d1d220b4c14f401180020cac7a883271e960cb47af83291e925fb48de400180d601c4000800d021601ac08480111eae008c238401181a23d0400685630ac20042011c0d11e8201ac00685590ace15947ac904700233d7c0088f5a801f0df4b74400182c20002002c07100d500060b38035000a3d24000806b01be00341378e90800303447a0806b01be031c0068e91001e008c7048083010a0204058800100123d2c7ab8f4300ea096420e87f9284e21fc410861b02b2309423a9368800b03440068e9128b201ac06f810b1e9a025423387fd00d6037c0068e9100ea059c0008004812b00d404a800502cf01ac0688f4103e63d14038c071208d00160858f4d01a23d0403580df0192003474880631026494448b884d000a0a6c27086c524dd02560688f4100d6037c0068e91010602040588f4b1e8612ec931403581a23d0403580df001a3a447a881ff006a3d340818f4502f20254c19803580d6037c0068e9100c603447a08f5103fe064446788390ff2059c064823f1ea600d47a483af120e0bac36284fd0cca3d5201ac16701a23d047a881ff001a3a44031806b01be064446787f9047e3d4c14c803500763d1c128806b018603040068e91001e00cc25282b730223d5214cc16701a23d047a881ff001a3a44031806b01be064446787f9047e3d4c007802324a24b8c7a2829d208d08fe0068e91007a0a620c8c1671ea203447a0806b0186003c04180850002002c7a58f5703223d1c12996d91ea60a643fc926d047e42fc7a4429980d6037c0068e91001e008c2848075208e0a620c8c0d11ea201ac06f800d1d220aa40c88f48855301ac7a8816705523d14823800d1d22020c7a580d11e8246b40be86c5001a3a4400480d11e8207fc03580df25c20d843fc8801112e1fc47a792a705823d7c7ae875d07a23fb2154c00d1d2200040688f4102f24aa20b3cf5102ce3d24154830f1ea6003c0418f4b04b202147ab806b01865b647a38009075603447a081ff01be0034748945906c10a760068e9100d6032414e436182b24984970430f80d60034748830f1e9a041c2848f58861f0aa400483ab01a23d04035800d1d220c3c8238f4508d24b1a187c00d0a123a42154c0d11e8207fc03580df001a3a4403188cf10720aa4175c0d11e8207fc035800d1d223d6482381071e8a3d3423492a4853b5ffc7aa85150a41063e128943482cf03447a08f5103fe01ac06f800d1d2254940b0c42701a303447aa800f00463b640b440d1801e008c0b78169031e05c41d5806b01be03240068e911c1201c47ac9047020e3d140d28f4d078e0f0c1e483bf1e923d44ad1832903ea1b144c04071801a144c748406b86c23d54038806b0af60a747ad406b80d63d641b08f55001a3a442848f5301771294273407180d63d640068e9100e2) (q (ReplayFast.packedGroup 6 0x535621694d4abc7130c2658160a9e30bcca78819082cf00540b384cb1f255786b2d95c981f20dc2ae0d5c1083a4f32ae3c57f0cd1570629481590e5a1a849bd55b3885e5412ad1c01528b65b740194161802a13549e681c102c156563c49297802a4a5aac9c0152bc1563e04c93e4877f0b941df474d802a1d32a8dd51b03d90d8626196bc81d703ac1b0558b802a052cb1d556d802a4f9417981910e5a1e1490180aaaad3045c0b4553d8fc6090424952918fc610d4948436d829e0db43c385c6aa631e1c74b53dd8c624f728c3d6d70efe3a5a8bfc42f2a6144168c391050d9645faa92c43f2cda46baa90c14f2ab952060f3948103c551de13293d4a07351dc81c44db8876136aa8ec14f087217243c383a2aa271a4cac5550b8f0e516ca7ec2fb0849538602d958ea9ab0bcc4ec84230f0a0e0c10b928327b1534e5cc873d1a71296e3888dcc8c33186479d96bf2339277e394872f068e277a30cca5b0c323cc29cdd1f32815402eae48b7b0bca2dba010c02f00424d04805973ca08745848b484fd1e252fee044904297eb2fec9cd8bf49f4b534c7d780f31f49534e07280e7225553466a98ce70bc633727bbc07f010a3dda30ec61d0aee5932a5ac8a7122d52ae2f08d6aa91f032c5228460a4cf1e64933547ba366172a645c449191551de2ea85d722f540ae3a09520a04f40ac2349026a8d71744817545b8b6a516aa34c2370c761b82a2dc5b3006551660ff97bea89f1a3c1058684a87b1a6ca19d2a91a01506e38e941aa84f06442bc93d8a0831a6c820541d8c0e17bc5745417849a0cbc17453f79fc65a249a853f18d520bc439553eba35a1caa9f2c42d2f154f2e21b94b499a7179466953a98b6a04a2763c08b1d8d4e9e2ea8ff2a74b31ac2708c58a743031406c859ca73730143288bea9b8b53f46e253938f1e4e4a9cbc429083d4e0e8b8949721f5317e1a29796953b2e6c3998ba295234e0c62f8a9d0bca2a4262fc5e70bfe317a9c1ca8f188e17cc629538188ba554c9f643c5aaea0f129bfcba117461c0c5cd5369819e14b4314862b27121e0c39853658f061ca29b1c1e303da18d4b285351807203a40bf8074a69b041c2ce4f9b810601fc7cd534585e65b3a9a0c3e128554ce63c385af0b62571c1b652e5a5ca41ea998c5d10baa40da997c7810f0a1bda986d30d1a761cf45cd530d8e765f7a984c26525694c1617886a92d154bf603c82d8a5ef0bc413152f592021bfa95fc1a7257d4bbe3548262a5db1e7432487da943f287c2365221a442184a973c73319ad4a2e399861aa4f7254c93d928a992b325465c52e3802e5cba96dc73319b54b36626873318a14abe22092aea58f1a6436052bfad8611b2942c8212d5d48d63e887cb0d0a1a3c32192be905315e429848278f3610fc1bc948f072a492c435886d10ee4a7c44895792e3a11b42358329246a044c0bd80ef02b6209c4148709250944368869229043221ac34491b72bc54afe10c97329fab3ab40be8fd49d4305ec75052af88da4afc95d4d3d8e6a1ccc69e52ab992e1ce465c4c958e661cd464a4ccb99961cd467e52a98ea64f1a953c05d0d724c8a433c275050600ca1adc0ef06b6219c11150cb84325a0a5d4c44708822ea25dacbb51785429621f971c9fcb3f94b5c901ca1434294850875d219542963b2875b21494a963998bd8a5471a6c949c71d20792b26564873315994a36393878886630cd419890eaa4eb46b4157834b2d9d0ef61de845ca07f099481f492388825b02413d71d081a3fcc4138922a4df112495b5269889248e2933c79b0f2a3182931cd0d1b7949862c685891a51497609b8147006540260f890089ba704146e9490d8e06243292ac17b2fad186627d86188a4b18c4292525184164e82863c435218d42febe5967a83f71e0c85f41ad83f606b27acc7771eb1358e0838d629ba31f8c6e84e918fc63a42407c639101d1bce1f886f28cf31014a9645498cf2152291dc107273948ce1fc97a2a45b0634b804a178ada285a911c1772da108b61f4822c803f00ac00f4cc18f623302903c63127e1474603f9714838708340e151cf8e3a4e9a8dec6370b99462608692e68ccf15dc333513f885e4dfa89dc3872c7d44062ae95c0a17f16ccb2e50998c76590274ac63f26c9007e00b801e99831e5474a4add99822b72823c4a5095e172a80fd1f3133a153a762c7290e5e15f47624a9f953e0b8280ac0592475402607182209fe707e4b964fed832e5f327ebc06503fe205a7e9c057094e150c26a4fa9883a03140639651222a0464612447d841e5102239c47308fa1f4a7afc17b20113aa63bf8ea89ebb3d7428084f909e63c927aecf5d0a1a14147964f5da312144c7904f5b8c6e1f7c3424f598efa1e1442946a3829a04ec3514aaf8fc22aba7abc43f1e913d5643d83b49ea710d41b7823909313d463d49527056653fa7a7d1df0ae2031433448e5886a23927a6c2ad04c53d2e3ef87c09e930de49124f478f3e1104965950b0fb5048e31b8f452b5605a408b81231d2d3d16a6a93810b8d3d0e3f1863b086a50741ef4f41825656ca77ec74108bd3bce49a87832e913b66155932e9d5736ac1914e9b8f521a6438b96fd2a7a54ea748c63b203d38c631c93ea9c1310143e24dd38ae6030a3a6c2790e99374631b94169b7710cc1b493969aff53442cc86849ac7) (ReplayFast.packedGroup 6 0xe74b7a5631887258c2a47c0cd291d60fe74b8adcb07b17bc2fd8d54b0770a1c02d83a8b0731e1c085813caabf5f2caaf48f986fa1e449be88f9050e003a09ec37f027a1b9cb1c413587f258e409a5837a3663a5ab42c23d0c765a1408c9728ab27050c31f86e0826b04d40169592b06b1f2c18d57e5837a4fb2a12c15713e10c6618c9424834b05acb7785b11d2d068e0d181a53051334e66997e49897312c2fb85eb188d60ce2fb85e517d53d0e21983691e8560c62d79410834b069408b81a2b05f2c2454b8447157160b61079282b05701642e653f7a6963712759c1b900653a9e7538eb31b1306d417c80dc99a332bc3228ca89693183c9fb419b841a07340cd41bf837e2d2431487872cc52d260df862a964f2c9c5a4455b8ab619246c44c9b99a210fc64d4f2d9e420a1c13b8ca69e4310e49d983a9029658e2653c4392b1658e41d1436d994e17cc554427f8c7e053cb35836d0b8e16c413f49db8d325a6a3a7c2890e9d121e24389db1e42141c796563dac7a3c3c281915cb04f36cc3228d96b04b1e543ec582390d621dc9084d39897a34e2c10c4c72c514fbe21d93eeb03f03241b8581d80aa01640f6581b844e07b2c0cc69929fe1294a9d43c185c60f0416e57f3898e5fca69fc7151a7d5fae38093989a7f1c34beb87010d3640f4bd493992fd65a4ca6397f3099234fac0bc5af302b16c4c084b238e6e2c8a5ecc73d17b15fae38a97ea96c71cdc39a8b6294f71cdc53d57ebb02a5fac3868d6eafd71c34bf59815afae1c049cc869b0f5a0aaca7f84a52d2d485631d87e32429604ea2d8624ae7b0a24b9e5811851609e4019580f89261a249c5868e8b37031c06d859aafe71a6426797f2b017562c9a04d1d8bee179468e4bbb977611045e4580987d211540b283d2a66b083c99a540f8992503cba45751898a1aea9ffc6c3098a4ffa42bc8572ea2353268acb710e7a34529efc12b27be45fa565c7391595601e31787d2b0030064053547d886a51f26e2cdc51b495ffe44e80a72e515ff6130872caff70904b55559d818a5672bfcc05703d95fde3c785ad0f115fd602685caafe71e3c8d98c38a63b115c22c80dc82a32a0498e413d82a204f2bf8c4a52a715fbe31e97ef0b8e1714261925cafdf18f42d791b324ba132c2e657418cd208443154a81ae82171a53fca7f0bca17fc5404d4b9a9617942f98adea49b49346c7860515d949362f5924cafdb1cec53657eb8bca3662bebc7132fad4f7e9ef9110afd31cec5c057e59aa217fc57457e3afc6362c2f98afcafc718142f58ae8827b04f401957e1a3665f7e92e8e968487090cbedc3e706de123a28fc44d0a3d215e2f985e515ad0e963d682ab07da5a743c883a510ad5a761c3969ca8474ad4a1192caafaf1c54bdfc5ef1b255ed61f38e90af6719742968624a75306ec9d457a3827651eabd0c75d08d53ad622683e71d695e7689d964a874b0a1c1d24b9d8e6e2e72bcbc73716392e466e0873717215ac621696b0af17069ca2b574b82561722b9dc3ff1d213d0e1ff8f42ae5f0bcc211554582e6551232dc37d0cb627640dc9640ae5b0d3caef571d8c721a3a99cd7cb26715c5e21d9715814a19040f45711889246dc94f971124715b1e0ab96c6ae23190cb8e81a7140d5c2e31b9200ad475f2cb5154a9ad960294b6f4f438fc652a2748c23d29463d0c748570985ca1cc2b82c3572bbd1d4e3a8875301b95c0626884d7094e47b2a74c75129d215d49e3563fac7e4f1ab7bd70f28f55bd68d985c6a77f031c9df56f386c60dac06e56ed840e05b2b74c1b506c95b7e31f8a530b8e16c4a8dd51b03d55b2e31f8a530b8e17342d885af09aa5b2c02b951aadbb21fcb9454e3a9c6527ab6cc14f2ca55b4e9fa922904ca04aca1756d1ae1a1352b65d4e109a95b0ea719206a85f507ca1784daabe710ecaf956bf80da0b62b56c0ff00f5552eb2b954a853f0b3c14f56a38c7e557e0a793390b8d542ebd28900a5eb1e0c3c392f4a903083caaf50998c7e42649f18143046e5574347868900ae151c1739480a60f0dbc9834015802a542aa3dc01528f53b1e00a8ec697f700545fd545b802a516a80ac01520294ce600a933890cf0054433525d802a49729b4c01526d10f1600a83c4a70300549c04ec5802a3b12351c0150d45374e00a8dd288fb005423e4f43802a3d0a327c0150c9d23fe00a88fe90af005442b4011802a004293cc01524f100d600a8034a86b0054a1a568b802a5b62055c0150155030e00a80c2ad130054bd04c39802a30e2b43c0152f394fce00a93f2a60f00549835359802a4d62b41c0152e2d59ee00a96deaae70054ab94365802a0d92b36c0152d4549de00a9276826b005409a513f802a44fa113c015044d222e00a888a85230054148538d802a4e32b14c0152c5158e600a9638ab9f0054ae754bf802a52faabac0152ae9554e00a9552aab70054aad53ff802a4ffa98ec01526393a5600a8e94a98b0054a6252f3802a4bcaa20c0152881517600a945ca7cf00549f35389802a4e229c5c01527154c8600a9320a6170054985427f802a09fa06ec01501b900ce00a8032a36700548d9565dacae0f5ab20d29727b158fe8f986feac770f0cb7655ff846e5bfa862c4350c824312af9c0a50641579623582e5069e52f28cbd1d90e51464607d8598a0ff465c8c8860f20fd)))) (q (q (ReplayFast.packedGroup 6 0x1d3c5b04843908633a27aacf5d059e4632641c08d1e5a129ca8e8ad4983b1e843ec8f551215210e4218449183a320aa38d84b1aed465617c9362a31b540ca38919509f2463268acd150e721cec5ad54718a0a13cc8ce4f338a5e12da69ecf1f230613f48be4d3b8e66587a25ec7351a750e8639987391a850526c4f84bd1ad5051669e8dd8826b05241d08f33116e051409a82770d4e61e2614cc290bf647deb93961d0882111c60d4149829254c21d0c28728e10cf6171833d05bd05161d483a1028a1e1c3c08785313927be04580cd23ed253e4f7894eb0f31cbcc3c8728897b12f42608d3ab13f12fc2608d18b13b1e4479989deb1371f243e058999e7629ce5398a76b12f1c0c5874fe59fca1cd43998d3ab12b1e0cbd691b2b12313c48bb588389f613d48ba586fb0de620a564cac90e6a1ce4582588d8c7248aac39d1cf16c161be38a8713160960a639c8733188554c6a9883a2b04f200438f981f9e3e14048be5649a95e2d82b1cc0db303d57ee79094ef01fe0c8aa57c37d2c721ff4a57555f818e0bf2a69d14309f6451aa5bc0d7018a0dc2a57c78526c658e2969d2d31b65156e2ad85588e6315d439851f78d4e61d48fb8754a6c7149c39752a9ad3e4a5a931d6490c4d47ae35092a9311945b6a608b609fcb350c39c8dd69fb30a245b04dc58f921234b944db79e2642cc0bc903496c336dc39b87350e662d826dbd4d30e721cec5b2455b9b8a156c381934b304d156e2ad8db70c8a36726e2cfd90e0637127ecc55b1b95368e2ac916c9a1b02ac93c8728953b2a7439b873b1bad20ce686883324c619146d142fd85fa008a79dc7370e762c12790d45f00f601341d44ca7a52e008a146cf2104f60a34653497392e60fca79bd33d11bd34e669c8d689e5312fc2608b5a9e4b524c94b49c9a062451c1d790f692e761bc26b46838c1e3cda24acfe502fe05e47ec43f387e6145c28585111e4911d634d8ec488632724341897287eb217468043f387e614342828f3a87e73ca4289919483b757ec5ba85fd14f101ae21881db07e601ac1fa847530e60b1c16a94ae88eb5e54a5b406b87e63a4423a83f303b610c403583a907460b1c1c084950932123c0389829155f067ca774495846a5e5223ac14115d50fde03893630929076eaaf87e107ee1f048f58aaf059261cc21887810746076c3c884750921557e1f998911d222baa09ed7cb029e04f2423d88f2abe1342139c04106164af44238272b12716548f9856f2a9162460a09584b11f18fc32084d0ad735ae4765588da8c21cbac45c7af28696226b2b83d2b0ff1e044ef4ac7b0fe2bf42c48ac6b10f47ccc42d467281561eec3d8eecb1072c3c3888b06b1035af4be191b2b0ff161c2c68acc95d75554575587d8c7a1542930c55924c21634add4f33811a149c09a4ef982fa4082365cef90d921b2c8b14ef9a1e61b1c87e4ef19e663bc43638ef8b0f743cc27e90f68047008c3955879868e0bf2c3bd87523b6008c35391f6b0eb1cac396808d252d61ce21883f70fc21262a5bd1fd075152be1fb94b70f0252bac38c05b09ad3cce3648f328a8b15142685033a29240cc1d790f8b0d7519c25b43f587ea61ac8f5586f894a237a980c7ad260161b62b7934c8c331b8c9da91f71201121e2438618b0d70b3c5574973939225cab1ec5710d113b9e159953a9b1b36546d886511bb52bfeb1e9042827b130c09e4aeb95fe180c2f48aea95ff2bfc2f88d8c93c32784773577d899216522c1c249106e5df22acc5830ab161a6325915eab5f161c6a145599b16373c32885588b0756bc2c18558a53b036c94e5867842e08fc06d8464aa5f1ea41fd952eb0cb133c0a693dc91a7234c3d955d5a90a5034aea868cb0c3618466b58638c0e17bc57258618bca338aa65c1432995617ebe18a41126a04dc0a393f2983f4ad460f585d889241ea34fca4109921a7c147947ab0b71ec43f258598e6633baa26c5a32899218e21d878d0c6a218ac2bcd6d0bca365ac27d13f309e00ca689c5fb0bde2f7a64ec5ef1939343e68985eb1a1d61562f78d50962b1cdc58a5679b022427a0cec19d21331f2c2179098a99708dc31d843b03da027ca0f93e3299655720ced48b0c7608dc9f1814303da079caae942d099e13240ce91b32d2a5d9cb3c413d827a0e8ac29cb4f0e6e3392561c5ef158561460a6813b27e5613e0dc94812701613677a888b2c5d591e06882852c8d612e39b8b76b093133cc104bbb97763012bfdcc710e6e2cc219ec33d055d5f1e5bf96f18e6e3662b23c31b064646b4b78412182d605b40909646aea313ac25785c4827b1e1c09e465b948a196a010c439004123fe01488feaa2302cca88427faf9609faaffc7e32ff553c631d95fea4a310b4a784f77820a494234ec69d2ea121960408f76821716bc08542eb8f3e0baa41bc32910c90fae41b872a831f0fac0c7409580ce0252b44c405033d21460338850844b03a41125189810e5a22462c1fd118900e601c91889ea31c5c7a848ff803623fa44bc3e7112d5446058951098f303bc63c4167a942059ab43d67f27c538ee28a8e3aac6b5f1cb435359810e4d62024c085009155ce8059634aab35564ab9429185223c824edc71913b5455e8ab916109e245a2c21c6073085611e8be8f1f09ee45dac22c78925be1704b5258438bde2acac20c277050e) (q (ReplayFast.packedGroup 6 0x10dc38f839b029e052c7f6807b2e02030406495eb2a060a0459284ed196d0a060a58139252e10dc63a84872b15017e641813507f607ec38f806b148a017c143828112e657a41cc88de850f10e438f8791001e0e9c3c2897311f2237c340941f108d017e21c8c830c762914aa8813507f607ec38f879100be0a041d3878507e61a04218941f184a2594b8f8ec480bf10e4641863b148a5544035813507f607ec400871f00be09dc14386ed309e11745928eb1275e1862376c3f308621a9c376405f90021c7c007845d164a3ac430c856f00bd291609a83fb03f61c7c035839d029e052c09c8a4530e223fc26884ab0a4e247c3978d012a0646b42b982dd309a4e72522c139029604d41fd81fb0e3e27bc1f986ed086123e64b2933d0e510e6609a839904ee07ec64183fb0f22291447c970f311523e652286390b2214f468098410efa23e24b9c45d164a57a4c1346ed92ca15bc68046199e3e45dc284918286ff036c15741fb990604d41fc837f05ae0b2c15f863b087253bc0fd81ed074e5544115823b0ea64cba0fdc63b087253bc3c8804d23fa0e6c7f6814f027201ec0f4868d03f6211c47f94dd23d907ee927918d29b64f1c9dc84af03f616da21bc43706450dfe1bf8281087234e41d38781001e320c31d95510c3225cca7486ed09b6507c11596f292e70dfc14084391a7204d4007861905a6136c376d6cb09a10dfeb51861909a234e43768c830c7610e43c886a1070225cc3fe837f2b86135a4b9c00f050e25ca69cc13507f20fec69c46ed8c32320c31d8439026a0fe41fd82cd1a72554400783a70dda60e45b046ed8c760dfc2684381a65a1a049e2437f87020dfc3c284392aa261e42948e928c33320c75b82810c321bb421c83a70f0218ec3c894e907e61a04612941f0b311bb675b82810c3210e41d38c830c765544140813505a6136c16087850f0210e419180992c7e1bb4b8f87528ddb1e143c08f2d1eb9186675b813507360a043c886a1270a1864218916d2b164ed425686eca2db1a8415292f68c334e14350813902960e6c14084390f220b4c19184db2f36026417886191eba5c8cb8f87530e513f667ec8b9a80bf10e41d3863b2aa2017ca57940d264e4f1202fc05f0142464275bc13507f654841fc8eb68ddb1bb439450ff8e6e35d27ecc7371bad3cee1408a9c9e5b1b7cb1f4eb79d6e2a72790c4a70e513ade0ed86071e7527ee2e3877f13f5125624a96b91d6d3a4e21c8e9300ae546a641c13507f60fe46414eb1b08e3ac478b850322e53ac628784f51e3104d621c813497232e44753c73b0e662e4a63fc2071e892c3eb8c816d040e1a224f7c6a902d5253eb2d83708deb55f48684419ae0e1a221d1c3a30892111c63f43a3983211046154319b12a172a14fd36b0aa105ae4f792968283516c313413dab062c3ca8d4135827a574420c813d2ba204d41d1814f282a05ac09e81411e5a22dc4a741418f5e4ecc14494150f224b7c25a953116c104d60b5813d0f0a5eb4796801d0dea48cc0a0962d046e0a7c09a831927891bd63c297ad1e5a00747538281295e3f6218cc319014e5a5437a4ea7827a5744b188adc9d270e04a8d94af2b062c3e05380c510fd05ae09e8f2102d61066b6c837d1df62b721d4cb0f0e6e29e20b5c16b0746053c77d813d1e422b720b5c13d0c7605ac0a082372ae105ae0b593851e5905ae09e8f210c7643fc0b5904715b905ae87f8ea7027a01ac1d48eb1056a5eec1a5802b070205ac22e866d0ea24f9c74980af08323c1c281914288333c7c85e903b0832401287fc13d1a723c863ef952e9d4f04f438c829f1d4e3cb400b80c1019e5f2c79084e709ae3d7445b8598853f18ec0a0962d046e0a7a753c7191d4e4f2c00e802b2c913a9e38d8d39829e2b72611c1bd0c6a16cc297862a9303260469c41d181b64d3a09ec13d23f20a24522837d1e5a50540e88487923e2d820e8c13d148a0df4a0a965323f20a2403587911846540c24384211d4e07440e6857322d9308ea968c229eab4b546e74c23827a0df477d96d9184507460e88420890f4cec1a6934e827b01ac09e8f2d239e1904a4c413d827a247c24344b7b1261532243c13d090e12dc258872899d31b2436390fe8deb031c54f4487827a1a9c39485950dea129c2438f55050248ccafd4cb7996e620c8b9850722f132de8be989123051bd609e86a70dea23bc2538031196e0b3cb168f212bf6557a65bc5951eb923be38d88ee8deb129c674813d0dea32da7aacce916c132de2ca871f23191bd625386a71eaa1bd4acb8cb69eab165438c8cb70dfe0b0c7ae4cb78f023d549d9413d80d604f425b8cb70c82473c79684a52a6132de65b8f2d293352644a751cfaf92553265bc13d196e12c425b857d2a5a3402674c28902bd32de65b92330f2204f425b84b1095e61fc77d4cb7827a1294a8e8c22896f02342568f2c827b32dc25b8ce9239e54c4c1d813d09ae00c401784ab30f20a04c268d6309b554c6320969f2c26541e7968cf98d4e1ff63fe936299d301ac25b87e52a0d32de25b808d0a4e3cb23a7ccb719f210fc63744b799d2473c3a79531282a0a0425b963109a154c6c398ce8aa07031c0648754896f1e1c3c284b699d3320c3a78ce89eab16544238f5499d33bec3c392330f0a1e44c3f44b7896e5eb47964c83ad46308a3a7cc832466) (ReplayFast.packedGroup 6 0x94245869b02be10ec2f980d1241e0e34907869b0f1a120a245c0151646122c3d8886289171ec400a815f004a258c007878d216a0344ac0920f22d90efe17d9628802b0054591879b11361ec43f287b311ea23cc43691b70dda2d2c06f83bf27ea427c5ae848b18412d2e44d879b0f621ecc47e889519ee46d46b297052ae51bb644d8b230f6200543f2878d2b66427c1df879b0f6623cc8db88f510da4fd45a5837b09171e6c3d988fd112a23d44418bc2802b10d40af869b002a1bb484f8b6907ea34cc75880db01920364aa79581222a521431f96cd24625ca46e2806d09151bb600a8b2302be1a6c4b1909f07ea036c01182fb3092317c80543f78372564200ac89b001e2c8c21a815f0f1a541400a909f16d20fdc31a879b0f662c4c873812b2b22069c5db879b0f661bb447a888325620dea5dbc79b0f663adc47943f7a13e10d434d815f241e560417e80c701b60d9ca1e8005094e222cb52805107ee122e24582d8802b10d431a815f12c606f461194e12aa6005414c4b2396461e3400787b112c6057c34d802516b62edc84f8c17241e0e342414c17a12e60825dbc89b0f362c8c31d87b311fa22543c6843b24022d6c012869b02be258c00787b1213e2edc9078bc1080e591c558972d1a952f061c6823722ee1ebcc224bb7b0ca6082591c78d242a1a6c0af8b23001e1ec45db909f16d20fd475880db019256041b8819d080e5afa5dbc89b0f361e3490a87b311fa22548988d53307a57e4b8287fc9647003c3c6921512c6057c5ec879b11361ec43d988f510da0efc914812b14a643921dfc89b0f361ecc47991b711ea220c007909f17822edc1df8b229783305c1df8bc0a2ef10ec31d86e1278a06ec8b6c09f0f5e5c34019513182be133c26389632aa658a434d8c75213e2da2872c78d12c6057c5ec92150d3618ec84f8b69241e560417e80c701b6596ca1e94851116014416c8407046e01c40f186210d112f0e1df8d0b2a4a2e921dfd4a7077e5cfa5dbcbc3177e0eb45db4bd9a42a18ec21781bd18465384aad80150cbe4e02589cb1317b22c7a594c7370e6a2ca2589c7350e6e2c4a815d24b2a7e0ddc61350178c0231b262fc73723692d8e2c68b6296d31a6c8d692750542008a5afcb5f18bd2d8e2c48d3696bf1cd439b8a4496bb1cd439b8b6316ba2d7c8158b6897d718045f54fb9885a0bcc1f548e391c64e521adc32b08d20d6a79dc2f127e24dd43a885309e67210c2708b2697d717bc5f54f2da4ba294a78fc20702dd3ade1bd816b2e22351439e8ba49a670fd475880db04be008a62fcc5f0e7a345e3008d3299731ff439b95f898bf18045c94b4b8e6a2d8c39b8b6916960eb45944c43849220dc0304c21996a17a46554b5b85e23b425a9c753061d2cee3e981ed046e1f92241c7af090505960b293fa954f1f8cc03489b8e024f52373c5ef10850dee1bd8b3b0e6a2d12343c099238118163998ccc8be70bc41f544398c7a524c8d9442ba4ae4a54a0b43fd8d4258fa1fdc52301b90f964b294eb0e590f8644d9582874b0e9468b873d16e50e9639b873516b50dee39e8737192d0db63cd8379292905ae599873d188504d609a836c82971ce468b41398e721ccc64b41358c0a17ac553406b80d618142f58a6c80d729c42f98b7a804332e45b387351745003e0b58135004210ac007868707c25cf4a968a9c80432d4c09a806b0f220084007837b0f5a0aaca23930102ca523c23083a501b60d3497a402196a604d4035800f06f61eb415583d52c96523c010413582960fec09a837d23f2594c00783fd02723ada13fc73303f504d60a583fb026a10e4007868706f63bac9a083e50272317c610414b829610ac007973d0d0e3c7a0a5c00f07c21a1c13f814b026909fe0b5813504fe5f2c0a793390dce10e40858f3b297d3ca626686c09e3f05ac54e4eb78f56592c15b87c2990b030403d4c5f8f561f7c3df82b72c950a263be877f18be321209acb53026a1a1c1448b609d630bf406d83f496732ce46ed4ea785460a9c17e4d399a7200ca749c15f16c1350e395872d0d4e14c265cc73d0e6e350a42bc3d11591017e02f873310ad05ae0b582898512003c1f08cb889074b7c2414e85b112108269cd45b1e6532e61bd93b2996f0a9c642d2c52d02189a187d87501164a5c18780329907040416c48b7a5fa03720b5c00f16a65b9c0b547fd8bf661520b5c16b04ef215c3998cd282d73bac007414b86f64ecc13b9341029604e461088b702d61ff4c054c2f8afe3402546cc2f0be62a32610c43900d619048e79506973b1ccc753873b0bee2dca5a0cb410e661cec5a24b4196821cdc65c4b5387c2003a30ccb530e6e18625a9cb550e662d4a3a7c74f18423212592d5b919d529163008b5e92e71ce439d8b4a908f5914aeb88910e7e220c74296ce87f305ec236400f801e04d41fd83f904fe2b72376c7370e6a2da230cc73b19f9121ebab8ddc886f2e746ec43a7818e540cbfe439b8e762dda1ccc73b0e662e92143c287030a05ec76042879db605f480b42818cbe0372139c41f08c6107c107842483f71cec5b9405f99a65802007cc830c7610e409a83fb03f6200438f83f900d60e3c02f94ef05a20b2c15f843705024f140f5800f074e08ac11d845d287201ec02895211f262c9487291772262440c7dc830b04923ca41394281a9de))) (q (ReplayFast.packedGroup 6 0x3d049928b3e889f19040f394812cfe4d9a20dc27f2f8a2f0c32084350f621ebc543844f083656dc0f3889f0372329a20dc78f0276053494b802305f6106c548d1b32b292a1e232843d1786190421a9275150e493477e97e288cb09fcbe28bc30c8210d40a18a9123f2079ca40809b168611940dc8f2524612d0e21a8bc30c8209fc0a181e7113e47e423281b9089e3c940114465886a2f0c320827f0286079c44f948115221194b3f834d0b96150c3964a8791e621dc47a8b43150e2ec45f78f49177d2d0e441886d0e763d045a14d838232360a13fc6ab178609fc933923ca4eb4aec3d991038f36440a933c4350c8208d4aed924f847208a40528369216a52f417680dd0a46584cb17966d123e51d291ecbc304fe02943209729247a227c925c369297948f65e1827f014a190491e4bc197824f9291ec43506d242d424783ff1b5548ce48f872b05f600ca918c75307f547e609f95b6a39f10d43c296670d521a9c008913f239e016c48a51cf8d521a9c3c28641272e00443938550a38314a4af643fb8e561ca417c83faa36b1904294951f1dbe06fcae34b9d8a52547c8da87531a0109fe13f8b9ca36b190429481b70c51465608b95a084ff2f0c320827f014a08f421a8f431b5642d213fc5fb04fd394e21a83ff1ca53d069028f412d812f0e61c92bb11ea10d4546836911061aacc148bad253609941ac8bc3063545de8bb913e951b1aac5b042818b5a0a021f5ca8d07d621fa881cc6f0bd631822cfd4c50e55059e2d694a10f1e10a4a0293cd154e167c0e091df01f6059a61fc4b90d65216e8be86cf22050db63cd87b311e621dc47a88832a8210fcb5991af06da5da43f9941702e603bc42d883f12ad028e21682f306b21c846a580870146554caac81d1187d46463998bf8a3131c8480580a32aa5460e1798272a2ef0becaac459f8b5a578c2cf4b1f8e661cec58f516d8e7e5b22898c529032249443c18c9ca1cf0bcc9e99427013a4e32872c73b0e662cca5e1c2e5178540ae6dd86f498eb0e2463a50178706402e9e9924706b13d3621e834f0fe53cee30591d89d6f21e443686af27e93ac639b8b189b8b03bcaa2406b8e7601aa5ebcbad18121cd45eb4bc3978630e26ddc1010b3131d63548c7490c71324c40447592c611d23a6c01b0e991a9635288629acb1a9c8ca4d4b8d4e4d8a1b0c5af06c11ba600786e89a675544c0d4d21887652a267bc00f267d025602280948337071c0cd4cc196d2568a64ed5c11dbd1d36014874c991f036ca1e4c5f81924da261fc0f9231130e639c87331a890a06a51863b2f660a02615c191284e14c2610c79b18a930663c7970a97b3598c3344bc3b0521cccb9f92aa97830bcc92893032d6215e4b744bb785e64f64901875300452eb639c92a496d3022404686288ffb1a4ca2643a58f1a1a6484b84c702ca3cecbf942638bf632720b2d4a10b5a30e209ed09f0029025e4459812802b2da409e87b1012e1f94007889b12c6057c34d93b701be133c2638cc10f6623d443680152c5200b40b283f501920364b0c948510fe0e940f1416596d204f43d880970fca4edc06f889b19821ecc47a886d001e1ff200acb6902be133c4b18015098e55d409e87b1012e1f949db869b01be3a9c1f693e32c5258ac754816504c52da63d88097220d2d6e09f97f8812f025c5b4465d8cba14b490348b3ac7a1a3a3feca53074b04ac589920506f5025e44d815f046e33043d988f5116621b45ad800f012e0e9404b84b9176e1ff4689812b0e6a481491e8c8e874b1a6c00a815f16b62eb204bc4b9085e00941d2812b22224f14a4280972ba92ede907843b0d3618ec9e281e7013e5024269940b1a0212a406c857f2c6d2eb6ac0920f07da3a9c17e80db2cb6340416c807711152d6e11b869b12c6133c263966f02864f8cbf083f516b60364aea86ee96d3507439a838c96bf0a8c63a4b5d8bde181c5764b4b9b321cd46904b2999ca1cd466443a5874a48f45894b238f0661442e446ed8c021bb2561c63f00320534a8d4a918c7e51f21f5d80107d52a3611e863b086a5ffa431c3851e99122e1f3929087d708f431d96852db904f60d8813d06d22d7a09ec0150d3606c4245815f098e133c4b195752aaa08b41f584350c7e4f8cb1481430b620a8c63a85f302791bb62f78d8e87d716b431883eb2d0e498a373c215140d122e0d884838f62441a1f5c429089a508417d9634871b181c56141b18f1a48520cec43b1b760da4b2382350362564a00ac015033a405c39a8601187d06761c6815f099e131c4b1819d16b658a20cec38d0f1a48548988015033a226c1f59267151a1b9cabf95fc87d7181c54d438d802a0e34625416b965205aa1c6c69b02be0054007889b0f1a4854241848b071a1bb421d83eb05ca1cd46158bad183244e462246ed8916120c0af869b213e5604758448b802a009459485fb18a1120e3c6869b02be258c00a800f0f622f642418b5b01a2483c5e08a9089071e3444d800f002a48544b1815f17b22ca41c6cc3718a22eccafa8c270bfe40ac3d98a9b025623d40b5888328d2069c4918c7a802b0e340af801512c61a6c21d84830be6305a241c015071a1ec459184830fca4eda241c38d0b5a00540af84c70f6210ec34d90970c7e258c59180d11b761ebc17897f700660494a7b822924c50e363d8800f002a) (q (ReplayFast.packedGroup 6 0xeac9e782430a3e123c24983670fa21a3c344930b2642085476c83d3112e0f4438f88011dd242cc7899071269e452c81a911f01d2044ca2c4243a6860f9c11882430f5a0aac76c961702d1090e9a18231048648fc1f3848523fa01ec00c816908e260fa242d34304620f9c91f84970e3e200456e8e750c6e121224bc7e307ce4f3c24b936307a60b640b49369805a0064149536387ce0a8c38f8add05c60a4cb75982aa69f1554276875522c2159c8b85343a47e2baa9a0cd3f08bd4b3e0949594a4c3019c12650cd80f601b4bfa50c98e3a5632851d3fb259e0c7a3dfc7170f7d428685090c9219a1d7c8514cbd8ab21624930424d849a0cbc65e4eab88763aaa84bc783212e46ca99fc63325f54ce61028c88a65f136c09e53258ae63402982c78d24014c063d587df0f7d4bf616786c0a5ef1f7ca0d52f58f563d2a473c78d11cd4bbe590873718294b5638c9698a4bb1a6c2f987192d3517ce34d84c90c7a617cab1828b236651ec2f9925ca5571c6434c869d2d2d4a963d68719055660649cc529586c23bccc0a9748a5231a6ca8f52759eb257a435d52678aea3b12811c5f52045493e35a8b22a49b2f2c10d8a84a2771eac38b89432a4e1a643c582ab29fe44ec925c4a5302132de3c186e72d1e32dcb5b523d8706597421052318a5a5ff290bc88b0a9d481eb2d9876a3db073418f51b98a5e2a1c20d429f853e1652862d0c516c11cc6350875301ba1cc437f4bb787064f4c4ec845723562edc1b5958ea36b55a4aa551ab8d4e06e494b8867013e1c82881d13b0065063e1c1844d0852063a872c1c7063d33561c28cd4a1b318fc0a694e10b9142465439206823b0474ab25043acae498a1f5c385054647d4a4192ee85031f8c94883df1ea60d9c22a828107d5407e3d5878b1f531e0c3c3979c8dcf595c3738d0e9eab13045e94d39a7ba053409d92971a713d2629396129e830d84b1484cb029a1732792d36709aa17226d5c01915021e1cb254d83982a1c0c6084d2187064f4a68ed1f3203e1542689d5032739343e3188c4a99f316540a388010e3e46920a3d1ab2b5e373209bc137028e497443395752609335613a9304994f5014a8f8159279a56741088ec6989716b4931416382c64ea2614d4050a522a1a550caa10fb5306668e8d0e97eb148cbfe4b5f87062d7a061d8750e5e15e40614beb86e24774b114be185e2106a561c09f15852f0eba7872f0ea25932558c2d5059e136a552c0170056135cb4f45f38986247c293986a891300b41c282a32c950efe2179509077e45da227c44f05f2148c113444f885e190424443bf8986149cbee439b885e007caa983bf04e50e6602884d686db21b44418f4080d701ac355839b08760e641cd80a505fe003c035866d0a6602742f98ab114fe1c4c2fd8607151e113c1b68aa4904f029421d8641283e360c0f445f380d602741cd80a505fe003c2998171046e507c09587130bf617bc2278d531a26311c413826287370e6c355860731310e6e035839b19721e3c0a1973521320e021cdc06b046e027432087b10d56589cb8e87c70f960e6c0a193e32e6a2cec0f3878308cb3f4c1088b42873701ac11b971d0f9647e4a4596270c8602743d887130bf60e6c84890d90e7e10f42328c2887331e3c1b094cb07321a0477a962f2a120234294962904ea1aa42f9439986c210ec00793ad283e0e6409d962910ce2efe17895f2973b0a4c1299342968747b4394872f01363b1a554c1b908492a1e61787289507149c019406b801e1c4c541809d00d6029417f85330c0e180455b844f17d62a541b68aa880d701ac541c1710a661aac54180a5089e2a1c0a18d20950f02745a18a870f652d0e3ca9102889f0bfc9f28721058a0b24163844e950f23f444a88f510da33545f096d318952a0e2f786010e762dea4efc42f23821e0c8da4489a3f208a49194465923e45da227cf1311c63ec204ec00f0139106e31a960719810d9605290b50c8210d49278daa813b1c4c04e427f84a60b6211cc0db0a4604d4bfe4229837204cc0f341678c8210d448a97290266594209ac5230ae65f7204ec27f026a30645e1864104fe1e3c09a80a5086a49d447a88d1013a08a411c81670972524c3e98485297a136c176826501ba1acca6085230d2209562b9872882cf027411c82291786190409a96131dea5a7c2b6927906ca0bb4a5e409d978609fc3c781352f3e10d4be2941f073204ec0b384c30b8200cc9db929705e24fc4a5e809d2be61cbc2bc8d6323b6122403d82550db2139c821416784fe2f0c09a941f027610d41cc97c52c26149c01982f1249504d609a823d046a555209ac27f026a1f8c5e18435272504d621a8bc304fe0e64be28167026a0d848bb4399829a56da09ac27f1786190421a86ab19f204d448a81e7285a106c35083991fa64f1c39795391dd24d9c3bf86fb2ece555220dc4351786190409a81e72b6e245413f878f24ea23d445f88832f8a1ec435587af07323f4c20d89df1a020364b3f441b834e1aac94b873303762d0487292b11ea90e665e18641026a173413f413584fe050c0958399026a44dc541416784fe5f145e186410d5610f4232841b089e059c22886a12462485c7d4872b0e7e117c926444f883610f413f97c51786190421a929d2372619c22786a3173a49d447a886d11060e644828bf50e76) (ReplayFast.packedGroup 6 0x22449b692cb05ca0c1439c8ba11da237525add645259608641a7971509b6069c81f4487890e06c46e485e91b352b3e26d87351a81298e6a087351bb923960078c108cb7460c9e9834d0cb522de29e91cb06864d54268970f29ba294a3adc0e924c91d2e9c2875286970d2c8d680228e073cdc1f945f3a62e067c248c057010e4c5c2a3932d0266050c26893f32079123631096e482531e0c3c2812888eb30043818bfc85432f2c3818bcc84b70a8412d827288a7301c3998c0e889b1cdc53143fb9b06302a17bc7972a264e7a0b1c60b0cc104de400871f22d10056007896305020bdc820902900ae335456789632f6a005401984c7220d005617b9259070e00bc17b904101a20a1456789632f6a0f9c9078595026e058c00a42f792c6003c1408acf0d36258cbda83e7031e4a94753844d301209e41c2968d05ee11d41c2968d05ee558c13c869b12c6114c1fd8485002a17cc88340158cc200521fdc66128162fd48e58015802a0fea229c2f708a648c223ad307116d114e3929091220d1136952869b031e0bf4229965b24890f7e087836f8c1e23120c7c44d07ce0f7c23a836f07065ef475a800f28420be4226818f050208d48e78729090a0efc8834475a7c206d41b783e71d6a508417c8e89089a1234bed848f09222d8423a801528160b1c164848515fd12460c7942105f23ad41f3836f1d02124434d940b150e12141fd4491831e3ad474088330cc233e2246c3832f7a003c11a828087f720cc0a3916686df0e0cbde800f089a1d2c9f081b503721d6c21483832f7a12443e494210e4a1c9c1f382fb1d120dbc246930707f614ac01988e5057a3a145ad8e9291cb4f840dc942105f60e0cbde81b5260e14ac019857505f20dbc93c800f05020f9c03b8afe8eb712443e4942105f63a249f0842903725a2c3ad848d059260749cc8ede8eb70e0cbde800f089a1d2e922828089235084214872507ce0be49f0844d0926124493b836f0c9e10a41f3844d0922124c9f08409075623940e58e85299e0af473b8e731ce239a473a875b08970ce42b4844b0faa1d2a80fca870c493a16226842907063a12075c10d01d53ff60a691b29ff7462c9024fd58c721a227e8c157244a4eec43d8643112649243444f418fc21c748f14ee78f420ed4b0d923888730dd422395a887371a6438b87a91dcd0ab61b48285265d01be9cd910a802f19e438d806f002e1dfcb6b863f0f7a1f2cb6f81eb036a091464480c7020a4f945b0877f0c7e16bc3c195091e8254ec156839a80df005c2d7877f0f061c5ca9d85b10f0e1e3c1fa806f2df9005e045808d26ea1dfc64280cb0182005c01482452a5210e49714c858e365b5a147c017190909f6147827d00653d1e3258f469f531e248fa81252d15159e367856729f53c4e03480850abe204a788c32909013c360f681e902325bea766cf0d1e22183c7664cbd997a4fdc6cb4ee582f605f47724ee387e64ebc2184edf84a6003c1494b4393b21e140c841bf885e18d429491c11dbe06fc3bc878323ae2d0a76cd375191e5182751d1f32e6e57a42a64ea1885a1a6c9a282f32136352caac9553069a460a74cd50b09cd36de0a19099046e4f126d5c6df28cd32f69fb92d2996f5864a8190c30ea92ade7e88ab702ee060475c4ab79fa23a847514a9596022a542238ab696c75f9433548e7a66240e244bc2ed06411cc628a84fb1e311bfe2f888428dcf586493e46c39faa060c0bb8ec08a3f07b499c81ea891759d4a7a4471896a14c21fac5c90b9a1dfc3e487bc879b586489943c989da13ac0649310823b3eac74c84fd1f5d025e04b952d15d5025e1e483cd15d60f24140901f0f56122456a87ab0f821f246d585c51e8204ecb148e952c960e0c08e86e7012e490c1e9411d89560fd439780d927f604721e6caeb0f56407c3e087c90b8e2b521e4c47115d6563456a82810556147c16186c3054618fc0a6813b236600cc1e683c9196e46e21e6c2a305022bac28f82c3057a0adc361813b029a00cc24586ff2cf61eac3c592df079a0f4237fc43b03ae0c8a361cad5087618fcaa58a530b2a198424581751ff6156465e8b628a3f2bacac682bd056e136a24bc7cb0f9201c40f582052df111c62388ad4891719842ca8ac715c2459a242c5730ea911c65b082a308ab18f47a0428184862b3c56e8243159e1e341f38aeb0fc618dc98288e7086a470c14043cf802a1324361436794820052197c77f1f510c563e49486856b23ac37f424387ce0ad49a187e306ce5064155824308aa114c3d68489089a484c245836f0e610ad6121844d08aa4d0c3f1923f07ce0eac1b39419065e53bc15a836f058e0b54400807b21663ec400d8019009a484c0b48ffd2ce64f2481a42b5865e0ad41f387e3093253bc38f88012bce43ec16d80c92a060c542769171223e52cca4b88e0865f0ad4226845507ce0eac1e793070e3e20042aa90fb05be3c4c859806728c603a488f808324ae0cbc426881303e607c481a965720e10f3e38f82e0856b0f9c3f19419089a114c23383cf1dd211c4a7782bb05860ad44008fb12166447c9a7912d206a438c193806503e647fa238c44d07ce1f8ca0c8ee9079e0a8c336847108ce0af4158880121663c4c81a8db721c603a401d81f32e4111c638f880105c636dc77194b314e50d9e11e934284874d0c3f1923f07ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc10f40bf9d02022c9c490f900063fa40e58dd30ae6424c23e80ef03ee414c30782212e263f8a01bc1cb1d02482c234835b1f1e088c17f800518f220e2001c03721e20a4401b90f11d0a000c7c781cd20a6078402980bf1d0204cc2b7807b031240842cc81130cda393429f90f523ae43e430785d50ac22312099c03700871adc878403780063e3c0eb9093039a414c74080370a8e51947158eed09220b5449e90ed0b324084077857102263d7c87c4037a1ee40d40018f8f03ae014c04380bf1d02129481e8eed0d1a01ec9d18143026659e4991400380063bb481e81f920a6073c021909300063bb405f8e81006e51947154037806e038472685330126475c404847f21f107e6021909300063bb401b80e1011e02fc31d866d03963a040d3900903d220ec3e58805012614cc20c863b0d1d010e001804321e202fc0e2905303f2061c81041f9839607e40d2867d21f24e9c411882f2e56182c30791cb21e906967a490f68007069400190f7017e010c8788e81011e18ec10c868f0f9607a481a805b0b86050c03d4003817e010c878832f0cda072c49e931723fa40840a1909312ae20f4412800321e612942e18d110b35000e02190f1127a40840e580bf0cda0cbc8fe909312ae20ec402883d104a20e40f98065262e050c7408e9100fe175c0ad8003201a024c17f85332d4a129c87a85990abe036c2b988cf06e243f419690ec865f039c07190f7212608dc98b4043808603840718eed034b47f48494043897202fc31d8e4d008640842868eed0a7606240d2832f0b891ade27990f28087010c05f866d03961adc2eb85d521e643e437181c52126255c41d8805012614cc29b94db21e91b8e829811303f215ec05f80430cda072c371809310062024416883f035e255c30592c321251b8e29b8e928d6f010c35b880909e63cac04990f321ee14cc2b78e810b311ade05f866d03961b6c41f8ff312ae40a482946b5864a037229dc117009a062481c42df86ea608c91440bf817e43c427990f31d0a02fc878932b0523141487b40bf8a7602fc8799107052243e42e8850109fe3bb487d91fd21261c743388d3b1b0d0a4605f90f31d02477c76e40bf8a76016c25284d30c82524c29d805b2646129474080bf05221adc27380d924cd0a4674081332d4e14ec02d932305221ad416f429180b64c8c726811b0d7a1b8c47c40bf8a76016c99184a50522134c5ad8ef920a6020429981cb0066054c92588ff023e43f448991fd03120b54849871d26de40848769573265643e4032832d017e43da489d24b048e1aac776891330da40f2489ceed219e14cc87689131f1e151c81ec51321ed3be629d85c380b64c8c0448119094a134c32081cd2cf25e9a29dc53b0b8643da688c5d526de43e22e1ce810a0a144c8788eed0b82170c0a190cc8e0b1c14bac8b068e0b1c14c4b453b8a76165249ec189262d166e7f990528a77050c740853b262e3bb428091d321e514eeb5e877f0f0e3934be69805073d072e81e9093127a40f484981cb02e23a04115853b1fd205dc810807b003205a229dc53b21ee05c4be641cb8a7643dc0b881cb2f9a3fa20e5c53b21ee05c498b90f1207a424c740812b02ee16f481082072aba40fc32086350396414c68890f50b3649e2688cef91f1e14dc688860f0cc243e281fc171025640f4849817720423a0410391a91df2595c0f54ef9a07a424c0eb8fe9207e3be229dc53b207a424c0eb8fe91df214ec81fc17129dd3be60c18eec8a7714ec87881711d0201b481e9093127b3bb477c8183030e3fa229dcf8f01ce05c4740853b09e2142428390f31dda43ec167807b05aa433c00e90ed0616254c49e880b21fa1fc4196980ca07b40f40c08fe8a07b05c40c28eed1d025a9a81cc00f02a540d627c90f298f343d40428c78a05307148494f498a263bb279bcdab21f53b7627c90f690bb182c42e447f907e11fa749d1f321e93a0674090f70192141427c90f1017643ca744c50d0a2e140487890fb023e43ca740ce8121e20404742c50d1dd93a060808eed1cd32674715c50121e5378671587d297432e849ea47a58f4a111c3a0950c974314a476c45b5814a3e4c2da85292a3e4fc439687830f0a1ddc3be82ed279a2e84a1a83229bbb07ac17292a094c706f41798a629bab003c5f14dc9a40a21ac94f8377087657cc26d82e5069e104c86d81a704325c526cdc43f090d360e142813c920b34fc48245b5837616d49e64d418f56583a682c20b191133e613a841a97c310ec191831b013e2f8265fc265113530961ab947e98231a74c0893fe977f1ea43de4ba18c8258bc990862496b710ec5ad9715283e04645d0869b2136258c13e8bbf00652e862628f4896b710ec3208b5b0f1a1f4c92c92a30fc92d6e4b186410f1a10ec3e980a50d023b44a6082ed27cd2b3e31e947a94c7535476e4305860a32fc6ee873717421ccc0128dd491cb1f2421d80992ee63092243c48702564814435886d253e2244af2936c890f1904052843b283e07ac10c92be860b378447284871a0a298c95a960d10da22441824a6394c6121c6828acf17420d5c6ee4acf9bba298c132834f159d298e2438d05088211aca11889104ca220c9b682e506122e84af98a62860b121c68292cb069e0e3c1728305174210ec5ad831b261235042438d0508823044435886d253e) (ReplayFast.packedGroup 6 0xfe01f9021008e43b4192803721e2000c7f48049021e414c044820d017d012601f9021008e43b416390cf016e02b401b90f1000e07dc01c90f50396012c8758333049643f40248d63107e19b4110404b807e408402390ed064a00dc878808b009643f419c90ef042602fe47586b6809700e487a80070ac202ac6b1820d0cda0dbc82940479d020cac193832d21de43ac87e808b265100fe05b803921ea00dc878849f00063fa402380070ac207dc04281cb021a5abc9b08823114e00fc776835b1f1e012c05f90ec8097012c01c90f5058e433c12590eb28de14cc28e40bf800e00e487a832b064e0cb487790eb21fa19c405f403f8db61ffc19f4037806e40840018fe9000e00fcb578825107a072c07180ad12ae19b401c90f506b63e3c2a3859481c7001c01b9021007e000c7f4810d007243d42b081f7043202140e592730b0a038c07490ed1f1e3bb416a85f2807f17740ef4037806e3bb401f905301120834031803921ea001c2b081f7010a072c740867101ce1ad43ad403f9dda000c7f4803921ea2d240034037807243d4003856100063fa4338803f006e0f7c82940378112077c0038671007243d42b081f7010a072c740806909fe43ec16782d5219e43b4077803724ca43bc196932921f900fe2e881de800f43e401c90f5000e157c8798563007e43f2099c0031fd216f410c803921ea072c810819f021a53bc1088f8e807f4f04878850b1e6d001e87c8133000e43f47448eed007e069487781f521f2086401c90f5010a000c74081e121e24c5c0cf821527823b1c87990eb066201a427f881721f61fc416782d5219e3a7487641e1800e43f4279850b1e6e43ca01fd0f90432000c07880e301de43dc7c790ed010e02ac10a8aae800f001c87890f9007e0784776403f83e23e3c0018fe901c6001c87881a521de0ce40fa90f9007243d404281cb278243cc03484ff1022499487d88050cda0b3c01f933683e3001c87881a521de0ce487c8e811c9a4f04879806903e243dc2b8932d0a8e10ec8eb859683e307d401c90f5010a072c9a34007834a00e487a80031fd2072c2de850d1dda07f4003806921e608447c784b90a0a142c87b81f121f5084629b8de683fb00e487a8085034a43bc0fa83390a1a3bb425c80031fd21414279850b21ee43cc87d81f11f1e038c29b9789102107c687790f90432000c2a482d50b9a43b4247937708d21c6ca6841a583e243c474280031fd207c487885bd21f200e487a81cb1d02069487e8a2127123e3c04485371bce043c82941a5800607c487c82171d0206942b89441043207f49c58089010e078a0fec03921ea43ac8788e8121da07f416790cf2862217c45592ff122d07f6878850b21f507c687c81a503e23bb49e090f303fa13fc87d41fd842e3a042b8944121d60b3c16a90cf21da092c0018fe91d023ef44578f8e83e339a40d241df933a43ca0d2d0f9026743dc28284f921e24f048794043ae82198201cc00306be3e3c099804b034a00e487885430a6900e60d284ad0aea010c829803921f207f40018fe9021e0d7c7c781cb2692206c41681af0c16077c29841a5a1e604cc00184f321e2087c0d2403986be3e3c01c854321e2077e29f829080730d7c7c7821121e200e4b4a8e848073084487880031fd2010c829810f06be3e3c0e59349103600e484981df044500e60018fe90086414c08781cb2692207c0f888a121ee0cbc10a8038844710ec30e857720a602340018e811c9a1b843e9864f041619fc17690eb272243bc9c492631a8508462bb804306be3e3c0018e811c9a52142a0843b0dc21f4c105867f0cd1010e02181a5892243da021c40b0c463934740835f1f1e0844b218e8124f2102c7268e8106be3e3c10890f90a7e023428d81c72c0e424c0fb8043034a0c94025969500660bfc176824727e243ac17495010445010e25384ad0085102e1af8f8f0a7e15b496091d90085084629f862104221234017801d0d4e074c43f80a727b2475c956432f907a0cba1afc13306be12b48e4807486bf000c35b90f1043e01d20d2d0f502673bb481e81a521e213cc09941a59d020d0a073c56f1c5500fe867830b21da00fc87d807530da13fc879403f80ea000c7f4803f03960b542ca8eed0a660384a2240b98c6e134203ac1a500ea43dc16780938a2243ea03ac07521f6144487b407580ea433c0018fe90126043c8298089021a408420c90f701ce00fc0e58e8105aa01b4876818d06164af4849880b0cea403490587f1017207dc877835f21f24e2423f40759dda000c7f4841921ee039c01f81cb00ea1fec4029453081643d229ac4a712624762049d0f70126124627c91f321e5024e20c90f701ce000c7f4803f039643d429a8093100e203440f88b10262144c77684f90a2217d487990fb23ce0b5408f90ed08ff1d7c87e4419a1ee1414878440b9d0247cc1a1987a86b7000c7f496af1046201429c8926867f000c9a88fe8865f3a0493c856d00063fa44189315065e43b4979833f08150cbe0018fe9021e07c441881af0c16072c07782210cda15b4338866321f1088e0e58341069a43b408990ee843f129c028896c83c34f04715403983e2000c7f4810f2042078477680390a1a20c487881af03f3182c8e541e18432000c0cf90211fd2043c0e5931721e24d2440d88212e7204cec0190f28227)) (q (ReplayFast.packedGroup 6 0x1afc37187e123c61c745f8873317d91b8e35f87e123c604bc38e81a320311afe35f86e3025e068c2fa8afc8dc71f843e087810256263c36946bf8fc21f043c0812b131e1afc369c5e1067d1afe3f091e3025e068c38e87330bd22be235bc5e9006d0cce3f087c10efe04acae541a3886a1f848f1923f066608d46f581a28d6b1bfc057427d8b6216bc13e85768d3f1804ae64687801e147233fd205064919a6007833e8cc7057c16693988c9f1c145858711160518b602e8cf68c434ad41924027805a009cbf7931e8c3b003c78645a38372352c94b9559305a1caa2cdd58d07de1c7404b4407801e101a2cbc59b0b2e168c55545f38ed6170e69f87b28b7f1e6c90d88f727ea32fc3d945a396b6299c39b8aac8b372a8c39a8aac8b2f1ccc5564585ad2658a21adc69906b515de779813c8ac71124abd45618c764fba2a5c57f008515263cd958685231f7c14840758f4601d2089c1f50225011e21d80468a8310ec5614229885e08a229dc6a916bd0e1e1c393188a7310ec34341bf837e277a193d7c3064d14debe192948a6b00b43a6451dabee3052006c751001913969548b6089c7603c24c43a589920e92257c7a1108d05963c7816488071a844f7433388060cca24fc5a30ee616fa248c12f2b4d11363cd947f088e0994226448d8e3a531c1f787ab0f1a1a6c4b192a327aa4e640d6913b1d4e3b64253910288ff4c2484f447584ca04ac84f8366889b226c3f944199a7e4aea205c441090d0fee9f282c90e410f7e6358dcb088e33ca19fc24d18010ce63cb8ec2849b0f7c1268c03067202745fe869b067e0a1410895768673093419c801517f909361268bff067e0ce40688bfc849b093423a836f18064a8c19f436f8e123002126c6c517920cfc17f8989180a1e741fd8c03182623d447988fd110646dc43b889506de2ebc8f78eef0e7e1d14321840b064a591496591af2d6607dc077824c88170cfc17993452d624f645fe81d10f0601aca008d4286df300436283fb1806304c47991b706dd0fee60083df867e1ccc9518bfc86df301483d833f087a34845dd435f885a460a19fc33f16350d6e3d4871730321afa19fc73718010ce63998c0086671f84a46433181b614c2197c7cb0f922faa192c325196a1cd439b8c9316b62cfa193c63d0d3d0c96659873319690a463f0874e848f378c2208d08844718bc915421f9c0a3a1c27b8e7e842734fc0248213043e0c12110ca79164204bc5ba421f825e1c12109cd3f1ae1084649a813c83fb5c34a6b41f18f5232120eec1dd03e229f20eece6f150a077454441f18e6a2a220f0cf930b5a4f740e693cc83bf063c04e41dd96b611320e5c5ad137906b6b2a86bc834b1e74a86419fa29641c488f912d035a3ec20b6cb47174e11045ab41338d964e0a090d6ef2b36048208fc00f176503a63a996c881cf53bc78640e39a7a1cc48bc85031e35034e5ad8d82817f2c7c60440b78c8210ec0528ddd2be502b63cb88d30da5024e69f92bb11fa22549a9934080eb138c34b86d0809700c400e8292809357c41fd4047813e0c7a01fc7a912865bf43df8f5100ba4d5a01bcd612ade00dc5b787332546357a01cc441268100de39b8d60800f111ca864003800e43c40018e84800f000c7768037133a40f2001c03f21ee024c01b8047094a001c8498e8100a201ec0c690211a22000c7f4810d007243d401f90f70aae02140e5811f059e0b5487e90cf21da0cb4079875f24e64a6410081ff21d643e4877857b2989011e20c803f806e267401c80370ade001c8498e811c9a00fc11b935f0c8215440ee935c807f000caae8fe921e216f401b803921ea072c740807b29de517c00e8f8f275e14dca9692c715822b5cb09873b03b500de003909300063fa40e58037008e012401f818d262e43c4aae85bd15a1011e01f8007212600dc10390f3000639340c6816d02d250ac0138281245a174487c867f1eee01d43f68f8e806f43cc81085d721e600e487a84a10abe00dc02397d31045011e01c90f521e6408401b80470942157c272803f00063fa40868069010a072c740815d01a63fccbba83ab21f2414c877808927121b2c87d82cf219e011428e88a90fd6092c44f90ea808f00e487a84a10abe5f4c44c403f9c563bb201bd021206a43dc29990f3000e424c74080371f1e011c87c8201007d011e33e8c8c807f140477685d700063fa401c90f50abe01a40e58e812c9e209427f90fb05aa43b42cc88350ae643f201bd03521ee14cc00390931c9a07743408594800f00dc01f90f1000e43dc33986430432011c03180691dda43cc346851121f60b5408f90ed21fa1d7c51e4047800e00dc87b867301e200e487a856103ee02140e59265007e43c402597f121fa0cb402390ec809700dc024d03521ed011e192803700ea3e3c01f90f100ae3a047268339066643bc875946f0626152c2398370807f0a4401bc03721e2143477684f321e64cac01b90f1007243d40018fe90b7a001c042856103ee00fc2868eed2aba13cc879856f0a1643ec33881cb1d023a4416a859921da584c0779265140a271c1ab8950807f00dc87880070c8600e487a80031fd23a04192803f008e3bb402490f30ade4724276802b095e037409994ed2a5a16f410690530c5a183c6a48d5c809317440034047806e011a01fc037007e3bb4023c50d21e1) (q (ReplayFast.packedGroup 6 0x277453089bf1466156e9108a56863327ac39a8a3e824b00d404f81b901d3100c0c84035824a24ac04f8cf90632049418b8ed1038e07340ea809f014a00d407484b394c21cd44fc40e9810203a44eb89bb1456284c220945681d3070c3a883170f1601f407488b50f521a845e18fa928f620b2074c79d0102020c40f87390c962714b1989b0806b02943a881cd03aa026404f807d036a06e40749641006a4b5ca3d8d210966275c39c89c4896712cc530873314a112ce259852b8e721ccc4fa44b381022694500949114550c6609283171da20294698412580fa04940cdc099013e029453181b503720bcc1ac80e90ea2100c903412580fa20a4417809f024a00bc353852f0a5612cc256887f06320c4c39288ef03361ed43d588348337003c45a852f038600bc43f96511fa601f425684b31256285c3c59595103e5e941f7809707a6066c16184e122ae156c8af431981ae1e2cc3a80230f521ba438d9730824b01f4414882f1fa624ac0e381cd03aa027c09298350e9a106c0e1831910591d3604c80a50e9a4fc40db852d0e96476a092c1c703aa027c21d878b05e20c4c3938033237604943c487b50f561ea441ac7b72db520be04f80a51da2057c17884a72c52134a416d68915a920a60ea878b23892026b548808903f284c3998a1c90373e547e786cf1f7d2026401800f10121fea408d0a512ed202640495d09017258439b8a48901310bc40495ab1f02190c40587370e76206c704480b8102020c4a58959128e25143d3963312e920262178811085e202c3ef88091052207c2f889b4905302040428959128e3b2440288870256230c529895b1dfe25d240fc08101062014860812b04d6461c39b881b8e3a2922408c8110ff71fec4a04811901604bc402880f928e203639b89be9017247439b89389013020404189cb125227f44aa89b31d924304442826b10f628047ab941b1335201648c8ec89007068c3ffc7ff149a1ccc52e47ff94ba1ffc5ad873513ed1ffe4b7873714b91fee39b89908fdb1ce439d806b0fda29123f8c7f11fa65a2c39047f185e649445a1982d0e591fb63f6878f0c7e471404e985a8a831e0c2d885ad0b5e1d44615854100651fb639c806b18311efe21d863517c2607420d465b86fa196a2a9c6ab00d62d8214cc42f0b5a308c0de829921b2554a046c6412fba154c050808c8cff19fc19f47a3894a535a3add2970eb61cc23b9c0a5053e3bd23b6c14d027607343a986e28eb7129c0c84753a5b20c8a3a8c0310e9b1aa43a6408b81161bfa3a6c2f10dfd1cc601995532e991c1609d8032811b023454146ff8e5620a439746e3aaae00ca200cee508011b4e893914308d242aa35fce230fa5177e2e680512de9127e7b485d71f7d100676581852039068e20081a2884f135c02b832287e707747fd859687631cd439c8c7084df1a8436f919683f7237caf483f28347003c3f0826f034607ec8f187330e3a2fb2137c1fb034617a4748824c83f7003c13781fb03460cce2f881dc84df280c3f087c103f6068c3c08efb0d7e2f920fdc1a3001e2fc20d1c7e103461f0419986d304de177c0fd91e31aa21c746c984c10d260dd43c9849f0e76360439c8b81267e348a0fdc26f084e068c3f091e30e3a0ec42f185e92f1a3d0c0fd45df84de068c91f849998ba178c628426f84de068c3f091e30f821dfca0893d70cc21564b5e86e30b2a126428685051e7112668c985131e4d109e13787e10f821dfc9fe8e9115a909be13781a30fc2478c38e83b19b2617a47488dc084df1aac862988f25f5068e39981a309321f848f1826f0c861c74c4783b11d2232f21d8c7e12972478caf4871d0f821dfc31288b713c23d4c036426f87621b4c1379109121221b419987e123c61e2c38e87351a3e4814a728ca887631b4c13791091216235445c86ff0e8212643f091e30e021f043c994b92bd2109c270829507621db42ef970322c64dec8af46ff8fc2478c91f871d1d221ccc62d85e918d109be3f091e31d221bfc38e826e8dff1f848f185e90e3a1482013c0272e1d12663f091e30e3a48fc3f087c109321ccc62d85e918d21cd439b8c41101e2cc224cc6d30dfe1d043f091e30e3a1f043bf849906661e4c3be8781297217a43998a15245221ac39b9771236e2df461490e70fae617466846ff8fc2478c38e84990b1a17a433687e10f821dfc8f18d970bea1bfcb5e85951a4e12fc8a946e385aa1cc224cd4b909321b8c1cf94671e2a14348ac46e389321cfc3f087c10efa52e41cf89650e510dfe27584ed00620dfa24cc7e123c60ccc16a84990e0a3d4c3714499866652e43f091e3247e36ac24c91fd1fea13cc7fb4499891e126499d842925391cc62e485c523fa0c52382cf410da61d04748826e8dc73ffc72996a68da71f848f1871d29723a4436986e30e6617a46c846e38bd23662369cdbf0e66371a35fce910da50cce35f87e10f821e04095898f29720ccc60791e30e3a1ccc603433383460ccc35f94b91d221b8c3828ad90bc22bea382c12f0bda00da371c6bf0fc21f04095877f29721b8c6a7936716951b8e3f087c10f0204ac4c794b90d7e2fbc09781a315cd1afe3f086e30d7e1f0409591e30efe572c37fc71d28851b8e09587e129721f043bf8e9103462b5452985c92bd21384330915f0be22b8235fce910fc21f043c0812b131e) (ReplayFast.packedGroup 6 0xc5c325873712b10c5e39b8974800b0c5c3928317006a020403f80830e4e00147bd908d142e421caf090630ebe29844ee89bf2c661e7c50e400586d6001220dc53f28190ef69bc86c923990dae040807f06d6285c7b6867107790dae2b69132800b0c5c3938035010201fc1b58f7921160ef41ce95e120c21d748448671209a03dc0eb80051fba557483e85bd14360d5c4e543bd806a09ea1b5c3170e4e00d413d836b073b29843258a1c86d7162c39b894d12ea547c324895a862f0204041905d23a200d450b905b0cde09ee4af8737147d070e4a5873713b906ce0418081027f0fbc82a412587de3e5a01ac317006a06cc432807f010a020c7ce813f024a3ed49ad847c824b02140d9807f006a070c7e58125027e0dac1ce8fc6838700d403f8085036604fc43293351f6a04940e18f6706d63f1c2ea827a862f049409f8035036621940e1836b010a01fc7e380db258a0c5c7da8641001a153c242856f09650c5e03f808501b621940e18f671f8e4b147da83170afa14c47dd4317810a01fc7e38fcb28161f54528873913f106ce1b5813f024a00d43c5807f0366036c06c85790aea118424f83bd038650e449b87270f121eac3d4841b116a46b4259881a83670dac09f8125006a0c5c24f91d100fe020c03e93351f32156caf994bd2de606cc292455b810601fc8e881c31ec23e7c8ec8f9b0a63177413d45258a4e219a24fc03523a204fc21d849f25a20c7a24fc07f006a020c7d1836b1f3e04fc092839d1f310c5e1b5813f024a00d403f8725062e1eac3d4845d116a25948d683bd1036070c24f4317827e0494392878b062e4fec1de9439126e4a321dec36b027e049401a808100fe3dec7be839d1ee90c5e1b5813f0e4a00d421d807d010201fc9f883bd0c82247cb3e85251ef63df40f58f750faa04acac583168a4b190421d891f27e2031401a807d040a06cc48a803300b61dca24fc4b308350ef61b5813f024a00d43c5807f23b214c4238802f077a070cb28841b04f6127c259c27b00fe0e747e185dd1ed5106e03f8fb71f663d8c2ee8a111446192450643bd86d604fc0928035010201fc7bd8f7d073a3dd41de8f72873b1f5413d8a430c8a28da1b5c1250cc106de1f78fac827f00d409f807d05e6509c8d591d0827f01f49f282f323a206d4b79412594c618d401a843b00fa04fc5ad81b70a4a16b409293e3266606ec0198753069e147c095814f062e0dac4df873313750dae402833f12f63d1c4c14317938620144c941b7801e04fc01a8317036e10ec03e808500fe020c2948f930b6a52b47ce8347090a049c33c8826862f14a44324245862e277209fc635006a10ec040807f0106091409f8f712cfa3dd418b873510590c5e5308441137d091618c89dc827f0914ace80c9018e18d40dd8317006a01f41ce96110a5e04fc14682f1083607141b587be883714bc03e86350f16471443388e4851b10ec190831f051a147a09fd6110a5e18d421d878b1a6604fc20d875305e24fc48ed855b06410e7621d8035036e428c31a807d010a01fc04186231f3a3ed47e382f128b609ec1ce91b5027e34ca1cec08500fe17547b3427b939e288c22089b4848b00d40db807d010a01fc041827b0f06187c3118f9d1f8e3b1439482ed1f761d2c2428fc5073a595c1228f671f06177496e439d80fe02142028fac84f701f401a8635073a00740db843b04f604fc259857f0e561ca4176852d1a6515fe21d807f01061a8445a857f06420c7c1f28f9b1f460ac43678f8c8aff1a8445a878b0c6a471421d808500fe0bb43938d330c4a3f2c2bd8fbb0d8e3f243dd8fac8967021403f80830e9612cc7ce8723203d12ce296872523b60c7a1cec1bb036e10ec201830f00661d4c17893f12cb61d2c011430f8376100c0db803116a646e213dc1bb036e0c5c31a8035087601f4821824503da18741ce9451303a0a3413d8cc1061e14bc2a5439d80fa021403f889701ba4a8c2968f671f063a7c0bc8ac8851b51441ce828c862f18d401a843b00fa16b49f18125036e06ec18b96110a5e14b42bf82452b4a12ca2bfc5ad27c60c5cb08878b0c6a471421d81250376031c2bf85c90a3e23943a9968a8aff16b4b08852f0c6a10ec3c5814d1982100c17883210046156e3d49014896710ec12280dd03da05343b684032cb50c5e21d8125037606dc2d686352b3a24ac021857f048a4fc40f6814d061d049631a81e9140e082c6874035806a02940928317096619cc3748081010a020c39a855b138919ce21d8035024a0c5c04c809f014a19cc374c73513d519ce03e8081010627645a182f30f0a0e2c50b987520b6108c0619389209219cc82e43178102021451f89dd14c228cc37486130c92230c4878eef13520e0c4ec4125806a04940528635103e0c5c53089dd0102020c53189bf14ae222448889cd14390c5e05280810106298c18c8829105e416c83b831706260d14b408be0905f0204041858b13f226c452b8889122227344f34829814a20a42c5882d93f211044d8482988761e2c04080850106420c82d83130e4a5414830908b0eba41b43dd9088903f285cacc96608e9b003c4bd43198e6a2712092c0a5063100d601a8125036e06ec04c809f08061ca439782f11d8e106a092c0a501020214041812506321ba439a89c513f2156e4d8855b13d11ba604080850106)))) (q (q (ReplayFast.packedGroup 6 0x23d445f886d0102021413282f912b64acc4aa8735129a0c5c3f189750c26257a18bc63d134e4fd44a042f985f21cd44a642f98d364a440ac8347037e518213dc97f2566261212fc0190e6623d400a8883001e262c764818f137500664ee82f904be2774002831711e646dc4f1827b1a4210f49a0907b003109ee18b88f5110609ea18bc00504be10644f1425f8e9a277412f82f98e6e252a12fc38f132e00144ee807d05f2275c2df888504be3a8418c42f9800a265c3cd89dd0102021438787b311ea220c45f825f14c6274c30a85a7139d09ee007825e84c3003c4a0425f92f63b244d741eda56628220eac1d11a85074e007897e836f003c4c941b38e72269209fc9b1004a27b208ec081010626fc52b89dc806b09948604005800a1ffa00cd16d116900164018809006a001400781b3027e047451489a1130a28dc00c8375080a24bcb638a0c806b00140d9813f006a06dc4ad89a1146e54b445a8a3303870d5c3d241b7800a04fc08ec03504f606dc08e839c836f070c4a2411d888e0204042861325725a8200cc9a1088e28da002c1b3000a1e2c3d5838304be047400c81b7096a07b20dbc08500fe06dc12f800503a6107413082f9027e00d4217878b010a07540e387d3065e0fbc8a290ad08d244a20e9c081010a074c00c878b000a0e0c3d584b5023a06cc12f81ed8e4e16dca61401984c2001412f82f907061eac0d98035085e1e2c03e8081010a01fc00c802f037245dc330845903da1e0c18b83f120d63dcc8378725083641cc83695e10ab21d7c82f43178cc206e403e8081010a55843e48641062e11c406e8fdb10ca421407a80f715c23b4c0bf904a862f06e400c80c92c32539c0f141ed803201f4217802f22ee06e41c187ab0f16020404294c3259e0e1c393963b20d50476002825f05f60e0c3d5878b00fa0474b14802f1521047613081ed023a572a0f6c26100ae557208ec0050c7e098412f82f907061eac217808500fe07b40f58017083a0fbc7d6923d07ae49dc4b2818d0239098613083ef0102021403f906b039a3eb2130c00504be0bec1c187ab03661e2c03e84b50e4e530c08d8ffd0b6d097e00280350366003c1f78383085e10940dc87ab0f16021403f808322323e5c25a8667038e447412f90d304c2028402b88c702be149451c895f04d60cfa130c0830f160e0c3d58085223212d403e853b0065097e0418085223201fc7cb8055083614945218a290ca22842122c12f006d06ce0028035037e0496092894d0e6a25a2092c7370e7a27d2002c13f024a001401a81b307de0204042808320d644649759145088209120d9c1250f56001401a808500fe020c19281b3087a09841f78fad2232071c77490ad07aa11a412f965922510986040808503a70fbc83541b38102021404181d320b241d483593fb04120fc40d9904a83a7021404181d325d60fbc88c41d3810a01fc7da9145038e0fc485b81b38436165a092c005006a021403f808308ba04940d989471386265422391211f6a26fc1ab912f067657220d9c035073a00d4002812508ba02140418441036644820e1c737135106ce040808314ae222448881b3134627344cf41b38102020c52b8889122247bc39f81b312be548c4ac41b38e6e1cec1308c8f1491049604089af13c627544cb92b11112244493789ce800b0204002864306d604940d989af132e4ac4964926883670014321836b024a1174495808103660c944ca84472e66419410d8405124106ce01a8081010658cc3d08411134504960028643006a04fc0928316827f00d40e14125806a09ec1b58035024a3ba4002892b0c86020409f8891082226fc1ab846b08de10f449083f11a82417c12f9658827f020404188830e6e295c4df4125800a24ac0408083024a278c4e181b308ba26b421f9056824b001449580810106049409f89af0102020c22e89970892415a092c005125602040418125036611744ca844720ad04963218081010658cc220879d0f421e7c82b845d042e11841a4905520a20f0ca889010800b00d413d808303a60494002807f1f3e071c84e803508fa278c122821b224624fc24f845c88fb020c0e98125000a01fc7cf81c7213a11f44d7821b1242127c22e8995088e448a24fc3f1223911f6092808303a6020423e879f2c66127c1f7911c893f020c24f447d88fa273a24fc45d132e1124891447d806a0494208c083010258cc220879d082222d218bc0810106252c4a389752c661e7c4ac4125806a0e74092895f0c92256c4b487350a522532092c80d006a09ec01a8317116a04941ce8649006a10444e989dd0a520c62208c0810106104444188912c8a11ac10d8679093d04960e98005006a020c1b584b304f6049423e81c7142e0fbc292cbdd22350496259812508f912ce2238449135d11f64cb84411329049603f808302490dae01a839c862f00d418b827b06d60e764ba873714c10dae04080830c961e744da900f139d09164ba873704890c5e01a827b062e0e720e9c00525d600d4392872706d611f413d84b3038e57840e990b9048a18448508675234d074e0e9878b03aa1f4c0e387bb216219d48b344b3806a0dac23e827b000a4bac03f8fb71f9a1634122447d8e4e1c94002856d006a4e842ca847d0b390c5e3a08316893f24744928357127111f6063951f22290dae01a827b073a) (q (ReplayFast.packedGroup 6 0x1ccc4df41258a66220c7648005071e16e445f886d11a20204042839707264fd4095876f0ee2265418c8d3f073a1acc25c81e10c2a26da08cc0ad11063b24002838f13621cf44a387391b060e72056c0ad03a60492056c1d3000a0e3c08e886d00fe020c056826527ea046426584c9173a3b7c18b8fd31a7e3e841668f968233047443680ad04ca0e5c095810b07261dc403e863d03a6172c9ee85b13022046209ac523026a1ca2056c11d0c7a074c43680ad0996057ca99813f0a52046645f8081010a046209fc63d10da132ca9988bf01020214c3e805327ba046609f873b0c2a256a056c11d06c201f408e80050c7a074c4418ec9117e2344040808500fe09ec3b7877106ea02b417d91b302322904a3d8317097234fc0b0825f00020e443598f891ede25845158725083a1cdc30b8f8b08963e1a12fc63d00fa02b417d947b0102021412f85431fb60e44827411980fa02b417d8704815b0dd43b7800500fa0be4208832723a2046494b8033042202b418b441180fa0204042808320b21cbc08c9296864f01f42a1815f062e02b43824317864e001217cc3750ede18f4002807d14820be418b854328f602b4193c06b13490c5e042808321ae0e447f842f980fe020c7c28391000102b60028d3f00fa00b463a86a90d4a48cc14a88b50e7e02b213dc1d3023a21b403e83950256290413d91b30a760014035880a84f70474436839502564d9a12fc07d03db0bec75941d3803223f444a886d00fa0bcc0e98d4b231200641328397072604ac1b993d3087a487c23641d38032119c5318019023a23f444a886d03a60994805878706e61e141ca8fb92e95074e4368025117e0e4c3b8852b027f020404286151455047644181ed023a04fc4f281d3136644c412f80251401074e76481d284bf04fc0f689e5023a23f444a89ff03a622fc4368081010a0c9c132926b072504fe0f6811d11fa225445f80050102021403f8083256604fc13d831704be28ac00782f905e601ac69f80a5297a3e841698f9684bf0994208800f04bd10468988529110621b44688005071e0e4c1ce806b0ede584c69f8c3e862f021404088bf2566220c00c8467062d09ee0428081117e4acc441801908ce09ec18bc9e914c626c4764800f12f909ee0428081117e4acc18b8a2b064e003c13d4327800a00641c782f9202e01aa18bc883000a021403f85292262003c1ce806b014a136c69f8fc905a63eb212fc0051316075639995f6827f04744418b5b001e1aac4be8ec9027d04760ea811d04c2097c39b89f504f20a2c0428081117e4acc34d807d146614a4a2d95ed30f109864aa87371411075640581d510161cec12fc94d04c2021404088bf2566256c4418ec9037e251a08ec8bf110600140408085027a003c18b873714121cdc5308085010222fc9598005027a220c00c8467146606fc08e41ed91fa225400285330e7207b412f8327027a1cf44b04327810a020445f92b3110621b400c82650e7a256c007894127ea3b241cb894527be251a12fc25f001e220c00c80810106262c012828592f2295c4c9425f83da021404088bf2566220c00c8467071e3b2439a825f1456298c1ce425f804a26fa0f6c88314021cf44aa800f12fe3b2401289b283ab1cec4aa40358032119c17996b114c6075200cc327000a097c00c80351492027420c8a60806b0c9c002825f006a28cc0f692bb14c107b60078991000a02040428d3f11365fac4d48265050a25a49fa873d10d627d445e84c903d90e1e007898a864f001412f832706d71c543d94327800a1e5419381b686cf003c4bb4327800a1e543cd89ad064e00640028795031e270a193c0810106430413283270e6600143ca8a50864f00143cb8326867302040428615134100d6002801906ce027401a8429067229243c68aa7147e17ac50e4339800a097c1b5833911690dae002801906ce02741b585ef14250dae00c80350852003c3c68aa7213e0a2c13c86990e32034403e836b0c6210a435d96932d0658d40e0845118950dae84f827900fa0a2ca2d86990e3210a435d836b0c66131460893ab2c6a5d1c11f436ba80657b201ac00500320d9c04e800f006a262c4bb8979132600143d8851d06d62224488985d0ac622d439f80d125222c4a01ac00500320d9c04e800f04be00d21bcc737128900d60028035116a559c38687b2806b001401a92bb0e020e1c1ce89bb134a22144448379089221ec48882eb14250e1e040808301a2427c5d0826521820dea01ac081010629444e18035213d0d9e007825f0032001404080831a7e10644c98a610f661e5c45a8eb513864304132909f0e66001412f841914a1097e00c88f51106097c1b38386878726949fa898a873b3b844c542f9917e220c040808504f60e7476482f8873b22fc44189b31d9209ea1c3c0050f6229240ef89bf1d921a1a1b3c00f11ea21b400a8005132226a4914812b27ea099484f83670bf62822193d09f11690be695989b684f70204042827a84bf006412f88f505f2001404e88f3236e220c03e8327134a29443cd836b13760bcc197843d1782029439a89ec865f1f6483d832e86d702040418414865f1cfcba788b4864f001406982f8863326c419389b285f30204002809d11ea22fc44180850e6e25844a2869b05f2003c09e8211062f25044aa8ec92566251c0df895a85f3) (ReplayFast.packedGroup 6 0x509c0dc929688eb4a6c23a954080335e7c00c44dda3e63b143508f58897f0eb418b428b8c8224d4264828b04f25e8cc0844b584fa23d44368379256a2d021c4c28b06f5075600781d483db190404d956b03d107261c494fc811302240dc9297085e04f436085a3098a07b2041c083016d004e0e480128967314439b8b2a893f18ec8e2447f801e57da23ec77d0f020d641799203284e5bca238c73714c911be97e9398884f51d42134451858e237a10ad307042a1be21d8c3b11881112e33b92ec80173bc4005442991ce10441e1c3c322091096b0c931a82832da40a0441b86ea4eea20cc621067d0c5e8f78eef0ad2111c1ba889510ea1fd4235846d27ea484407781f7062d105638e8e08882759acb14441188223644b788b7f16b62d2a208c7331b310f3e1e7924f04210f0e674885a874b0fc4b4e4391874a0e4466c8cdb01a24b9a1c8ccdb07221d0466f439187220f0c2088cdd25b6123466b439199b60e4496d802519ad104666f83c319b64d0421e841107061cdc9e98b4c8823336c1c88c81078609f447a888319be4b6c66b83c31a7e003c5e294a504ca04f400391368787336c9738cdb07220ea49518cdc87530e9466d83a919b230b466f92db2dc2335c0128c80877b10bc8bb43a999b64b9c66d80d107210e961c88cda873b461433890bc87231cdc5a64387aa4a4fd2089c1f50656044c41f825e86f73ca409e4379963e2c7439b95f684c7098c1c1878d0f5a1c6415592d5276a53fa131c37904fa23d4436837b08fe098a1bdc3790d320844068837b0c7a0e1a1bdc27d11ea21b413292b506f50e1e1bc827d11ea21b434c821104ca0e5c09586992cd61c64b4b4379801e4aac0688b1284fb34fc95d983d0b8634fc95d87991b420de45c285210b861e5c69f92bb0f32367451283a504fa504437643799a7e4aec2e187990e6e36821b7c7770f1a5e4a002c00526c10dae00297d486cf00142b34351800a49921a1c0051fad0256002809486730014ade432f800a2142193c00522010c660028350862f0014a8c4303800a537a17cc00510d10a6e0029272850b00143f4427b800a1f9a130c0051031097e0028814848700144094241800a205a009c005002508fe00287ea83c3001448141d3800a494a0dbc4cb236506cea8184850ae60d0ca19416184823744aff85712055056eba78304827f322c685412583a208fa08ec4bf1ea904662f886031af502de5c6873b1b5d02d69fa8c1e816702dc3fb942e81631ccc5c440ad8e6e2e3a054c737165d021639980838e6e2e22040c08115ee17c46c240818dae36cc0408dbd080a1c743e28d850bd236b2040c5ef1b0901fe03f83070616395203fce3d060638fa03ec6df0e3d00d608192f28033003c121400b9dee3cc43678f3e80135d4c58384dd16b60ea2003c12b016d0016002800711ea00d400280090016001c47a879b06d5002e004807d0016269401283788017002400388f5000a53344d640099352001c48488f5112221e4002801908ce1ec400480b501621e6c3d98a61088e47bc777873f0c86002c36286c900fe55e41d997eb28165b3c2ea91ad0006101c0b8815b1056232ca5d82190ce21964040860b23961a32040c005001e0dba005c0070032224443c800b001202d405880b30e922374412884d05360ecc2ea83f902b501fe002800711ea1e6c3d98879273e1b24abc838680fb01f44e181b7010600644d691af110a486c0028881000e23d43cd87b310f25acc054800b016601fc9cf870f2826482203fc083000a00644d691af110a16fc528407d800e23d4002807d257601fc0408083003200143ca900f000e2244965875d135101fe0408083003200143ca900f000e23d443c800b016a02ccb598881077a4aea03ec00711ea001400c8995257624248f788912bbe1d744df4007801e02b40028007006b10642e187991445001e03f8265027e01f4390835902c20064233808514c6027c0f0801908ce298c3a8834f085a0bcc01a873f068209cc3c281911d2a266c0038a0a810b006423380a280fb220c00c8081010a01f4408897880fb021403f826502c204fc056888310da001403e8ec9136626543cd92290f6604ac44d839d00d61504ae54085815a220c00284190b861e644c18ec9138501fe0568005023a01fc09f81d3010a266401281b2810b21b49fa813f117e021203fc161027e001409281d3004a01fc0358a0080ff04940e9813f05e621b400c8467000a1ec403f8083004a029408c8db7080e3e5a0f0c8bf000a1da43cd833883a702b443680050832170c8d88992824b02b4002811d823a220c43680190102049208ec11d0b8504fe09f826102c317ec002413f801e05840568005027e074c4b489610e1e1ecc3cc895883a71cdc4c8826b149104fe0b0813f0e6e1cec5244161800a1a6c1088265001e04fc39b873d0a6e27d209fc0ad10da00144a093f5072617cc4a24125824a42947648366824b25e49fa8994823b220c436808101061dac209839312f1046600287ed078502b60078119015a1fea08cc119015a23cc8db800f05e6006400287b1130614744c98799065e10f42238d2112ed021600c84670102021453189832a2a261208cc00f015a220c00c808101060a12056c8831d9202b44078119015a0e3c08e8883024a099409f8ef3073904fe05688831d92))) (q (ReplayFast.packedGroup 6 0x15bc076807d041615bc05d878d0f1601f4055871f0d8a082c36f86e50a1a1ddc112820d2e461ca2105c21f041502ae7028e4b0156087a118c21708c50396702808f858237da020c08f00fa082c03e803d0f1a1e3c10f8df51bf237f4195806909e637ec268853d0a8e14cc6ff8de50abe0104072830b23e207d41018ded23c2380a10fc03d0f1a1f3c3c5878f0a1a140473d8e6309a2151c29983231c2a0c2c471817103b5082e6f785011c8d023e03e856f011e37bc076c50d01763912047c08f01da1e3437286df0ade1b143c7820b0b32134407d821f044b00f46fa850d1cc1082e3e6820b1a39087e106850d1be2160c6f2420d9c9e160c709420bae464f6a0bfc78f09065d92076ce05015715bc05d833a811f02ac702808f060d02ae3c6878b0e3d029e1358bce811f1e343c591d50e3e3a1c2808e0480fb01f405382b30eea0b343bb805d2ebe1bec0478777264a1ca2053c07d059a029c19d8e04814f142c03e82cd067637ea047c78d0f1e129c29e84d880fb01f46fb8e6b00ba023c15b8e752ebe140c736408f80fa39ac6fb803d0f1e0b84953978480fb14346fb40538f1a1e2c03e403d807a029c055808f00a615f405d850b1bf5029e029808f0afa47cc1a087cd01da029c6dd8d1d06264e1a076c2d11ce2014c04782d10afa02ec2b180aa811f023c05587010f1a1ddc3ba878b0ae9023e01e808e815700f4278408f85760ae46fb405380a61e343c58801011e0b4416a8e74811f014c01e878d0eee1e2c3949779007a47cc6fe878d0f1e13ec15a855b1c01014e01e820d28e61ddc8f98728807b014c8f987cd01563474be8961300a647cc3e680ab1a3a5f442a691c9011e1e343c8804b007902ae3c6878f09a202ac1698e6b00a602ac78182d30a1239c2055c78d0f1e134419d405381da0b4c73680ed05a613f473884f701da0b4c03980532f525e64055971f0a6605fc47182079cd6151c708417f82e2081c0bf40ed8a2e140474340538f1a1ddc3ba878f0f220bfc029804b058e51d416482b12a7613ac10f405385fe082c02980ed046247248f9899d2e6e0074362803d1bca37bc6fd8dff281a14cc11282bd1b5637c470394f3296a212a112c50b1c0900f6118899d007a089419dc517060f143473f42258f161e3c169986d044a05c456e42258cda0894183823d1c710c1e083857e844b041c11284670afd00f601e803b1c8908c607697a90f9a1f3c3e3830705a65e64055823124750c1e07c932d043f087c15a84791bf90ad627a85031bf503e670c8e150a063792076c2d505760b4405387750eee1bec3c6878b100239d2053c2d105760b5408397a90eee1dd43e791c923e615bcb9b8031003a1bdc03d83412476358ca9e9387271a5962029c0a700a60b447384053814e082c15a82ff00a6380474185031d160b4c73840a784160ad417f830700a65f3c17f820b056a0c1c05381710f1a1e2c16982bd01da1c7a053c78b0f1e2b72029c0f90f9a1e2c3c791f32fa21534053801d00a6139c06d8add2b0a0dc2183c7cd2d2a0c1c8f997d10a990c1e1688e6d05a20b5427d8e74856b1f343c6878f1c2e0ad470984d11a3a153c70a84a709fa135c0288de4856b141c2848e1905aa3792105c20b011e0bfc3e6878d0f1e156415a83070676347426883d709c614ec6fd44e38a1e141c70043d78f1a1e3c3e6808f05fe082c2ac82b5060e0cec68e84d105a2159a19dc7010f9a1e343c78e830a0e145473d83d71bf90c1e380878d0eee1dd43c5833b060e39ec28785b51bf90ad62ac808f0b160cec74384e309720ad219dc33b2f521f342db42b586761f343c6878b057a1c7c15a971f1a3a154439297988b6f3474b8f88ea8b17156404787cd0f1a1e3c2c58e8b1d0e347426885051cfd162e2ac82d305aa162c48d8df68b17023c3e6878d0f1e134468e8e6c8ab314042ac44e386765ea43e687cf0f8e041c2c582d306e25e6405582319ac608c4271458b860e39fa2acc4ff09e3083470282d11ce9124e3e6878d0f1e3a2c70284f11cfe0f5e268931f11fe014490b4307820e0cecbd4878d0eee1dd43e787c70f1e134447f853d2cb21ca42c580ab2476358c9c6823109260ae4b98420b811e1f343c687770eea1e2c3c7820b09a234741eb85590e02140c18385b5857615d637d8800860f37cc1838dee8417082c3bb84f307ae47cc39745598ab20c1c72e82d31cad156672582d31c810f5e72383071cb5082e72283071cb105fe0bf820a841b0b4c16a8df682ff37dc71c87cd0f9e1f1c3c787910ab205fc10691950d7d082e71c87cd0f9e1f1c6fb855902fe55a435f42078f9a1dd43bd87790412082c103820507ae39cc313822b0ae9162e06c80c901b61ddc686457f8eee253a2bac78d0f1620cc3f68cbc8ab3156471745679ce2158e2838e6a8ab714f426840ed8d8a37dc0018e4101da13f49708e6d0ff21b7c93694f31ced0ad63e6878d0f1e041c15a80cf154a166215ac7770eea02ac15a45599bee05e471c453f9d163814bc8933d0a1239fa29dc5151cf90c7e73884fd1cd90bb6176965b063d14c60078280816704ac059452b8dd61d64a3f4173888e0dd43ce869328da1bac484890b122209b413386af10da23a443d88d5112a1b44914811113e211b425181730bb607cc0024525888e3f4204cc099013e34841c1931d13b2) (q (ReplayFast.packedGroup 6 0x2324130830300ce0eca047c2f3085a108c03fc19b0e4101f6435886d236e2244bd087d880c71e5422f9137294a1fcc3a18045060249fa02fc7091df9014e07781f703a501063ca87090ec21d5ca869825179630cc643890906ea220c60e88e1081900f602980410f1a1e3c01e805109a2247c26b403d80fa014c020878d0eee1dd43c5805f007a01fc400403d80fa010401e80530eee1dd473f84f31d0e01fcb9b403d80fa014c02087770eea018c02f803d00ff0afc37b405f80be01f2031c0530f1a1e2c031947310023a1c27c8e8a80fb01f473684ff00c639d203ec04100fa39c40298775011e39ac2858e7505860ff4b9b407d89f21414736808f1cd5018e02980410eea1e2c031403d811e014c01e87cd0f1a1e2c3c7880112ca3a3c7338e8b1cfe15343af898080c70b0c1b7405f85ae0102029c05300821f343e787c701ca065c16b805f1bc213fc2858e29011e389a02fc0e500a6010406e803d0f9e029c19183ff07da0c6c17280f500fe017c39f87cd0ef61f1c3c5878f0f22018c5f38c5307220dd403e86890c863b1cb318d790fba328a06ec2cb0081029e020805301ca065c03f805f0f1a1e2c3c780eb014e2e6c5ba84c100c61f343e38e1d1c4e05fc06e868e814f01fc020805301ca065c3e687cf03ce0ffc1f6805f007a03b470e8e211c36029c18084691c3e50a471240ed80be1e2c3c7806321fd03ae020805301ca065c03f975481cb039403fc05f00a60104039803d0f9a1e343bb87cf0f161e3c3c880fd03320b2c8fe807b051e53bc02882d7064603ac110807f25120d1c39282051d8a15443a5966d029220042498e7a81d700f43e783230f9a1e343e3878b1bc238747108e2700021ac41858b9a80bf014c02080eb03321e343c5878f00bd03ae07585ef109103ae02980410f9a1f3c3e380e5032e17ec07582d71bc103ae3c6878f2eb9039602087cd0f9e1e3c3c880e681bb1e343c79780811f01043c6878f2ec1014e020878d0f1e014c738808f0a0e13ec73597611cd9023e0298e710f1a1e2c73a871f0dbe13e473640538ae60104080803d1cbe1e343c58599011e0b3c029871f1c8239b416186c50006160c2798206811f010473a808f1cd60144baf84ff1cd9023e2858e7480fb1e2c3c7910680c7178c4244049a7ea31ca020c0630092010401e878d0f1601f47008df1011e37ec06e82dd1bde1c7c36285831bca5f4427c8dfc81bb1e343c7807d011e37ec0208e0128ea12946fe84fb2f05023e020807d0a0a380203ec04112360104289977f0f1a1e3c26880410092394403187cd094a5f44a3a97a71c2e3924362858280c7010401e8e650a2637d2024c04101ca1e343c5804900c620047454063858239c2024c03d009203943e6877b0f9e1f1c04780dd0582018c17f80ed235a3ba41d583e707820fb41e3842100fa399c7258e791c660c2c0ff8e19039a071c6f0849501d501f601e878d0f161e3c3c8807d0426193c07c8e2d1c4205e40e28e3681f31e343c587910eca375c68495d91c86387423481c51c6903b617f82c10f1a1e2c076807d153903b601e8e671c960c0472e406381ba0b04047803d00820124bb580e50f9e018c23383e7235a0c6c0768e671c963974125885480c70374160808f007a0124072878d0f9e1e2c3c7879101f246b41e083ed078e018c03e80ed0426193c191820b0eca076c6848e1d1c8611a40eb8e34841700f47108e2d03ae05e471b41db8f1a1e2c3b286af1bad018e01e804100c6399c73c8e3303fe0c9c29f8e8e81f30374160808f007a0104024976b01ca1f3c18d80ed1cce392c72e853f28aa3a3a076c78d0f1601f49bf40dd811e00f4072878d0f161c7c17140a78f1a1e2c3c880a719fd023e02482b71c75012602482b31bed0126072808f1c0a01f43c5878d007a37d40208e010eca375c52c8791009203cc3e782e31bde0374aec826b06460c6cbbd91ad1bfe0f041e385571bf237a419581ff03a5039607c80ed008203940ed86e50de23a2c747820b1c960acc73a420b8ebe0cb43c6878f0a1239fc26897d10a6649ec70c41db80820394076979105820c7a072c0ed01c903e60768041007a399c7328df50dca13f473140ed807a03b46fa80410a2a3992076c04101f203b43ae87651d1a1bc402085031d0503b607c80410f1a1e3c27185030a2a3a0c73e93230de21344be8805d1d1a14cc70b80ed1c9103e6020878d0f1e38043b284e309f637ec6fe84d12fa24c8c37885331bca01747038def01db0cb493d407d8eee34fc1a593ea80830104380807d007a1e343bb878b10020b740ed8171041614cc285820d0a7a151c39486f101f203b4aa1420d8a2e37ea105c0410e0201f401e878b0f1a0b8c0ed83ff05ba200415587cd0eee1dec3e787c70f1e1654268971f086215bc3788d7f0b3203ec191872b0e523ba4a6d93ec83b701043c5878d30de181c02085fd2eb503b601e850311c6398c1858e4681bb37bc3588dfa80ff00f403f8e0f1c160c0470640ab8ada0952020c04100fa00f43c6878b01561c7c36280ed1bea37bc06e8dfb09e637f42b786df0dca381c6f897870b06212c6f288a701f65c8c2cc8dff0a66245a06ecdef007a37d43e6878d0f9e1e2c3c784d10a8e14cc55283231bca05fc18589530b22164c0ed88072eda213406e9787069237c2076c07d0416) (ReplayFast.packedGroup 6 0x56b4773834f04ca0a54186840505b22e246d782db15621592059c0ad0102111c1ba80b1010618ec3ef82371f0208843219229277604ac0aa9688815b02b40ed8c670e6e2cbc5ad80e48163058410e80b1016e02cc10d808101060dd43d0844701d6287cb638265052a0d6c6be4161843a0582058c0b10e7602dc059821b01620bfc040816106ea111ca5d96c7111e46dcbe3907b1b0105860568160816702c410e80ad043e02cc31f80b1010202dc0418375088e07c40e187df1fa21cdc6c041c39b4e070c6d441f1810202c410e808303e2369438b8da928ee30920f8c1f1010502ce10e80ad0166058611e8c668167089404180b30fbe18ec05b821d0102058404187df1d76355a112c0b3043a02b40588081044a356c6ac81c3189102ce10e80ad010202cc6314225843a02b40588225043d08f639b80b0844b020c3ef863b016e0584040421f8e6e319a10ec73b0161076e0568c64825b026439040eb86ea111c43740b18162119c1c7812d0876555c041859b016203ac6bd80b708ce318c5928375244a21e443d886d112648a408cc18108d903ae04080b108ce04b421d8119016e086c0ed821d0c7e03ac62b8d7d06ea111c21c886f0256099439c8d1b014a147c26d40eb8436192cb9980ea843b02040598c490bc2315a0edc0b108ce0e3c096843b2aae166c041412d8232087a058c12d171a04b408c80b082f30dd4292412d807a020c3ef849e8233020c08c87df0ac2046405b86ab015a020459783750259058611095b4825b2cbc22380830fbe18ec7e88b788233046405b40e58e6a30f205bc081016e29bc072873d1589039605b8a6f0106190407295dd0b2e04b4135942306ae2bd2096c0b714de020c0568179152609946128af481cb020c24e80ad15e22a4c34d80b30e3a5a6a05bc0b7158a2d6c25d40b78e6a2bd2059c447016602dc56980e51122242423686711ddd0396223886d11064fd491480e504ca04b40b0846b069e0c34537843b06364f0c179859682c30874449888f10f646dc4f88f5f1ddd0396914812d27ea0114132892d088e1e841ba80832e66287c2f0846d0c9a093c449887b13e200142d295c50d5a1a5c57896fd15e502de2238439246e224c43d80b582ee27c2059c447144e00dc57785e72b6a04bc435886d05be46dc44891ef1dde11ac236833703ee15a40778338815b020c05992f70166020c05696a9171102ce0598daf0166020c05692a3171902ce05680b3016a4a8c04140b5970e17a45bc40b3810202b45c480b3195e11042438564816728b45db40ad8e6e020c6d7871d2b1a020a042c3770415020e0728085016e003c0428bf9010633bc0568a3501ca36bc05a827d176e23d4658886d06ee0e4c13280b30e7234b205ac0ad010a03946d7806b0c35023e13283591e9a023a042c733010203940078bf7145a020c6768261015a4aec47988fd236e02140318caf176e02d2031c44100c644e2072c083015a034c072816119dd039605681db01ca15dc2fd8d5a81cb02b407281db18ce09f447a886d01a6003c5fc869b0712258c13292b5072e32c40958d81040e17946ad4207885e09e431f91b32cd651ec51783f73021076e39b80ad01a617bc5bc40e581020eac056869b0712034c0078083088e03945188bf9171a16fc22688851126242c1aa846d23de3bbc10c81f70e7e15a418c96cf281620fc172973f196210bc0ed8265027a057c04486410a8607a20edd28102f619c44ab40e5815a034c00780e5089a3ac2072c0ad088e017c069800f06ae2c645c585bf213e242c13291ef0eba4a6a05ac43b18ca020c67680810cb60eb418b8bf681531a6c37f946106623b62041c0a9016a020c6d280ad0bd635f2041c0b50152020cbda8c64810708f431d80a9010602d4657800f17ee02b4040843508920db443c89090a9203946be40b58e7602d40b3c733171902d60ed8083001e02d4056809d01522f541b4800f00320d94052823502ce49120edc0b5015a027413e88f51a7e020c054800f0102076c13294a50dfa04ac39c8c91283e006411a836483b70da426d80a9251502d6056809d1a7e020c0078081130e26e439d94a512ba0994a4e408381060da405480ad03be0bcca5e8206810702a405681df010502a605481db015902a6056869b071206c400a8963055a020411280a9016a1c04a638585090502d605692bb11ea21b444180b519622e3463383092e7d089611280a9815a0ab400a8261015202b40d882ad0e6e2e1c2fb8b6c84c31c540564225815a1a6c1c481b112c636a41128701298e17dc2c28d5a844b02b400a8c670d360e244b18081257611d494d88f51ab6099443695b5027a427c0af8af50c8208941a584c5046a08a463a803283b7003c5fc82ad1d6102b605681da84ab10bc1c1931d083e3624b62415b8e7e1d040ad40b381663722112c69b0e52113cb6740ad9b721ccc6d88b5b01590886223886b10da46dc4488eef219611b210fc0851719084e47988fd236e22549a99824841b003c8c8420b91fa225447a88832c8a4b2cbec9624840f34ac39a861a83b734bc39a8db8833b1ccc63340eb81d6319a0cdc0ef03a5010602092ba82ff1ccc6d4417995162bc20b0c73716a1052601e8e3081f30ffc0b040ed87fe0672054c475015103ae3998c6481cb1e7c2ea87da81bb003c60640a7911a))))) (q (q (q (ReplayFast.packedGroup 6 0x46dcb718c0b27ae538cb6194d91976190cbd887d7034e1cfcb8493d085bf06f431a82f314c64c0cb028c5f27190b2621e84471a4231ca163c4871fc90af60a194aa857732ec43692050c6a04ac0d386e11fb10ad60078c0a838718e40e142b18b8261c2156d15522a2183c833428b9d9e183c791419d833a535a05cc7df2e3a02e4b7f4227814a0bcc39093e5176e352c14183632aa60d7a044cce5055a0224951985281130a2c0448ce316b6614a044cce7051619040448ab30e762d3c21d80a50bf6089c0a183908517332467387390e7a0aec6714007a56a48141328006811302241588ce28113022413e88f510da27440078263178e0ad431f83cf04ca2ca41cb84c902562c8cb35828a8577034c5a7408982e2022215ac5ff07210ac63998ce4855b1ccc671403d807a127a144c03d0c5909be01e8a9084db00f4b684261807a31f20fec03d03f9097601e9804849f00f474c424d807a0faa11ec03d2a6d089e01e8b3a844b00f44294223807a0e0210fc03d244d087601e83c4842300f4239420d807a2402103c03d0db107c601e91c683b700f49be411b807a046a0e5c03d29c9070e01e9200838300f412e41b1807a520a0cfc03d237d067601e92de82ff00f43404173807a1f4a0b3c6dd0649059622e842910861d3c5938645221d05863d383b882b309bc8ec9884811304f40448265001e181c2fd8cd314fe2a3c38a929a82ab34742b79546827b0224059863f12c604f40a1966b02aa60549fe4155816604f4267815512c618fc0a184128153133c26389630c7e5a0c09d820707c206ec054413d827a5552058d4c7099e131c058413d8166258c09e84c7099e58a40aac0b301121ae4a63413d8166258c044981728210226059813d0d3608445ad85fb09660564059889b0d3608442fd815511e646dc47a888310da003c2418795027a1a6c1bd821102be190444d81b1075247bc2238eef0e7e4fa432196cf28160864172853d0a861a2cb9f80710f9604ac0f4922901122ee20acc0b30d3608442fd813d16b651c20aad2bb18421eca08ec633010102ce00785fb011e01ac0aa81650f62023c389815902c24aec479887711ea21b40aa806b09a202cc20381410fda19b42238167023a2f4c8a081d12bd657dc2cc858922a5059e223879527ea48a413689f10fe637149f4416196ba05660aa808f02b204ac389806b02c24aec47a886d02ce48a45d6416780d660a20b2c73918750586047806b30521c4c3cd87b311ea21b49148b5882b31fb411b8159283e17ec0a5c7330295056603585fb1a29055604787ed02aa050c02b4155811e01ac39c838c828302cc6a98141028602ccc2140578c764f8c6db82372a524264a4594cb0f063f4c02b932d03ce1cbcc1b868d05f60b9a0a0c0b3011e1fb431d806b02825ea42a085c6828301ac4b9408f8166023c2f78ce2811f023c21b8155001e023c3cd8141163a2e6438a87b311e623f48db84be8283111c3cd81412f7d0556bfd808f811e618ca65869e811f02cc0078d53011e17ec5f1408f811e17ec6268d6d16e21e6c2238d6902831c54abf40e58ad20d42047c08f0bf635b464f8d690e2a018a047c01f0bf631343cd8d690e2a023c94d40b381660274c3140e3807a4852059c09d2e761a7a056d73b0905020e0408083298e02b40e580b30f921a6c0d693991116407a059d399015a483c017802d0d3606b4058c9632c5102b634d81ad27aa258c294929102b2094ca2d8c2f2809020e04080d10f96038c05981cb0f92258c9ea96933022020c34d81ad02ca531c056815123d5020e01e93d50d3606b43e580e301665a4c0b294c712c6604405691eb23e614b40e580830f9202c408d85c681631f2c3e48141016203940aa87e5046611442474155807a1f2c55397df14a6237c03d96ad26b2031ca30819f0d6a534a072c7c905121f8cc3340ad8f961f244b1955327560704ba380ac81c71a6c0d693d512c61a7429491eb298e58d4a2d8c9c81671a6c0d6939927aa500c2698c2323d502c601e91d71fbd02b601e963517b2598c5539380810702b4a9687cb04461a6c4b181ad298e516c653859525461f843e49399203e23e4297888b280602c4041848d05fa02bc22e80c700f6038a056c7cb04461f2405640b18fc21f2c3e496352756530c09240ad82e2258c34d81ad298e516c95193992a5a30a480f88f90b2a222c57f807b018e56749d582fc810714bc4b18f2c810302c40408083156a17c467040838162020404180ad0166105467540b3816202042f48ce08163068c04140ad8106068c056808130b102b60408083034633b2040c00f016202045f48083015a2fdc5fc85e9082a0932058c08106662fa2056c20d01030204056873b02cd020605983ab010602b404080b10e661ce40aa866d02c21b146968a311b3602940b98cb10e7e10141fd96b105e64fc448f80e5157e0f943654161815a1ce4399843b01660eac05884671a5a28d46da8d9b014a1a840068cb105da089c179971723f2168a0aac083015a5d1405b87df02fd02de01e91c48167020c05880b32b5602dc6d485e91b0103963308da2816f1ccc05640b3833a02b605680b30bd2360439b873516f22d6c68d40b3816e36a439b8735016502de0418415016102ce6948b5b170d02b604080b31b4a4d2c0568081088e0dd405880832a1e) (ReplayFast.packedGroup 6 0x4f415187832f5a16c4265863f003202b4059868d278a11940f340b38f0608ac11d816901aa030c17d93fa815b1e0cbd680410b6204f431f80190f9610bca27868f02d208ec06a93fb018502a602f80070d3d024e01c8041027a0934bd48454810b017c00380412a52618a031c5ad0101017e01c8537008100e6020813d001e018c01c80d30aee1a6c13182790152621c331846f073d00e6056805f000e00640078041027a04e45eb80391995018e21d8b610082017c2bb869b071209e474a8a5480bf006400f805f008204f45db842f001e2d842bb809301524e6416682cf02b20e7a02fc041027a0e0c21785ad053245fca4f81bd0cbe294c32e845728ba47cc0e4813b29ba34e200cc019031e017a00cc063010a00643008b90810b005402f4063af6a017a00cc01900bf04f4020401980c609941b4805f045a005402097a919aa42d411a863f0032431c0a1809f2b260c0c042406380be3d0c00a827d11ea21b400780070832018c95a85eb17d9018e00a80070bd632a202fc00f2f520a02020c04101a632e2020c2771972034c02f80b31a7e32e402080070bee17946c38a1530ae08f406e8bb730c2018c65440ad800e0512047c0ef065a039202fccb901a6001c04780ad000e35a466b8d6d00be2cdc1c1814080bf34fc0038d6d197201049a0805f00c61cfc6b396c9193d05060038d6d197210f49e98b36807309f447a886d256a23f444a8d3f259600e489c92af01de1d6494c40dd800e364a049c2fb2d21010602080d3001e57dc2fd8b148083001c6ea8041001e60ca020c00701ba003cafb8141177a052c5e584410e6e084c04980408297003c11e83788283052c23397b50281052e0078007131a0de41138bd6822703bc0894139800e3252087d3e5248e3482045c5ad0b5e1e0c0458540800f1ce43998006810b06bc43f4007810a043c0038ccd047a345a087c10f000e3512087c139021e11fc95d837704165292087c10f000e325a087c139000e043c04282f302960e0c69089d9087a241422f873f27e24f64396878303a6075404090e92b750756bdc829883a718dc0a8414b8d5602ca09cc6ab2fad043e35580b30296043c0e997a903aa001c09c41d5810a09f447a88bf0706348417989d9087a069c9a0873f0e5a146c95982df0101074e0038c388297052c087800703a61aac2ff8ac883a7003c1f48085086609f447a8007175a08d41b48315248a10f41b6414b800e30e439c827d11fa225447991b7000e021417f86052a2e591496580390e6615a407781f7065a27cc0e9410f800e052a035d5f305de1152003c007010a0a0c0358cd51a7e09f447a81d504ca4dcc26084b90dfa04ac43692b5021e1ccc65089c1159d043e035809d0109001e0038085087657cca4d82f108a9001e0ea806b04fa23d4441886d010a5ea40038bb70e6617ec650409daf722eda042c73b010a1ccc5d2879512ce25ac3d8800f0a3a02741f3827d11f6235c47a888310da23cc69f84672f6a077c5c98b452e364ad4022873904ce2d9408782951dd20a9c1558ea7173e1a443c2877d05ee1b54b5a873f0e8e0444251872d17ea09ec11f852910c22164040835d05d219248749113223a10f410a410f808a0eac001842b27a24db40d3810f087a0cbcb158695279a5ad42d58080839b189404041bf940e0202042c73b0d5618642a9827d0d56003c0df8733096a2d0458f8085174906fe546842f037e01ac040827d07061ccc39d8ba5076e2e020ddc3ab0746326a0d7c1bb061e00ca024c1af00920bb20d7c2fd153a370c6ca85e11ad6375c0248cff2f3e12f2024c04905690266aa989d8809306bc6ed8d951b1a1e7c0248b9b01321f6c488889508d60d5c6eb40998592376a024cddb0592376c6ca879f035e36343ed8909122221b444a846b069e0734527835927ca099404c8048839b32ec2338b39058e2a720d7cddb1b2a0b8c0d78301197506be3cf82bd19fe003c605840908820ddc0d787db121224444418895081e11b410c82ba835f003c6058377057a33fc22086350c16190c32b81cd10da220c1ca83932c4a103c08780450496069c0d786291062211413882ff0a524c320e6c6570caa0af467f84410cda1e7c0078c0b14962244484846d08d61f64077832d06a2097c92f83070dba04bc0e68d6a860f195c0078c0b06ee0af467f84410f3e182c0d78fe30b523fec1ca82e510d61d9c3f742e39b2a0af467f800f1816370c16482e3256e192c639890906ea5ccc4368883043248a4095911119760aec20742bd953a3f9411e82fd046a507c6e182bd1b290c0e01696f686032a748988fe485fb2c1c6e185ed1b290bb60718cfe85cf444404042e38592370c6ca92b7122222541719237160d0b8e6e182c91b2a4adc48888951212220c4368eeb181611ac236821905c632ec491936d256a0aec1808081173610ec17342e39b860b246ca92b7122222542368219085e0b8c04082e79b2a515c0d397630c7e48ba171c2c91b2a0b8c22c81bd1a1e5d8a171c38322fe5b14bc5808085932a7423382c91671087e8d58190839b18fc6ed85ad14a65b8c540812b181607344359205197610bc0de949f03923a520e6cd9514a646dc3cf82e70b5a0b8c10f93cd0a52501433d81cd12750b9e2178435039e2ce455042e3949e18fc2d68a8114a604ec94b879f253e)) (q (ReplayFast.packedGroup 6 0x5a2c48f989b0366153a06ac1550b29030e39980c2815b0dd43d08a1e8153535c2e240a1a112469430791a2813b03b40104099a06205f40bd8f0f23fa42ba046cf350c1e3ce2040c3170151011e0a5873501a500e684f824a8013026402380090e6e00962f181e2801b1a2445982f6801300940068009037202b4217813d01aa1cd40e982230d36604436084cd0066554c12d82fb2a9d00360128021006200240dc81b5004a02b404e80d51aca352cae78039011a02041114009813a18ec2178025039205040e992190012079c0f58237045605fc006802f123e0234a77874b098a1c7c381400d804a05040e9842f013a18ec00481eb0142079c10c80dd2432072409e80ad01ca03540088299087a0954972800d04950026217802501aa02740e4814103a6072c22a9219001e02b400482370456075c0bf928f23ca530402d825527020ef2004c0250282074c00486a70a4e088c34e84c50e3204d46804009885e027431d889d03d2009406a81c90282074c0e583bd006646ec11481170012088c007869b29de0f4410e89328283009439a813c815b038c04ec0252ae602660128021004a14dc1114047804a011a040c4c5099a44fa035c0250445011e1268140804b084411e806b036a06e40128039013a007ca1d9283008d01fe39981e2804b084411e808100d606e40da801f0c76009421782f3083e5d0c3c387850706509c03f87f1280e51ecb7991ec81034f4c108806b070606f40d3823d003e0204460890b043e5ac428d873f256602b41c891ef0289020690d821106fa06bc1b9806b047a4ec403fc01f00fd01ae217972f042208f400f8025085e020411a809921b201ac13e801f05e659041a6938e84fb18ec09d830280d718ec21780a52e2e01ac0bf81eb241a04ecc264099842208f400f863b085e09f40529717001e05fc0f58237251e4794a70809884fb00941164235842200941159717045902063c389d88033006404082df0e61084601282110459011e023964084230bcc0528641039652f43f282110469091e84b827c8427084c8b241df810a091c00781df090e147218dc0d90192033c933431993b6088a18bc73501090c5606e873701850c2e00781ae86133afc280902e86033cf43418ed6842b3ebc895830b21c1084e8b3860f20d9070e4ce8213042a002cbd481c30d46572a0e1c1c304260854380800b0f525b5cbd486fb038258a42618594842b002c0e187a92f521c048d9899d2b11084e38081c300161ea4b6b84cb0b29070e0e184c90016034401041c3800e084c00597a90d5e1ccc10a82230a7a151c350872f2ada070c17280c3010a1a1cb0681de84275df400382130e220b1e2f481e282f30b1c0e6400b82f2002cbbe880082f3068c00585950c7a4e84bbe8301075605e48ea8315060e597c7a288e706110c560bc800b2efa0c3c180844725f10c3e681870719f90c2620887071b250c1eaf581d10b390c16473828715d10c060bc800b2f5e5df4638870702f25ebc63b417980161c2c3888595099236fc38585e90821047e09580b180c60b1c2e3407db0520ec2005c7010162382405881a30e02003c8c396d70f561e4c0058411023e01f42f88b0c80fb04ac0bc81dd15322c2c914844700f905e62f88410823f17c455d400b8162068c38087c5001e461cb6b87ab031604ac3c087df0c6e4754385870702f2002c10c867d038a4c9c18081d12d8a0c1c08f830515790c1e6858da1198a31ec21f88e6860b047c2f88088823f0c1408f95a7184d0c16b9982210ca248a45f841798c6e13245828d931bb2302467e817918e1002e3ef88b30e0e1c2c0c58fed0b3257ac0058b051bb233f46388447050d0c0633e82fd838a06fa005cfed0fbe475445985992a061c049fc82b30a2e002a058c7010162200217bc60b0cd50bbe305887e8103189c04042ed8c520202174c62b01010b8e2948080837b06f404042df8b660202164c63501010b1e3188080857b18bc04042bbacee109212dc25904b50ad64b1925c825b5ee409642b189520ac2155c47b28950a9e3d583a484c710bc1314299885e613a002c0650009096e151825a852b10b42454283af5a48ca11ad7ab17810126b048048835f147411a87350e6606bc140cb5b000d09f660b93fc84f7175c81d42778ba217541dd42679086178c8fb416782ce0cfa131c38b155104a6094929684bf3af4040404981a2092a003c0070091056e003815a849b001c87f4009800e0022123c007048d05b6003816c8497001c182423f800e297a11ac00725dd051e00381468043001c010422d800e3f92111c0071539085600383a08427001c52d420b800e18220f1c0071b3d077e0038d0883ab001c68c41d3800e2d9a0d7c00717b5063e0038d2482b3001c667414b800e34d20a2c00718a505060038b74827b001c5d14139800e2e52072c00716ad03760038ba681ab001c4b840d3800e3732061c0071bc502ce0038d46815b001c6bc40a9800e3262049c007168d02160038cc280bf001c59a4057800e2e0a020c0071ae900e620e92ea8033581c0404007808200643bf805f000e4f8cc3140198072010404284c30996017c09e863f0032024c3c187870b620ac4bd6826f19aa0a8c0548057015a14f42a382230b22164c394872f0f96331c059874b2ede078a056c04100be00e426182b100ae) (q (ReplayFast.packedGroup 6 0x30c46798711121a1e843a083750d26173c456406181c6001c39b92a314d100be003952d00c200bc0ba8f0e805f038c03081830132000c06690e1010e0eac27684eb01b20744017816f1391033603095e922a60b3c28591688133001c16186f306fd021e030818300f20264066916b066e120427680d92bd2454c285916905aa44ac04388371f5d03362be8754810f021c0c1807909b902664b280cd01ae036c27784b11d890186003818322ba140427f84f31e1e45a48a982d52256069438e82c3059e3f4c00190e122ca02640308f11035e451c1a6834522d6446c36797e680c3001c8ae85011e1e060c27f91690e3a0b0c16790e109e6454c7e991650132035c25080030492009c16a912b07560184857816f01de000c81889c903e60d341b3916a80c3000c1248069031a064c81889c91ff204341a68045050a45ac42580608133038c2808f0f030605741d58099031a50dc4e4409981c605741d5855f09fe45a42808f0f05aa44ac0018329013242bc0778113206227242eb947908c6083c836411381c6157c034809907ba044c8a3415d81c6001c27f91690a023c3c279915305aa44ac001832900a2060c788884f109a1b6c0d7914702ba42bc05c80ef24aa3c4c81881ef03ee06241ee846122ce1eac1c18163037302c40ed415d813206340c990311ff2175c0ae41af89420ca40d780ef215e06340c99031012a3fe20d7d25b109a157c789834303ea40c40c690ae834b13fc2808f0f22d20b547d28faf225601a40c182cf21c208541618003065209242c188370902018426f916b034a0d1c1a6911b228e498422292e8834b038c1d5800306521d5451d81d122ce451c4e48203031a47fc23490ae8307032c0c1915d0a0213fc2798f0f22d2454ca77806d05aa3ebc16182cf2a0644ac00190e1188645aa0c1c0cb03060f247874183819605d628695e922a5032ea9680068133032c0c1809902e9068e2fe8603006d060e0d190af01963c3c0c381831ff1068e06581851e1d032e003800f034642bc0b8817b030240c47fc81172df618fcab496ef2dfe032c2cd41a3800e038c0d18171034a5be4916820907a60b0cac641a5800e068c1d5817126025e54a7782c305aa43847d7800324e244aa0d1c0fd02e25bb4b53903102ee3fe2096c0d90192036c2b8812c80134f04004418f9b9e0a7439b8735172e2d6c69b417d8c7e57a4ba8417982f22bb42f48b0082f317c43018d8e82db3d2c003415f866e07820adc0070fbe2efa0acc3ef000d055639b8a708127024c176414b8e3a001a0a3c8ff0a69050698b8101053d04f6122833e82731cec6e04137805a4da419e412da4f200e2050d5490b290236050811d025a04dc287808d1da904de8c7860f20f904b628a85070515047608e85150a0e3c9a08ecf390a1e464a050c30120fe1424050409381260ab2087c1bd05d1039600381a319e2039419284411a62121c5c840e581ca2e4207cc1bd2d8903966788d31014a04b40878265287d038e0d1800681bb35a42f08d9281a7000c8b785d528d5015e02b96211601015e32880568187047417440b3816613cc2868f1881673c5c2809172813b3c1c280850d228657a48a040939d9a13dc06e4085800e574c0e58594810318fcb77959b0b8d01fe2f685e7006d01ae6c387331b15015e3248ae2809313cc36940478e36001a015d19b0a023ce2012c0af07e5008620080af303d007600387df2dfe5c7c0064007804a007411f80070d360504768401d8042009429b8006801347cc01c4007845a0c2c111801d000e102c015400780d6001c00480470e66077a023c009000e1cec072401d80d60072020c79f0fb6190c32881be8057030c003401d810a001a004c0e30012078c00e87370e660a0402b4009801217a402480d2803b011c00e8735058d00762f4818e8013002401283190041005631e806305c6010c00e400981c62bac00a8025001213ac12583ff056a001c400871f22c2138403f401d85c600e200ac02500560054bda80f8802b00ac1ff8595028e007400a8136803b0094015801d013a200200ec025001213ac015801d013a1c7a00ec1470b2a092c00e919c8057038c575401d89c204f2004c025001216bc9f14009803a00bc0158031001e009429887af04de0024bd2403980c605e2012c039004a010201cc733000e02045ad80390e6a17d40ea40818e6e00e4336957280731cdc00480490272038c0078039035d017e452887280731cdc07280930e66001c18a805f110a222490d8911256a5824132803880bf1cdc0b6831501ca024c0108733000e1a6c9b696c105ca1cbc0ad82e30352020418a82e502b61cdc0b680e50042024c399800700be02cc955824a81671a6c172872f0a465b3c39b86c50f3a4b940d2933b1d4e44d4077842b06a609949878f910a86057a040c69b05ca1cbc28d83770e6e14ac25791ef2a6a3074077890f0ec65f9c930865309be15aa024c0090e66001c39a8b5b008e02cc040823d02b23b4422082e500924db4185404982b222244888048828b0b8c68040858e6602120a0c2f1048d04f60f18735031d04d68f984b681db084c76684fd01bb457c834860f22b50176ac6871b2b1a0adc153805d08060fc4ac686b9056e0a9c06e805d001e1eac76f8289173a61d496b962a81bb5eb41f8958d056e0a9c3d5827510ce) (ReplayFast.packedGroup 6 0x3c0188ee3060613bc00380c5005a00a40b494c7119a4d540058593071a008200ec01d003600c4014957504fa0564151830307a90076064803101ee13bc003801b0296017431f809b09aa02647ae801d0b29026e003814b00ba18fc04d8593062d026e04d80070296017401680c9006203dc27781b50142042416989e08143052c45b80a0836b026c31f81b50a9d07060ea90d0836b031431f965f00720bbc29c83a68143052c02e80c5018e0914064803101ee13bc059952903690176064803101ee13bc01688cd1eba01740508594837706ec1a38c4481ef032401884e7078901ee14885f5066500ae015851309f23cba038c6450ca2063a003c10501fa00c406484e71eba006c1e281fb0296135408180f72a0601c414c828100f60a8c244800705b101ee07e810300f646b413f407b805a006cc3a4071806201c406484e701fa04141e281fb1eba006c0a584d505be01eca8181c104221df439541c18c7e0b3416094f90b8e06c60ec817280f70bc4062863f1e8a0f140a5810501fa3d7408180c9235a094c16c828903aa06c42e0806305ee0ce40f881cb00f606d61a680d7815e17b41a4407b8d866262038c10501fa03240188147119a139c7ae405d828e2334018801b0c7607b413a827d038201741258267016601c41a08317047601ea038c01b03da09f402e824b028e2334018863b04ea070413380b301ae00b40388dba81af18ec14580c9116608dc03d405d806218ec0f68275038209f43c0828b028e23340168029003610bc06b827300ba5b140da81bd001a08ec9f3823700f608fc7ae405d85160bc40e8805d298a1a2206bc1ed04fa1e0431d828b005a035c06d82f52e86044c6bf80710d0907b61d880310c760a2c14e80470382084416b815903aa051c466824b01660ccc2fe80ae83830a2c9d783b880e301c402380a10516164c01893af03960a240a3828b05be233400d824b04ce02cc03d82d5046e450402482550bc60222050c03100e2011c9d78147047e23349d0859d018e040405082df0396091407dc267016502862ce93a10c82011c3e58299050202840f6950301f60eec0e0825b126d03ee12b82530e5501c60a3823f119a00c413c82bb0b3a4d34899810101f63b8c152827501960b7414e838911da01c215dc03100360a2c1d48593057601ec1e28ee284f316546dd828b1dc609d414e4147829609e40a3423f8ade15c406c80c901b6006c46683c10b2a0a2c16382df00f608fc05983b104cd0f062b9856d119a006cb09864107810f1613a80472b110f062728728877716749a68c8287734e8c342420d8c7e3d742e2857b0f0e0832118c57b01c718fc27786650b5e171202ec0e3046100860718020804b038c012400780ba001a183c0e3060d0c3e071830e84cf038c13343b7a192001a113c0e3044d02e605c80068377038c0dd416581c605921d9c0e31e650ec6ae980068753382400343a58de6001a1d1c0e30dcd04fe071813e851b038c14643a181c659da1cfc0e30dc50e6e071851e872f038c85f43919d36001a1c6c59b000d0e26ad8800685230a44003438181c60f7a1bfc0e328750df6949800686f76234003403f807e001a00bc00701c6005a12dc0e304b50de607196688543038c150437781c60f321b9c39b000d01be037800686e3038c65b436f81c62a5214ac0e305290db6071849686d3038cc17436787ea001a1b2d2f5000d0d7e071924c86bb038c689435b81c65eda1abc0e319110d4e071835e8147038c051435181c652da0e8c0e303a10d36071874e8693038c421427381c609ca1a3c0e307450d1607191dc8687038cb0a4341a9e2001a19ed187000d0cee951800686733d6c00341238246001a19bc0e3164d02be07180ae8667038c8fb4331ab1a001a197c0e32f810caeb5480068647038c7bb431f81c648b218cc0e32df10c5eb7f8006862b5b54003430bab56001a00fc0e3003d0c0e071935a85e3038caf542ed81c65862171c0e327d90b7ea648006858f3e0400342bb91e2001a15bc7c5000d0ad68f48006854f478c003429d8f7a001a14cc7bb000d0a2e3ef800685131ee400342858f6e001a140c7b5000d09f63d5800684eb1ea4003426f81c633ca044c0e3011109560718390849b038c230424b81c61172123c0e319f90916071845a847f038c231423d81c62ae211ac0e3157908b60718bcc8453038c5e8422381c633ea10fc0e31a0508760718c34842b038c61b42138f86001a108c7c1000d083e0718b548407038c67a41e981c6342a0f3c0e31a0d078e0718d0483c3163c6d041df9b2e19246c341d381c658e20d7c00703c21cec01783ef035e4b3420281d3006e18ecae8843b14d6077c5b541e1800e00bc1f781af259a074c01b840503c106be003802f07de078c62887350e6e06ba0f1c0e3000e0e440e98037246a57420f0cad71a9a18ec0efc00701c60e44066837503a600dc3ef852483ab101400341d3805e180c0e987370e66001c2028ad7254629aa0e9c007080a2b6a0e4c7330e6a1cdc62681af98762d6c595412581c604920d2c0e302060aea0c1c0e32779033600780cc82eb038c5d48baa82bb07742fe9776819b001c017840503ba17f4066411381c611740e8842f16c50336003802f080a0774054c5f117bd026631f8063015202c2043c0e30bd20cfc67a8cf1031e)))) (q (q (ReplayFast.packedGroup 6 0x1654b4393e32a5201740db408383a201648a1902f0faa4c4a02cc63f18fd001e0038059046e44ca02cc02f003a13e4065804f0586000c0038193031a05c402c933b198e020c03c9117205e3f047fb4083819613b202cc01d09f21414065804f0586000c16782d5000e064c0c6807701fa01640b8807b0106025c0be932309de3fd48a0902d21ba126c04a409780f20cd403c902f22c63fdc89383af03fe1574084408384965314131987480b3001c00e80cb061644cc017804f01fa0c7c16183d32d6e531499d872a809f141428984f91e121994785403387b20f4c1c18342804f163400fc5f515b5001e0038ad5000e00cc06584ed00f6003c145836504225bb43c0801f0c7608ec34282f7022603e404c890700da00c423b80ae803f0a2c104944f040a1f4431c842109a20262003c63f006601ec003828b067205b4a2782f70efe02c42e281c503b20ba40cf94d8800f003c00382df065e0e32003c01f06f208cc1d0863f0066032c276807b2dda013c003810301fa0abc16c8f5d004e012c02c85c1039a030422a970f1115013e1bc8233074218fc5fd81bf009601b4b5385cc809700c401580710691007e01980cb09da01ec007801f0096025c11996ed009e01ae1788182809f097c00f842f0c7e00bc00d8455158e013c21087870b8a171c42e91fd01d9013e10281c5063211da025c42f0c7e0a2c19c836502da513c17b8781037a0b8a019c10522664c9c05e828b04221dfc01985c703b20dea019d13305160214019801d020a02f4899836505162c3c8f080cb09da0864007824b0456013c16794ef05aa0b0c0258267024e239c7d3808914da2cf45b58b1709222e12027c24b00f6032c0078027120e03ea025c3650496032c13388e7082245340014033a2660a2c0f89326804f11dc057809c803b0adc00e82ed22660adc00e82ed019607ec27680fd00da463200ec04b003a084c3bf82a70f920cc415b807b019600cc0fd85952e6e4e84b2f81052266026c3b980db0ae64f8c01388cd055e0282019c213056e0a9c3bf87c901fa064c2e380f500960adc19882a70f96084c3c0801d00661dfc3e4807b01960d24035804f013600bc04185870b1a3a8c691409ba742597c2ce856d0399013e198804b0692032c2088089056e0a9c3e582130f020074019877d0432003c0278083005e112c2ca8c6117e6366c656404f863613b2025c331054e1f2c1098781003a00cc9e940358e66077a019c24b05e20744a6282ab21ca0a5200ec2130efa0cc400e803305e207442cf4033803a026c1098781054e1f2c198807b019604dc20f8421235a50b4102803305b6074c01a4033809e3b7a00ec09b04261df43bf82a70f920cc415b807b0196003c1ae834b2a060b6c17094b100964da403b819329d600cc5ce85c7003a15e42ce413786620adc03d80cb028e0d440e9810306b64bc4119813709da008209bc00f063e04dc0b74147866201ec007814726d23c7c007807b0096026c109877f054e1f2419882b70196013c149825105c203f40c984eb0b8e00848ef801c828f084c3be84e905b5026e15b82ed01960e841988345001e01ec1b896ed0466084c3c08a9f01fa060c5fd96c501360b6c157877d04b2008a04dc04b07b613bc010407b80f6052c10980cb24ea1df435d81b301350426079836a81ef13e4017407b81ee052c15387cb04261e0403d96670efa06b435d94c701ff3c8489f40f78296032c93a82b7076e0c1c04dc02f09f214448b040838a2213e48be407b876e092c0a582a704261df40d686bb298e0adc065807b10c605f4bbe802f00f20a442c381ba80f70edc125814b054e084c3be86bb06fa1af406580831db225940fc802f00f601e627c91428043092c07b401d80420072018c0310a2613e478c40319e3614048bc402d82ea2ed4114401d9eba463416b802f0a0a13e48a74015803a009400a827d05ae00b4108402989f242aa00ac01500620094064804709dd0056014801d020200541788078802b00740188007002900a604d843d003700c4014801b077903d62f186b6813703140638245004a001c00e8101019200c40a38047073213bc04cc26700f301e48bc84f322e901e628284f922e500b600e828b000e03d4007802d00f25bec1b64025800e007408080c90062139c8c68015828e0e62003c025003a0404003863f062e00c4064809b002a026207bc429066e0d2413b910e804b009404dc14b298d0096064801d0202001c31f8317018a105c01884e7018e00b4012809b05ae065c1658169078a0cc415f8c750eaa059204dc031003a03d400380c5003603fa012c01b019200c400e81010c7e026c9aa80f5000e0c5c06284e701ee009407fc6ef1e4903de00d8029005a4a5c06480c5082e031c15a82130eaa008c13e828304b202860b78164804b026c2e0801b005200b40189297018e0094aa982fb00ba081c011402582560074080802f003600a401680c9006218fc94b800709ce03fc00780c706060284108827504fa008c03c82e5004a13e42f886d301110286062802d05de03d4a44409b81920074080863f0062139c07a80ff231a17143bf82d704221f2c1f1875316c1007600e82fb003600a4016929701ee031c011405d805a00a400d929705f61caa010c1471199007600e8007018a00841d281c0804303dc00e80c903f6) (q (ReplayFast.packedGroup 6 0x21445b8a86810b450489284692151020e008802f01965cdc0038029009201ec3e4863f0a8a4504042826680f30044017805f0202032cb9b800700521b4c27f8049003a01ec00780730b3a01e40438083058657ba041c411005e15b42b997370106000c099812d039a1b3c140878703b64562043c5d70bd21744270818f067e4e941c0841a80f30044017805f0202001c039859d0ae6032cb9b80290da6012400e807b04220a9c3bf82c3013601e404185d70ba2409c80d40838822000c01a916e80f300440178101000e01cc108877f013616742b693a100f63d140b7942d263e0ab2039c28b0d11017e008802f000e017c37a81c1018a03649d080bd051608ba02fc0070052007402f807301025c6456a828b1fa901ce0038011005e032cb9b86d30a0201ec1e8978f0bae409c75c405f802200bc003807b2e3e3a9442b4029802200bc0658107005216549df971f0516121493c82110efa1ca2014c011005e041c01482d504260adc18a877d1ac60262014c05f000e004401793a121a23a941e880cb003a01ec014405f81960074003807b051618e434486f5161e0f44014c09d0e660da200ec029003a03d46a88029003a03d42fa8d8a803b0044017802927420c1c00e80cb0c7e05f47a2805f18ba17a4636405f802200bc9d0965f00be111c0c785e91b41017e00390a711ce45243388d8a80530074065800f051608443bf80291bbe303c63b837500be18fc2e382212481017e06580290822178c6b74029851601ec01484e11b261cec39c8b8103e2348a014c011005e032cb9b802909320a2c1088781003a01ec02f8d511b2636842608447229e1cec8a184d117020524125405f8bc617c46bb8adb058e111c8a1804f842e044a014c28b04221dfc0148c5d0be24f8c54d40298c7e0a2c108877f0b8e04ac00e800f005213845f8910d1b4100a631f828b04221dfc2e28011005e032cb9b8007215600a40b88185262e3c2a014c28b04221dfc007802927c60772014c63f051608443bf85c70256171425c80070d120adc380801d002248a4438822111462c4428c80730de90076008800700f6032c007821f042a08b4187801d05160844044877f09c2178c2f88255046a18fcb9285c50b8e1bd425c812b00e648a402f8518803b07a4065821f002200bc9d08203003a05f4044965f09c261a200ec2030bea0952008c0110b02001c03d80cb001e007405c95e90052144427c85130cea458478582d50586449c001806700661b4c092915f03ee013c0e8933b22c5013e3af8139064d00ce0438088803b00442c080070196141427c914f09da4ddc0e8868d01290046065827d06ca004428284f9229e13b411280db01b202541c1824c80230cc4065801d0586000c0088077059e0b5403d80072bd200a427c80f100ce0d9413e83ab224e437c1948f11109a20dc7d58fd322b6155c12181f503ee07cc8a1915f205e0f2c0b181890371007604b807880230d94065800f071a033c147804e800f032c00e800701b6004416f83650f9200cc0498083012f13e428980a08107001c04b80cf0156089c03d801d0106004416f87c90f96001c1b280db0066025c049802f23c215cc2b680ed0a8e4c7c06c834305de07ac0c3968f0e5103b69b281cc815700441b2807b01562e442f487332fd102ae008836500f6020c8118b908127032403c802f23c215b42b7829f038e024a04bc01d000e036c00883650066020c03d859509a200bc03cc5050a263c22019c27d05860c7c0194011800e036c0658011090a02aa008c0790972001c04b81d101561654320856d2c260324394891f04720a7c3548010815700bc2828079812e001c0e8808301ea01e404a802f23c215cc86a818f0bea355204ac4f9229e15f42bd915521aa19bc0c740798106025c07a800705da074403d80cb012a02ac017807909f2144c9918077014102ae00380db019601ec04188cd055e000c0e885730ade45342084095800e036c065807b010623341578003012e4c7c07a80d9012a05bc03d8007019e020c0e8809705da00bc2b9856f0156036c06588cd055e000c18483af18ba1ccc62d40ab919a01dc1cc84ab01fe0d2204ac00700f6007404182ed019613e428980a123fa0b3c18f807707324c8c24d902f1fee025486f40a1abd23c2a04bc00703a208dc04b80070c760a2c04180c900f6580c050802f0d0a13e4289857b229e01b478540a1a3c215cc2c884d121a9025e11b800703a2020c27985052c0600bc8f085730ade457c8b187d52285020e0418007012e0d9417693e301ee1e0c05540998ada1ca204bc083000e032c0e88059012e02741d98099014203060a182ec8143001c02c809903a205b43c081c52d89026631f85c703421dfc0b682ec812f001c0e88083003a032c0be863f019e01ec8fe82d5059e177c2e385cd26aa1dfc10887cb0036136c1d996df00f24cb40174083812e007404185130a0a032c0be863f000e1554064914f1e1601b48fe82d5058605c40c68ff70b8e449c0018ea9205e0434079832903a20be40ff9142812f00740418513019605f400383ab03a201648178f0b05865c0a041c0cb02fa001c03d802f23c215cc04183ab03a201648af9163228640bc3ea85d50a423682041c007005e04b42b6857323c2032c0be80d9019e457c8b1915b0c1e41a4041836506ee) (ReplayFast.packedGroup 6 0x83cb58813e813b1cec002c741000a091c0a580050e821cfc04e886b10ee502c1ba805d046a02241d586c50e7e48940ab816112ca1f5436486cf208a5c648d0409da7ea09940a593d4800b02741ba879d017a1b3414b80b913e2030c90d88db27ea48a413480c52a1e032c2ec8201022a593c00288230b4a207409840cb82ee48a2062c09d017a030c90d952a81871e743a38745013a1b3405c89f1088e0dd4449890b08da11ac77781f706aa0c341c9886b0fde176408a817b053502e622380b8817b111c1ba9211017321e443d886d11265122056c87910f621b44418893070d02861ac96b127b20bcc1bf8785240502763a0809d048e0cec107409d8e82028404e409988da026423540a186ea1d143a087470f3a0282055d7330132543a050c44700ba02ac19d8a7712ce0282055c05d088e291c58280a180a6489204ecb810676364a04dc3750112111c3a287410e8e1e7439d809b0d920ed450c8052813702243ce84470d260dd43a0809b08d6224443688e9072a1684095805d15d204bcae58d50813702243ce87470e821d14223873b00d2019c02989f1052e1a4c1ba834f013211b4b9980eb11220804132886d110623a41ca811117020d64655860d055102660f9819a80a71fd443d891111261f6c236805308d501a63498375088e1e7405683b51dce07dc43e887b11ae224c36a846b00d2066a04bc3751212242c488886d10f622541ca96bb13e10256042803080070dcc00140939fda000a047c18b0005023615f80028117065c00140878332000a042c2d70005020e14c800280fb0a24001407b850a000a03cc2d3000501ae168800280b70ae4001404f858a000a025c2cd000500fe1658002804f0acc001401b800600348fe801b03f60a6401381d9272500a619c80710055006e001802723fa17040ca863f0a7a070c19181c50186006c0144027800606540ec802702fe0e8a014c3010a0200a2013c0030c7e00348fe81fb00370a640d8400d808e003200cc27526e1005e01f869d0721003600181d504ea0a7400d87c9001a00642e38017014a022a00cc00d001e09d414e828b065e006c3e581d7029a04ec00c839f10ce283a00cc00d04ea0a74145813b029a0714176823300360344007832f006a0d8400c875b04d9003613a829d0516006c025802701a2003200cc04b04ea0a74145832f006a006c3e4918d04c212b402f808d0031009e068828b0f961f240528ef52c5e129c013839b084d009e007805b004d012e13a829d05160dda013c27502a61a8408d401b800605640138275053a0a2c02e804b029e0bb4119801b00ed012e13a829d0516009c02e806b05da08cc03b87cb072e1f241b385c7009e042c00b84cb09ce0ef4a77932d009501de17e80b0803709d414e828b004e017403582ed04661f2c1cb837700be01dc1df8275053a009c02e828b05da08cc035837700be01dc00d87cb072e1f24027814d2c5259ec2638b6080ef093c025405d83aa000a013c00304ea0a74145802703aa0dda013c00304ea0a7414581d507420d1402f802700b9017e14594ef23fa0db2013c003006a09d414e828b03aa086401380770346000c0ea800f03ba29dc02f823480ef000c13a829d051607540d180770bea055203bc1af15bd009e3b1802680bf2c4454d830d01d5009e13a829d0516068c0138afc80bb017489e85171e01017628985111e09013e1b385c72b22071c00b403582b2000a019c0030e661cec355800f02b201f459989ab176608542058227184d00be07595ad25021baca3f81f700ca023a014d199233e183c840400d801a34c200ec0c901b2137200acc4f025e2ec2008c733045900360068ac90bda5dc2006c00d0e720372006cd230bda2b32003ceaf1acd000e008802f0196003c00682df06ca1f249d0859529265cdcb2f838d0052000c27080f50bd2457cbf7818f0ca20054031809a800700740148007001a0d9406582df0f92004401785952926003c1c693a12cbe5cdc6a897ef002a0a8c2ce80030ae604b40f0916e803b16e42fa8007001a0d94b0f4007806600341b280070bea063a003c033002200bc00683650b2a01ec003800f0bea0072019c00d06ca01ec06582df0f92004401785952926003c1c693a12cbe5cdc01480332fde0054151859d000615cc096916f00e200d2019c00d06ca01ec01b8733204500a600683650196104407a800d06ca0b7c3e48011005e1654a49800f071a4e8413e97ef002a0a8c1c2859d07aa036c2b9805d0499007619f8733172247ec072400d8052032c044800d003a17a4137401d801a00a404480cb00f6003c2708032801b00a40448011005e001c14582110efe1df400680c501b202f40398029002200bc03d80cb150e22dc2e2801c801b00a4044800d024600762f18254801b017c15b801d058600440178101051608443be80290112001c06581e7043a013c00681d10ae240ca02fc2b7003a0b0c008802f02020a2c108877d005202240659737000e00342b9857101a5003614580bd0b3200340a2404f8c86194415e8072803b00a400e800700f643441e880498e6608f2014c00700520bc4008802f03a202f41838073051608443c0804e80530044017800701965cdc014804900be01dc98b808480ef0044017805f020201dc041807923be05b43be80cb2e6e001c014804900f6))) (q (ReplayFast.packedGroup 6 0x74016824b02e200840a98117050d008601a800f00120074016824b00360cec17f90051fc23fac7f7821b0542238200ec00300365ea4007803502e20bcc00e836300b6013c1a980a30e42028423e87850716509c0c880232b3e5cc40068f3b05cd007600d832b00360d6401f93e500aa0bccbd4826310ce03a425384ad142e3d7200dc009003a003c00d80be803b006c00780090e665e5a00dc0110516006c001858127aa005c01f81fa8037000c00480110516033400193990d36005c0d996648023000c0d140098012006c008801d006a179c62c401d865600740088009006a1cdc2f38b2c803b004400480350bce3172008c003003600440048037006a000c6288c470f3e0ec4001833318363fec90282e510d646dc3ec907b0e7e5d3c627401b801217e400180350bda311a00cc003006a17e40e4401180060024008803518a900462f38009006a3182004c003001209542f380888013000c914886b10ee21b4448800902e2580a004c9f1088e0fe2001c0090006037a005c35f04360042004c0350496002c33680090032017417696ed0466006c006866d05da13b410c807711ce1924208917b09f2112a00dc00b0cda01740bc401980ba035c0054009801619b4001863f00120a743bf82750b8e05f4047801903f6022c04696a7018e0324ace8755004100660018009053a18fc3bf85c5001619b41258043038600941ce4009801619b4125801d003600240b190b9003200a402e899d01024c5c1828ab72efa5e3a014c01d001619b400d824b0012058c85c80030032023c04285c1050e165426493e3276e5fb457240098c7e002c336824b0006018c0588009010a00c40218173039e06fa00ec07d0c7e002c336824b0b8a1e1c031808502c60074012c5e90691007685c825d0165002e005801b80ba0d242f880ae8017092c005801d008200342dc863700b205f401481050cfa006c2e680250d86082c45d8821005614048bd903724464002015cf1d1d82488c756401b801a05f400d8038803b092c00e80410c6e01cc026802b0072024c0e1804b303d013631b833d00ae173200ec01d0083002c0448d8f18b256fc007833f064a000c6c5804100a6025c31f87d90e7e01bc05b8d87204a2dea020cd8b1b1e316404484112c12017404b8ae28017002c12580190081010e2b8965f0886010a020c0030c7e0a743bf82750b8a171c0be81c300990066125807d0c7e00642e285cd0f0e097401c40198032092c4ce805d01023d3c4734019849618dc00c8073005601040e180510096015e31b80731d2e1e0c05881f9008e2a1a025c00f00fa092c095808f01260a1c02e814b00f2012c1f981fd05ca151c7d3831d14e5014619e804da2fa023c13d40418c6e092c00c8073005646f401cc093016500ae4ce983126dd0066006867d00b2239c2b780e28017092c00580190053003431b80030d0a08c404a800d0c6e000c3428231067a006c8c640198016092c0068059003205f447380312b3a0096043806c803318fc00685c50b9a018c060816301c6239a005c01d0cd20074192824b0b720e3cb058019004a002c01481a90356063c328804121764604484886d083219fc02281812ce22522014d0792d8219442e985d5110a4874637400b8c7e00740d3942d0016239c09590470b8e59fc06c84e6804b00740df80b1034e04ac005401d80065aaa00cc1630c860e3c0c7879f0fb62424436811f0cfd002e85c816680071f24145805d001653bc00181410031000e02e800b051e53bc04687c9010605f468e800313f601343d196a7004a59ea00cc00b007e0174a77828f011a00d40408083051601ec8c6806d00a2031c06482f12b3a00948d997310032008401493d5003900a63e587c906c2153c0a8955a803b020c02e800b00da00941478051006a0bc426a84ab01fd002e01a805d0102017c00787c901060a2c03d800b0006026400e80711eba00e455b840103fa5364158819d2f76152c145802b04be00a4034403980e23d741458ac7013600ac01c805729b202c204dc0711eba00d43e4828b024a058c0188063016202bca6c810e80e300d4040828b00f647cc0388ac700724f04106403981060a2c01c8057234a145c79c407180be1f24041828b00f62adc20087a30b8a0834031811d00e201a60ef871103c1007604c87c90516524c04d8069003a02ea034c28b0f92524c005808300f601a204dc7c9051604d47ae409980161f24041828b00f6165406a949300d3562422a400b806a0174040805f01060a2c0be81fb060e1654a0783611dc6002c200981f06d20dbc2f4901280bf020c145800d00ba0ddc02f81fa8007020ca9396930005014e223805d15d2014c0238a6d184a409413293d515c9014e0689018800b00d403480050e82052c029406980d2001401a874100ba2a6c19d939902d613242fe8c5080d3001401a874100a700cc6384005800a003c02e81dd0e8217c45f8400580a602743a0873f0172014c002890906ea21e41758088800b0014029879d06ea1a4c474886d245204ac03485bb04a901a604485a70161014e0348067013a001434983750e8a1d043a3879d088e014c4f880ab0132224447485d9013501a604e800506ea1d143a08747017a484475b8068817b0014383809d0d260dd43a0879d0e7e022427086d511b21fd41da80b9887a) (q (ReplayFast.packedGroup 5 0x4c39980050002011c10f4013800a088c005c047000100260418000800b000400880130bfa002c0028733001a01745844005802617f4380800d006a01740028733047a0da454b873725ca0024375400b801a00d402e80111536002c58840138006020c006805d002635a456d873b034600f45b9401380060034943800304aa003401a805d0e662b5c6268447012e0eb2008c00300ba0574006c14b00010026223800503ca41ec03382491212242c436887b11aa48a44f88045021a09c4009884100ea4a12000c05d000200240088001002a2c44336800f03ba00340048035153651dc01740158006000400a801f15f9005600480010023004419d8a7a802300340048001001e0774008803508e251dc295401186760022006c0090002018411a400980020034024800300220024320800d001e00040ee801508760294aed87331612102c2cb82f304c6352c146401580026262008c00106566262006c001001e0774588800b006a2a6a005c003160a08d456d8447001604ac5648641313210eca0f80a51b36086400681eb0b2e11b458581bd0ffa223a005c447245221ac43691b710ee22448f78eef13e211ac23680050ad20cb410080ef014e1d22004cac90003003c01a800300120004097812b02e200446bb8c5506ea006443c886d07260054145863b0036003400b8d6d04d61c440058b76802f000c00b401b800600040978c551aaa055c6bb812b02e235cc385801a802b000c09780151aa9006e001887b1126315412a863b07620ccc1258ca508da40ec05682192cae1b845bb401980060004004812f002231546aa82551eae32941d88015800601fa008c0030012000409782550032004462880b500060004004812f04aa21ec4498118802300040c0800300020024097825500320044972846d112621ec0ad8003025e095400a9425082100660018009000204bc12a8333088e31441d88003003204f2005c43b01ce048424a4009800617f405440018012003c00d833b17ae000c004800f006a0074125802d0016000400d833b02e2136c0528641004e3aac00682ed00460dc41e1891f09dd002e195801a8003006c195801b009e016c0358035001e002400e802d04960cec17f8171067e008418883130002002c84a8edb1efe423c01d80e11eca211440380908003000c19f802d049600341ab81e305da0dc40f78001251e008c27783c28047003422940019fce3ab48028feb07360004801900704920b2407086470d92057a010c009001e0cfc027801b06c65ea40b8843b0642027c010800d034a071c0eb812900450086001801b009e10ec190809f00b601ac01a800f0012) (ReplayFast.packedGroup 2 0xf001a002c002800300ba001400085fd160500060038033000e00440008005001256b4a3f86eb01d64a040fb8569065a03bc032824111921ccc3a440098012017400285fd15950026008826b00ba002400285fd14e9001e02e80050bfa2c32001c003000d002600481f08003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38179 : (runProg 6 (evenMask 217) (s38179,get4 s38179 0) p38179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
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
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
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
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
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
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h54 h64 h78 h84 h100 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38179 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,Z7138,(R u1 Z4 1)⟩,⟨(R u7 Z723 7),Z4567,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1438 84),(R Z5400 u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6010,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3589,Z7381,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z901 84),(R Z4790 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1643,Z5511,Z1643,Z1643⟩,⟨Z2495,Z6626,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z367 71),Z3868,Z7602,(R u71 Z367 71)⟩,⟨Z1077,(R Z4888 u127 127),Z1077,Z1077⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5642 u127 127),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2666,Z6834,Z2666,Z2666⟩⟩,⟨⟨(R u44 Z559 44),(R Z4278 u107 107),Z7788,(R u44 Z559 44)⟩,⟨(R u121 Z1271 121),(R (R Z5282 u107 107) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2030,(R (R Z5793 u107 107) u120 120),Z2030,Z2030⟩,⟨(R u121 Z2957 121),Z6939,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3422,(R Z7217 u28 28),(R u65 Z25 65)⟩,⟨(R Z780 u14 14),(R (R Z4618 u107 107) u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1496 u125 125),Z5424,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2336,Z6126,Z2336,Z2336⟩⟩,⟨⟨(R u78 Z291 78),Z3651,Z7439,(R u78 Z291 78)⟩,⟨(R u84 Z944 84),Z4813,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u1 Z1672 1),(R Z5548 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6731,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z3995,Z7654,(R u65 Z427 65)⟩,⟨(R Z1127 u118 118),Z5206,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1897 u53 53),(R Z5720 u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2757 117),Z6856,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z596 u108 108),Z4339,Z7831,(R Z596 u108 108)⟩,⟨Z1336,Z5305,Z1336,Z1336⟩,⟨Z2083,(R (R (R Z5815 u107 107) u120 120) u127 127),Z2083,Z2083⟩,⟨(R u57 Z3031 57),Z6980,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,Z7273,(R u1 Z41 1)⟩,⟨Z803,Z4666,Z803,Z803⟩,⟨Z1557,Z5458,Z1557,Z1557⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6362 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z3737,Z7463,(R u71 Z318 71)⟩,⟨(R u84 Z1005 84),Z4849,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u36 Z1726 36),(R Z5580 u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2611 u118 118),Z6755,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u78 Z478 78),Z4191,(R Z7733 u28 28),(R u78 Z478 78)⟩,⟨(R u71 Z1165 71),Z5229,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1955,Z5745,Z1955,Z1955⟩,⟨Z2830,Z6884,Z2830,Z2830⟩⟩,⟨⟨Z644,(R Z4412 u120 120),Z644,Z644⟩,⟨Z1372,(R Z5337 u120 120),Z1372,Z1372⟩,⟨Z2171,(R Z5840 u120 120),Z2171,Z2171⟩,⟨(R Z3120 u108 108),Z7020,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨Z88,Z3545,Z7348,Z88⟩,⟨(R u65 Z856 65),(R (R Z4727 u120 120) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1603 u127 127),(R (R Z5480 u107 107) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6502,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z3824,(R Z7526 u28 28),(R u7 Z335 7)⟩,⟨(R u84 Z1021 84),(R Z4868 u107 107),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u36 Z1773 36),(R Z5617 u107 107),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2646,Z6788,Z2646,Z2646⟩⟩,⟨⟨Z519,Z4231,(R Z7752 u28 28),Z519⟩,⟨(R Z1207 u20 20),Z5262,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1992 7),(R Z5771 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u54 Z2891 54),Z6905,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4466 u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u84 Z1422 84),Z5375,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 Z2243 44),(R Z5868 u127 127),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u126 Z3303 126),Z7073,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3376,Z7145,(R u1 Z12 1)⟩,⟨(R u71 Z739 71),(R Z4579 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1447,(R Z5405 u120 120),Z1447,Z1447⟩,⟨(R u44 Z2265 44),Z6030,(R u44 Z2265 44),(R u44 Z2265 44)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3596,Z7390,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z905 84),(R Z4796 u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1650,Z5516,Z1650,Z1650⟩,⟨(R Z2503 u108 108),Z6666,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z386,Z3882,Z7613,Z386⟩,⟨(R u54 Z1083 54),(R Z4893 u127 127),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u36 Z1831 36),(R Z5650 u120 120),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2671,(R Z6840 u28 28),Z2671,Z2671⟩⟩,⟨⟨Z574,Z4285,Z7798,Z574⟩,⟨(R u121 Z1279 121),Z5286,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u36 Z2042 36),(R Z5797 u107 107),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6953,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3428,Z7241,(R u65 Z29 65)⟩,⟨(R u78 Z787 78),Z4623,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u126 Z1530 126),Z5429,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2345 u125 125),Z6142,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z3665,(R Z7445 u28 28),(R u7 Z302 7)⟩,⟨(R u84 Z950 84),Z4819,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1694 65),(R Z5553 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6737,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z436,Z4011,(R Z7691 u28 28),Z436⟩,⟨(R u7 Z1135 7),Z5211,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u117 Z1905 117),Z5725,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6861,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z615,(R Z4359 u120 120),Z7852,Z615⟩,⟨Z1340,Z5313,Z1340,Z1340⟩,⟨(R u57 Z2099 57),(R Z5820 u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3046 121),Z6985,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,Z7295,(R u1 Z45 1)⟩,⟨(R u1 Z814 1),(R Z4683 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1566,Z5465,Z1566,Z1566⟩,⟨Z2404,Z6382,Z2404,Z2404⟩⟩,⟨⟨(R u71 Z322 71),Z3756,Z7481,(R u71 Z322 71)⟩,⟨(R u84 Z1009 84),Z4853,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1755,(R Z5599 u107 107),Z1755,Z1755⟩,⟨Z2620,Z6761,Z2620,Z2620⟩⟩,⟨⟨Z482,Z4202,(R Z7738 u28 28),Z482⟩,⟨(R u71 Z1172 71),(R Z5234 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1965,(R Z5753 u107 107),Z1965,Z1965⟩,⟨(R Z2848 u53 53),Z6888,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u78 Z681 78),Z4430,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1377,Z5345,Z1377,Z1377⟩,⟨(R Z2186 u108 108),Z5845,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3202 126),Z7025,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3550,(R Z7355 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z881,Z4771,Z881,Z881⟩,⟨Z1614,Z5488,Z1614,Z1614⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6534 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),Z3835,Z7550,(R u7 Z339 7)⟩,⟨(R Z1046 u53 53),(R (R Z4873 u107 107) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1814 u100 100),(R (R Z5624 u107 107) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2652,Z6798,Z2652,Z2652⟩⟩,⟨⟨(R Z541 u107 107),(R Z4243 u120 120),(R Z7761 u28 28),(R Z541 u107 107)⟩,⟨(R u84 Z1219 84),(R Z5267 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1997 7),(R Z5776 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),Z6914,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z702 78),Z4523,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1426,(R Z5382 u107 107),Z1426,Z1426⟩,⟨(R u44 (R u36 Z2247 36) 44),Z5962,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3319,(R Z7097 u28 28),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3384,Z7176,(R u1 Z17 1)⟩,⟨(R u71 Z746 71),(R Z4595 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5410,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6062 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R Z268 u14 14),Z3615,Z7404,(R Z268 u14 14)⟩,⟨Z910,(R Z4804 u107 107),Z910,Z910⟩,⟨Z1654,Z5534,Z1654,Z1654⟩,⟨Z2507,Z6713,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z396 1),Z3886,Z7631,(R u1 Z396 1)⟩,⟨Z1104,(R (R Z4902 u120 120) u127 127),Z1104,Z1104⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5709,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u36 Z2678 36),(R Z6845 u28 28),(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨Z580,(R Z4303 u120 120),Z7806,Z580⟩,⟨Z1296,Z5292,Z1296,Z1296⟩,⟨Z2058,(R Z5802 u107 107),Z2058,Z2058⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6962,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3445,(R Z7252 u28 28),(R u65 Z33 65)⟩,⟨Z794,(R Z4637 u120 120),Z794,Z794⟩,⟨(R u126 Z1539 126),Z5436,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2380 126),Z6206,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 Z308 7),Z3696,(R Z7450 u28 28),(R u7 Z308 7)⟩,⟨(R u84 Z997 84),Z4828,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1701 65),(R Z5563 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,Z6741,Z2576,Z2576⟩⟩,⟨⟨(R Z462 u14 14),Z4022,Z7703,(R Z462 u14 14)⟩,⟨(R u7 Z1143 7),Z5216,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1919,Z5732,Z1919,Z1919⟩,⟨(R (R u117 Z2771 117) u125 125),Z6867,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z625,Z4379,Z625,Z625⟩,⟨Z1361,Z5322,Z1361,Z1361⟩,⟨(R u121 Z2119 121),Z5826,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R Z6999 u28 28),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,Z7320,(R u65 Z65 65)⟩,⟨(R u65 Z840 65),(R Z4691 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1582,(R Z5470 u120 120),Z1582,Z1582⟩,⟨Z2413,Z6430,Z2413,Z2413⟩⟩,⟨⟨(R u71 Z327 71),Z3776,Z7494,(R u71 Z327 71)⟩,⟨(R u84 Z1013 84),(R Z4859 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1759 u100 100),(R Z5607 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2634,Z6772,Z2634,Z2634⟩⟩,⟨⟨Z486,Z4213,(R Z7742 u28 28),Z486⟩,⟨Z1184,Z5239,Z1184,Z1184⟩,⟨(R Z1975 u118 118),(R (R Z5758 u107 107) u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u117 Z2863 117),Z6892,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4436 u107 107),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1386,(R Z5351 u127 127),Z1386,Z1386⟩,⟨(R u44 Z2194 44),(R Z5852 u127 127),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u126 Z3209 126),Z7038,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3568,(R Z7360 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z887 u20 20),Z4777,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1633,(R Z5496 u120 120),Z1633,Z1633⟩,⟨(R u44 Z2461 44),(R Z6550 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨(R u7 Z343 7),Z3854,(R Z7589 u28 28),(R u7 Z343 7)⟩,⟨(R u117 Z1056 117),Z4877,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u36 Z1819 36),Z5632,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2658,Z6811,Z2658,Z2658⟩⟩,⟨⟨Z546,Z4248,(R Z7768 u28 28),Z546⟩,⟨(R Z1232 u120 120),Z5271,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2012 71),Z5781,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),Z6920,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4535,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1430,(R (R Z5387 u107 107) u120 120),Z1430,Z1430⟩,⟨(R u44 (R u36 Z2251 36) 44),Z5978,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3326,Z7112,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,Z7195,(R u65 Z21 65)⟩,⟨Z758,(R (R Z4609 u107 107) u120 120),Z758,Z758⟩,⟨Z1476,Z5420,Z1476,Z1476⟩,⟨Z2323,Z6094,Z2323,Z2323⟩⟩,⟨⟨(R u78 Z287 78),Z3644,(R Z7424 u28 28),(R u78 Z287 78)⟩,⟨(R Z938 u20 20),Z4808,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1658,Z5540,Z1658,Z1658⟩,⟨(R u121 Z2535 121),(R Z6721 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3955,(R Z7646 u28 28),(R u65 Z418 65)⟩,⟨Z1114,Z5200,Z1114,Z1114⟩,⟨(R u36 Z1841 36),Z5715,(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R u84 Z2696 84),Z6849,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z589,Z4327,Z7821,Z589⟩,⟨Z1316,(R Z5300 u120 120),Z1316,Z1316⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5808 u107 107) u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u57 Z3021 57),Z6973,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3469,Z7262,(R u1 Z37 1)⟩,⟨(R u78 Z798 78),Z4651,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5441,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u126 Z2388 126),(R Z6310 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 Z314 7),Z3719,Z7456,(R u7 Z314 7)⟩,⟨(R u84 Z1001 84),Z4832,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1712,(R Z5574 u120 120),Z1712,Z1712⟩,⟨Z2602,Z6749,Z2602,Z2602⟩⟩,⟨⟨(R u78 Z472 78),(R Z4039 u120 120),Z7716,(R u78 Z472 78)⟩,⟨(R u7 Z1149 7),Z5222,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u54 Z1934 54),(R Z5740 u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6875,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u78 Z631 78),Z4392,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1365 u28 28),Z5330,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2136,(R Z5835 u120 120),Z2136,Z2136⟩,⟨Z3106,Z7007,Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3521,Z7337,(R u65 Z69 65)⟩,⟨(R u65 Z849 65),(R Z4721 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1591,(R Z5474 u107 107),Z1591,Z1591⟩,⟨Z2423,Z6462,Z2423,Z2423⟩⟩,⟨⟨(R u71 Z331 71),Z3792,Z7513,(R u71 Z331 71)⟩,⟨(R u84 Z1017 84),Z4863,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1763,Z5612,Z1763,Z1763⟩,⟨Z2640,(R Z6783 u28 28),Z2640,Z2640⟩⟩,⟨⟨Z514,(R Z4219 u107 107),(R Z7747 u28 28),Z514⟩,⟨Z1202,(R Z5246 u127 127),Z1202,Z1202⟩,⟨(R u7 Z1984 7),Z5763,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u54 Z2882 54),Z6896,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u78 Z690 78),Z4451,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1391,(R Z5370 u120 120),Z1391,Z1391⟩,⟨Z2202,(R (R Z5861 u120 120) u127 127),Z2202,Z2202⟩,⟨(R (R Z3233 u61 61) u64 64),Z7051,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3574,Z7367,(R u84 Z184 84)⟩,⟨(R u84 Z894 84),Z4782,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1638,(R Z5502 u127 127),Z1638,Z1638⟩,⟨Z2482,Z6594,Z2482,Z2482⟩⟩,⟨⟨(R u71 Z363 71),Z3861,(R Z7594 u28 28),(R u71 Z363 71)⟩,⟨(R u117 Z1064 117),Z4883,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5637 u127 127),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2662,Z6817,Z2662,Z2662⟩⟩,⟨⟨Z551,Z4259,Z7777,Z551⟩,⟨(R u57 Z1248 57),(R Z5277 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2019 71),(R Z5788 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),Z6927,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4551 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1434 84),(R Z5394 u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u44 Z2255 44),Z5994,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3351,(R Z7132 u28 28),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,Z7142,(R u1 Z5 1)⟩,⟨(R u7 Z725 7),Z4571,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1439,Z5401,Z1439,Z1439⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6018,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3591,Z7383,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z902 84),Z4792,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1644,(R Z5512 u107 107),Z1644,Z1644⟩,⟨Z2500,Z6634,Z2500,Z2500⟩⟩,⟨⟨(R u71 Z368 71),Z3875,Z7603,(R u71 Z368 71)⟩,⟨Z1079,Z4889,Z1079,Z1079⟩,⟨(R u36 Z1828 36),(R Z5644 u120 120),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2667,Z6836,Z2667,Z2667⟩⟩,⟨⟨(R u44 Z561 44),(R Z4279 u107 107),Z7789,(R u44 Z561 44)⟩,⟨(R u121 Z1274 121),(R Z5283 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u36 Z2035 36),(R Z5794 u107 107),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2961 121),Z6940,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3424,Z7220,(R u65 Z26 65)⟩,⟨Z783,(R (R Z4619 u107 107) u127 127),Z783,Z783⟩,⟨(R Z1497 u125 125),Z5425,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2339,(R Z6130 u28 28),Z2339,Z2339⟩⟩,⟨⟨Z292,Z3656,Z7442,Z292⟩,⟨(R u84 Z945 84),Z4815,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u1 Z1674 1),Z5549,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2547 121),Z6733,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3998,Z7657,(R u65 Z428 65)⟩,⟨(R Z1128 u118 118),(R Z5207 u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u117 Z1900 117),(R (R Z5722 u107 107) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2758 117),Z6857,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z597 u108 108),Z4343,Z7835,(R Z597 u108 108)⟩,⟨Z1337,(R Z5310 u120 120),Z1337,Z1337⟩,⟨(R u57 Z2089 57),(R (R Z5816 u107 107) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),Z6981,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,Z7275,(R u1 Z42 1)⟩,⟨Z804,(R Z4671 u127 127),Z804,Z804⟩,⟨Z1558,(R Z5461 u120 120),Z1558,Z1558⟩,⟨Z2401,Z6366,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z319 71),Z3739,Z7468,(R u71 Z319 71)⟩,⟨(R u84 Z1006 84),(R Z4850 u107 107),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1743,(R Z5584 u120 120),Z1743,Z1743⟩,⟨(R Z2612 u118 118),Z6756,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u78 Z479 78),Z4194,(R Z7734 u28 28),(R u78 Z479 78)⟩,⟨(R u71 Z1167 71),Z5230,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1957,(R Z5750 u120 120),Z1957,Z1957⟩,⟨Z2834,Z6885,Z2834,Z2834⟩⟩,⟨⟨Z651,(R Z4419 u127 127),Z651,Z651⟩,⟨Z1373,(R Z5339 u127 127),Z1373,Z1373⟩,⟨Z2180,Z5841,Z2180,Z2180⟩,⟨(R Z3121 u108 108),Z7021,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3546,Z7350,(R u7 (R u1 Z89 1) 7)⟩,⟨Z859,Z4768,Z859,Z859⟩,⟨(R Z1604 u127 127),Z5481,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2449 u107 107),Z6506,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u7 Z336 7),Z3825,(R Z7529 u28 28),(R u7 Z336 7)⟩,⟨(R u84 Z1022 84),(R Z4869 u107 107),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1779,(R Z5619 u107 107),Z1779,Z1779⟩,⟨Z2647,Z6790,Z2647,Z2647⟩⟩,⟨⟨Z522,Z4232,(R Z7753 u28 28),Z522⟩,⟨(R u84 Z1209 84),Z5263,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1993 7),Z5772,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u54 Z2894 54),Z6908,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4467 u127 127),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1423,Z5376,Z1423,Z1423⟩,⟨(R u44 (R u36 Z2244 36) 44),(R (R Z5872 u120 120) u127 127),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u126 Z3306 126),Z7075,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3378,Z7153,(R u1 Z13 1)⟩,⟨(R u71 Z740 71),(R Z4587 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1461,Z5406,Z1461,Z1461⟩,⟨Z2295,Z6046,Z2295,Z2295⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3612,Z7391,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z906 84),Z4799,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1651,(R Z5518 u120 120),Z1651,Z1651⟩,⟨Z2504,Z6682,Z2504,Z2504⟩⟩,⟨⟨Z387,Z3883,Z7615,Z387⟩,⟨Z1088,(R Z4895 u120 120),Z1088,Z1088⟩,⟨(R u44 (R u36 Z1832 36) 44),(R (R Z5651 u120 120) u127 127),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u36 Z2672 36),(R Z6841 u28 28),(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨Z575,Z4291,Z7800,Z575⟩,⟨(R u121 Z1280 121),Z5287,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2044,(R (R Z5799 u107 107) u120 120),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6958,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3430,(R Z7248 u28 28),(R u65 Z30 65)⟩,⟨(R u78 Z788 78),Z4627,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u126 Z1533 126),Z5432,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2346 u125 125),Z6162,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z3670,(R Z7446 u28 28),(R u7 Z304 7)⟩,⟨(R u84 Z952 84),Z4820,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1695 65),(R (R Z5556 u107 107) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R Z6738 u28 28),Z2560,Z2560⟩⟩,⟨⟨Z440,(R Z4014 u107 107),(R Z7692 u28 28),Z440⟩,⟨(R u7 Z1137 7),Z5212,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u117 Z1909 117),Z5726,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6863,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z618,(R Z4360 u120 120),Z618,Z618⟩,⟨Z1341,Z5314,Z1341,Z1341⟩,⟨(R u57 Z2100 57),Z5821,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3048 121),(R Z6994 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,Z7301,(R u65 Z62 65)⟩,⟨(R u1 Z817 1),Z4685,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1579,Z5466,Z1579,Z1579⟩,⟨Z2407,Z6394,Z2407,Z2407⟩⟩,⟨⟨(R u71 Z324 71),Z3757,Z7482,(R u71 Z324 71)⟩,⟨(R u84 Z1010 84),Z4854,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1756,Z5602,Z1756,Z1756⟩,⟨Z2623,Z6762,Z2623,Z2623⟩⟩,⟨⟨(R u78 Z483 78),Z4203,(R Z7739 u28 28),(R u78 Z483 78)⟩,⟨(R u71 Z1174 71),Z5236,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1968,(R Z5754 u107 107),Z1968,Z1968⟩,⟨(R Z2849 u53 53),Z6889,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u78 Z682 78),Z4431,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1379,Z5346,Z1379,Z1379⟩,⟨Z2187,(R Z5846 u127 127),Z2187,Z2187⟩,⟨(R u126 Z3203 126),Z7026,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3563,(R Z7356 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z882,Z4774,Z882,Z882⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5489,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6538 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z3837,(R Z7568 u28 28),(R u7 Z340 7)⟩,⟨(R Z1049 u53 53),(R Z4874 u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5625,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2655,Z6799,Z2655,Z2655⟩⟩,⟨⟨(R Z543 u107 107),(R Z4244 u120 120),(R Z7762 u28 28),(R Z543 u107 107)⟩,⟨(R u84 Z1220 84),(R Z5268 u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1998,Z5777,Z1998,Z1998⟩,⟨(R u57 Z2941 57),Z6916,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z703 78),Z4527,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1427,(R Z5383 u107 107),Z1427,Z1427⟩,⟨(R u44 Z2248 44),Z5966,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3321,Z7098,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,Z7181,(R u1 Z18 1)⟩,⟨(R u71 Z748 71),(R Z4599 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5411 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6070,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R Z269 u14 14),Z3616,(R Z7413 u28 28),(R Z269 u14 14)⟩,⟨Z915,Z4805,Z915,Z915⟩,⟨Z1655,Z5535,Z1655,Z1655⟩,⟨(R u57 Z2509 57),Z6714,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u1 Z398 1),Z3923,(R Z7633 u28 28),(R u1 Z398 1)⟩,⟨Z1105,Z5197,Z1105,Z1105⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5710,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u36 Z2680 36),(R Z6846 u28 28),(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨Z583,(R Z4311 u127 127),Z7809,Z583⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5295 u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2071,(R (R Z5804 u107 107) u120 120),Z2071,Z2071⟩,⟨Z3018,Z6964,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3446,(R Z7254 u28 28),(R u65 Z34 65)⟩,⟨(R u78 Z795 78),(R Z4639 u120 120),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u126 Z1541 126),Z5437,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2382 126),Z6226,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 Z309 7),Z3708,(R Z7451 u28 28),(R u7 Z309 7)⟩,⟨(R u84 Z998 84),(R Z4829 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1703 65),Z5566,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2584 u58 58),Z6743,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u78 Z467 78),Z4030,Z7705,(R u78 Z467 78)⟩,⟨(R u7 Z1145 7),(R Z5219 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1924,(R Z5735 u120 120),Z1924,Z1924⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6868,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u78 Z626 78),Z4383,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1362 u28 28),(R Z5324 u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2126 121),(R Z5827 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7002,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R Z7322 u28 28),(R u65 Z66 65)⟩,⟨(R u65 Z843 65),(R Z4699 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1584,Z5471,Z1584,Z1584⟩,⟨Z2415,Z6442,Z2415,Z2415⟩⟩,⟨⟨(R u71 Z328 71),Z3784,(R Z7502 u28 28),(R u71 Z328 71)⟩,⟨(R u84 Z1014 84),Z4860,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1760 u100 100),(R Z5608 u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2635,Z6773,Z2635,Z2635⟩⟩,⟨⟨Z490,Z4214,(R Z7743 u28 28),Z490⟩,⟨Z1191,Z5241,Z1191,Z1191⟩,⟨(R Z1976 u118 118),(R Z5759 u107 107),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u117 Z2864 117),Z6893,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u78 Z686 78),Z4439,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1388,Z5363,Z1388,Z1388⟩,⟨(R u44 Z2195 44),(R Z5854 u120 120),(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7043 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨Z141,Z3569,(R Z7361 u28 28),Z141⟩,⟨Z889,Z4778,Z889,Z889⟩,⟨Z1634,Z5497,Z1634,Z1634⟩,⟨Z2463,(R Z6558 u28 28),Z2463,Z2463⟩⟩,⟨⟨(R u7 Z344 7),Z3858,(R Z7590 u28 28),(R u7 Z344 7)⟩,⟨(R u117 Z1058 117),Z4878,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5633,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2659,Z6813,Z2659,Z2659⟩⟩,⟨⟨Z547,(R Z4250 u127 127),Z7769,Z547⟩,⟨Z1235,(R Z5274 u120 120),Z1235,Z1235⟩,⟨(R u71 Z2013 71),(R Z5782 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6922 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4541 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1431 84),(R (R Z5389 u107 107) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u44 Z2252 44),Z5982,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3333,Z7121,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,Z7199,(R u65 Z22 65)⟩,⟨Z777,(R (R Z4610 u107 107) u120 120),Z777,Z777⟩,⟨Z1484,Z5421,Z1484,Z1484⟩,⟨Z2330,Z6110,Z2330,Z2330⟩⟩,⟨⟨(R u78 Z288 78),Z3645,Z7427,(R u78 Z288 78)⟩,⟨(R Z940 u20 20),(R Z4810 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1659,(R Z5541 u127 127),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6723,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3982,(R Z7647 u28 28),(R u65 Z421 65)⟩,⟨(R Z1124 u118 118),Z5201,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1871,(R Z5717 u107 107),Z1871,Z1871⟩,⟨(R u84 Z2701 84),Z6851,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z593,Z4331,Z7824,Z593⟩,⟨Z1317,Z5301,Z1317,Z1317⟩,⟨(R Z2080 u120 120),(R Z5809 u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3022 57),Z6975,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3470,Z7263,(R u1 Z38 1)⟩,⟨(R u78 Z799 78),Z4655,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5454,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6342,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z3725,Z7458,(R u7 Z315 7)⟩,⟨(R u84 Z1002 84),Z4833,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u36 Z1714 36),Z5575,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R Z2607 u118 118),Z6750,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u78 Z473 78),Z4042,Z7724,(R u78 Z473 78)⟩,⟨(R u71 Z1158 71),Z5224,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1937,Z5741,Z1937,Z1937⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6876,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u78 Z632 78),Z4399,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1366 u28 28),Z5333,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u44 Z2140 44),(R (R Z5836 u120 120) u127 127),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3115,Z7016,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3522,Z7338,(R u65 Z70 65)⟩,⟨(R u65 Z851 65),(R Z4722 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1600,(R Z5475 u107 107),Z1600,Z1600⟩,⟨Z2427,Z6466,Z2427,Z2427⟩⟩,⟨⟨(R u71 Z332 71),Z3818,Z7515,(R u71 Z332 71)⟩,⟨(R u84 Z1018 84),(R Z4865 u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1764 u100 100),(R Z5614 u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2642,Z6784,Z2642,Z2642⟩⟩,⟨⟨Z515,Z4223,(R Z7748 u28 28),Z515⟩,⟨(R Z1203 u20 20),Z5258,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1986 7),(R Z5765 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2884,Z6898,Z2884,Z2884⟩⟩,⟨⟨(R u78 Z691 78),(R Z4458 u120 120),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1392,Z5371,Z1392,Z1392⟩,⟨Z2204,(R Z5862 u127 127),Z2204,Z2204⟩,⟨(R (R Z3234 u61 61) u64 64),Z7062,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3575,Z7370,(R Z189 u100 100)⟩,⟨Z895,(R Z4783 u127 127),Z895,Z895⟩,⟨Z1640,(R (R Z5507 u120 120) u127 127),Z1640,Z1640⟩,⟨Z2488,Z6602,Z2488,Z2488⟩⟩,⟨⟨(R u71 Z364 71),Z3862,(R Z7595 u28 28),(R u71 Z364 71)⟩,⟨(R u117 Z1067 117),Z4884,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u36 Z1824 36),Z5638,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2663,Z6822,Z2663,Z2663⟩⟩,⟨⟨(R u44 Z553 44),Z4263,Z7779,(R u44 Z553 44)⟩,⟨(R u121 Z1265 121),(R Z5278 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2021 71),(R Z5789 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2953 121),Z6929,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4554 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1435 84),(R Z5396 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z5998,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3352,(R Z7134 u28 28),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3373,Z7143,(R u1 Z6 1)⟩,⟨(R u71 Z733 71),(R Z4577 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1440 84),(R Z5402 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u44 Z2261 44),Z6022,(R u44 Z2261 44),(R u44 Z2261 44)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3593,Z7385,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z903 84),Z4793,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1646,Z5514,Z1646,Z1646⟩,⟨(R Z2501 u108 108),Z6642,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u71 Z369 71),Z3880,Z7604,(R u71 Z369 71)⟩,⟨(R u54 Z1080 54),(R Z4891 u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5645,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2668,Z6837,Z2668,Z2668⟩⟩,⟨⟨(R u44 Z564 44),Z4283,Z7794,(R u44 Z564 44)⟩,⟨(R u121 Z1276 121),(R (R Z5284 u107 107) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2036 36),(R (R Z5795 u107 107) u127 127),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2962 121),Z6947,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3425,Z7224,(R u65 Z27 65)⟩,⟨(R Z784 u14 14),(R (R Z4620 u107 107) u127 127),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R Z1498 u125 125),Z5426,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2342 u125 125),Z6134,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u78 Z293 78),Z3658,Z7443,(R u78 Z293 78)⟩,⟨(R u84 Z947 84),Z4816,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1689 65),(R Z5550 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z6734,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3999,(R Z7689 u28 28),(R u65 Z430 65)⟩,⟨Z1129,Z5208,Z1129,Z1129⟩,⟨Z1902,(R Z5723 u107 107),Z1902,Z1902⟩,⟨(R u117 Z2761 117),Z6858,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z598 u108 108),Z4347,Z7846,(R Z598 u108 108)⟩,⟨Z1338,(R (R Z5311 u120 120) u127 127),Z1338,Z1338⟩,⟨(R u57 Z2091 57),Z5817,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3033 57),(R Z6982 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,Z7276,(R u1 Z43 1)⟩,⟨Z809,Z4675,Z809,Z809⟩,⟨Z1559,(R Z5463 u127 127),Z1559,Z1559⟩,⟨Z2402,Z6370,Z2402,Z2402⟩⟩,⟨⟨(R u71 Z320 71),Z3752,Z7469,(R u71 Z320 71)⟩,⟨(R u84 Z1007 84),Z4851,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1744,(R (R Z5585 u120 120) u127 127),Z1744,Z1744⟩,⟨Z2613,Z6757,Z2613,Z2613⟩⟩,⟨⟨Z480,Z4195,(R Z7735 u28 28),Z480⟩,⟨(R u71 Z1169 71),(R Z5232 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1961,(R (R Z5751 u120 120) u127 127),Z1961,Z1961⟩,⟨Z2842,Z6886,Z2842,Z2842⟩⟩,⟨⟨(R u78 Z679 78),Z4427,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1374,Z5342,Z1374,Z1374⟩,⟨(R Z2183 u108 108),(R Z5842 u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3123 u108 108),Z7022,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3547,(R Z7353 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z864,Z4769,Z864,Z864⟩,⟨(R Z1605 u127 127),Z5482,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6514,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z3830,Z7537,(R u7 Z337 7)⟩,⟨Z1023,(R Z4870 u107 107),Z1023,Z1023⟩,⟨Z1791,(R (R Z5622 u107 107) u120 120),Z1791,Z1791⟩,⟨Z2649,Z6791,Z2649,Z2649⟩⟩,⟨⟨Z525,Z4235,(R Z7754 u28 28),Z525⟩,⟨Z1210,(R Z5265 u120 120),Z1210,Z1210⟩,⟨(R u7 Z1995 7),(R Z5773 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2897,Z6910,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z700 78),Z4515,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1424,(R Z5379 u120 120),Z1424,Z1424⟩,⟨(R u44 Z2245 44),Z5954,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7080,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3380,Z7155,(R u1 Z14 1)⟩,⟨(R u71 Z742 71),(R Z4591 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5407 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2308,Z6054,Z2308,Z2308⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3613,Z7396,(R u71 (R u65 Z233 65) 71)⟩,⟨Z907,Z4800,Z907,Z907⟩,⟨Z1652,Z5519,Z1652,Z1652⟩,⟨(R Z2505 u108 108),Z6686,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u1 Z389 1),Z3884,Z7616,(R u1 Z389 1)⟩,⟨(R u54 Z1089 54),(R Z4897 u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5652 u127 127),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u36 Z2674 36),(R Z6842 u28 28),(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z577,Z4292,Z7801,Z577⟩,⟨Z1282,(R Z5289 u120 120),Z1282,Z1282⟩,⟨(R u36 Z2047 36),(R Z5800 u107 107),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6959,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3441,(R Z7249 u28 28),(R u65 Z31 65)⟩,⟨Z790,Z4628,Z790,Z790⟩,⟨(R u126 Z1535 126),Z5433,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2347 u125 125),Z6190,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z3686,(R Z7447 u28 28),(R u7 Z305 7)⟩,⟨Z958,(R Z4823 u120 120),Z958,Z958⟩,⟨(R u65 Z1698 65),(R (R Z5558 u107 107) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u54 Z2567 54),Z6739,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z450,Z4017,(R Z7695 u28 28),Z450⟩,⟨(R u7 Z1139 7),(R Z5213 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u117 Z1911 117),(R Z5729 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6864,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4367 u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1355,Z5316,Z1355,Z1355⟩,⟨(R u121 Z2115 121),(R Z5822 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),(R Z6995 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,Z7302,(R u65 Z63 65)⟩,⟨(R u1 Z823 1),Z4687,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1580,Z5467,Z1580,Z1580⟩,⟨Z2411,(R Z6410 u28 28),Z2411,Z2411⟩⟩,⟨⟨(R u71 Z325 71),Z3762,Z7488,(R u71 Z325 71)⟩,⟨(R u84 Z1011 84),(R Z4856 u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1757,(R Z5605 u120 120),Z1757,Z1757⟩,⟨Z2626,(R Z6769 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u78 Z484 78),Z4211,(R Z7740 u28 28),(R u78 Z484 78)⟩,⟨(R u71 Z1175 71),Z5237,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1971 u118 118),(R Z5755 u107 107),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2850,Z6890,Z2850,Z2850⟩⟩,⟨⟨(R u78 Z683 78),(R Z4434 u107 107),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1381,(R Z5349 u120 120),Z1381,Z1381⟩,⟨(R Z2188 u108 108),(R Z5850 u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3205 126),Z7028,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3564,(R Z7357 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z884,(R Z4775 u107 107),Z884,Z884⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5491 u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z6542 u28 28),Z2454,Z2454⟩⟩,⟨⟨(R u7 Z341 7),Z3839,(R Z7578 u28 28),(R u7 Z341 7)⟩,⟨(R u117 Z1053 117),(R (R Z4875 u107 107) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5626,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2656,(R Z6808 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R Z544 u107 107),Z4246,(R Z7766 u28 28),(R Z544 u107 107)⟩,⟨Z1222,Z5269,Z1222,Z1222⟩,⟨(R u71 Z2007 71),(R Z5778 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),Z6917,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z704 78),Z4531,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u84 Z1428 84),(R Z5384 u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u44 Z2249 44),Z5970,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3323,Z7100,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3386,(R Z7192 u28 28),(R u65 Z19 65)⟩,⟨(R u71 Z749 71),(R Z4600 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1473 u61 61),(R Z5415 u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6074,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z270,Z3619,Z7414,Z270⟩,⟨Z917,Z4806,Z917,Z917⟩,⟨Z1656,Z5536,Z1656,Z1656⟩,⟨(R u57 Z2515 57),Z6717,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u1 Z402 1),Z3931,Z7634,(R u1 Z402 1)⟩,⟨Z1107,Z5198,Z1107,Z1107⟩,⟨(R u36 Z1837 36),Z5711,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2683 36),(R Z6847 u28 28),(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z584,Z4315,Z7810,Z584⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5296,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5805 u107 107),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u57 Z3019 57),Z6968,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨Z35,Z3447,(R Z7255 u28 28),Z35⟩,⟨(R u78 Z796 78),(R Z4640 u120 120),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5438,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6294,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩⟩,⟨⟨(R u7 Z310 7),Z3710,Z7454,(R u7 Z310 7)⟩,⟨(R u84 Z999 84),Z4830,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u65 Z1704 65),(R Z5569 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2589,Z6745,Z2589,Z2589⟩⟩,⟨⟨Z469,Z4031,Z7713,Z469⟩,⟨(R u7 Z1146 7),Z5220,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1928,Z5736,Z1928,Z1928⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6869,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4387 u107 107),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1363 u28 28),(R Z5326 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2128 121),(R Z5829 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3102,Z7003,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3517,(R Z7333 u28 28),(R u65 Z67 65)⟩,⟨(R u65 Z845 65),Z4703,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1585,(R Z5472 u127 127),Z1585,Z1585⟩,⟨Z2418,Z6450,Z2418,Z2418⟩⟩,⟨⟨(R u71 Z329 71),Z3787,Z7503,(R u71 Z329 71)⟩,⟨(R u84 Z1015 84),Z4861,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1761 u100 100),Z5610,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2637,Z6774,Z2637,Z2637⟩⟩,⟨⟨Z493,Z4215,(R Z7745 u28 28),Z493⟩,⟨Z1196,(R Z5244 u120 120),Z1196,Z1196⟩,⟨Z1977,(R (R Z5760 u107 107) u127 127),Z1977,Z1977⟩,⟨(R (R Z2876 u120 120) u127 127),Z6894,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z687 78),Z4443,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1389,Z5365,Z1389,Z1389⟩,⟨(R u44 Z2196 44),Z5855,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3231,Z7044,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3570,Z7364,(R Z162 u20 20)⟩,⟨(R u84 Z891 84),Z4779,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1635,(R Z5498 u127 127),Z1635,Z1635⟩,⟨(R u44 Z2472 44),(R Z6562 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨(R u71 Z361 71),Z3859,(R Z7591 u28 28),(R u71 Z361 71)⟩,⟨Z1060,(R Z4880 u120 120),Z1060,Z1060⟩,⟨(R u36 Z1821 36),(R Z5635 u120 120),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2660,Z6815,Z2660,Z2660⟩⟩,⟨⟨Z548,(R Z4251 u127 127),Z7771,Z548⟩,⟨(R u57 Z1239 57),Z5275,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2016 71),(R Z5786 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2949 121),Z6923,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4543 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1432,Z5390,Z1432,Z1432⟩,⟨(R u44 (R u36 Z2253 36) 44),Z5986,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3339,(R Z7129 u28 28),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,Z7200,(R u65 Z23 65)⟩,⟨Z778,(R (R Z4611 u107 107) u120 120),Z778,Z778⟩,⟨Z1487,(R Z5422 u107 107),Z1487,Z1487⟩,⟨Z2332,Z6114,Z2332,Z2332⟩⟩,⟨⟨Z289,Z3647,Z7431,Z289⟩,⟨(R Z942 u20 20),Z4811,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u1 Z1663 1),(R Z5542 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6724,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3983,(R Z7649 u28 28),(R u65 Z422 65)⟩,⟨(R Z1125 u118 118),Z5202,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1894 u53 53),(R Z5718 u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u84 Z2707 84),Z6853,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4334 u107 107),Z7825,(R Z594 u108 108)⟩,⟨Z1328,(R Z5302 u127 127),Z1328,Z1328⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5810 u107 107) u127 127),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u57 Z3029 57),Z6976,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3471,Z7265,(R u1 Z39 1)⟩,⟨(R u78 Z800 78),(R Z4661 u120 120),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1553,Z5456,Z1553,Z1553⟩,⟨(R u126 Z2391 126),Z6354,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z316 7),Z3733,Z7459,(R u7 Z316 7)⟩,⟨(R u84 Z1003 84),(R Z4835 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u36 Z1723 36),(R Z5576 u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2608 u118 118),Z6753,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨Z476,(R Z4046 u127 127),Z7725,Z476⟩,⟨(R u71 Z1161 71),(R Z5226 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1951,(R Z5742 u127 127),Z1951,Z1951⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6881,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u78 Z635 78),Z4403,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1368,Z5334,Z1368,Z1368⟩,⟨(R u44 Z2151 44),(R Z5837 u127 127),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3118 u108 108),Z7017,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,Z7340,(R u65 Z71 65)⟩,⟨(R u65 Z853 65),(R Z4723 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1601 u127 127),(R (R Z5478 u107 107) u120 120),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2429,Z6486,Z2429,Z2429⟩⟩,⟨⟨(R u71 Z333 71),Z3821,(R Z7523 u28 28),(R u71 Z333 71)⟩,⟨(R u84 Z1019 84),Z4866,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1765,Z5615,Z1765,Z1765⟩,⟨Z2644,Z6785,Z2644,Z2644⟩⟩,⟨⟨Z517,Z4224,(R Z7749 u28 28),Z517⟩,⟨(R Z1204 u20 20),Z5260,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u7 Z1987 7),Z5766,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2885,Z6899,Z2885,Z2885⟩⟩,⟨⟨(R u78 Z692 78),(R Z4459 u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1393,(R Z5372 u127 127),Z1393,Z1393⟩,⟨Z2207,(R Z5866 u120 120),Z2207,Z2207⟩,⟨(R (R Z3235 u61 61) u64 64),Z7063,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z194,Z3577,Z7372,Z194⟩,⟨Z897,Z4788,Z897,Z897⟩,⟨Z1641,(R Z5508 u127 127),Z1641,Z1641⟩,⟨Z2489,Z6610,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z365 71),Z3864,(R Z7596 u28 28),(R u71 Z365 71)⟩,⟨Z1070,(R Z4886 u120 120),Z1070,Z1070⟩,⟨(R u36 Z1825 36),(R Z5640 u120 120),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2664,Z6831,Z2664,Z2664⟩⟩,⟨⟨(R u44 Z555 44),Z4271,Z7780,(R u44 Z555 44)⟩,⟨(R u121 Z1268 121),(R Z5279 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2022 71),(R Z5790 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),Z6931,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4555 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1436,Z5397,Z1436,Z1436⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6002,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3353,(R Z7135 u28 28),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3375,Z7144,(R u1 Z9 1)⟩,⟨(R u71 Z736 71),(R Z4578 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1443,Z5403,Z1443,Z1443⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6026,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3595,Z7389,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z904 84),Z4794,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1649,Z5515,Z1649,Z1649⟩,⟨(R Z2502 u108 108),Z6646,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u71 Z370 71),Z3881,Z7605,(R u71 Z370 71)⟩,⟨Z1082,Z4892,Z1082,Z1082⟩,⟨(R u36 Z1830 36),(R Z5646 u127 127),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2669 36),(R Z6839 u28 28),(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨Z573,Z4284,Z7796,Z573⟩,⟨(R u121 Z1277 121),Z5285,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2041 36),(R Z5796 u107 107),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2963 121),Z6950,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3427,(R Z7238 u28 28),(R u65 Z28 65)⟩,⟨(R u78 Z785 78),Z4621,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1499 u125 125),(R Z5428 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2344 u125 125),Z6138,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z296,Z3663,(R Z7444 u28 28),Z296⟩,⟨(R u84 Z948 84),(R Z4817 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1692 65),(R Z5552 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6735,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4010,(R Z7690 u28 28),(R u65 Z431 65)⟩,⟨(R u7 Z1132 7),Z5209,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u117 Z1903 117),(R (R Z5724 u107 107) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2764 117),Z6860,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z599,Z4351,Z7847,Z599⟩,⟨Z1339,(R Z5312 u127 127),Z1339,Z1339⟩,⟨(R u57 Z2095 57),Z5818,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),Z6983,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,Z7277,(R u1 Z44 1)⟩,⟨Z811,(R Z4681 u120 120),Z811,Z811⟩,⟨Z1560,(R Z5464 u107 107),Z1560,Z1560⟩,⟨Z2403,Z6374,Z2403,Z2403⟩⟩,⟨⟨(R u71 Z321 71),Z3754,Z7472,(R u71 Z321 71)⟩,⟨(R u84 Z1008 84),Z4852,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1746,(R Z5586 u127 127),Z1746,Z1746⟩,⟨Z2619,Z6759,Z2619,Z2619⟩⟩,⟨⟨Z481,Z4199,(R Z7736 u28 28),Z481⟩,⟨(R u71 Z1171 71),Z5233,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1963,(R Z5752 u127 127),Z1963,Z1963⟩,⟨Z2843,Z6887,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z680 78),Z4429,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1375,(R Z5343 u107 107),Z1375,Z1375⟩,⟨(R Z2185 u108 108),(R Z5844 u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3200 126),Z7024,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3548,(R Z7354 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z873,Z4770,Z873,Z873⟩,⟨Z1606,(R Z5485 u120 120),Z1606,Z1606⟩,⟨(R Z2451 u127 127),Z6526,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z3833,Z7547,(R u7 Z338 7)⟩,⟨Z1044,(R Z4871 u107 107),Z1044,Z1044⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5623 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2651,Z6794,Z2651,Z2651⟩⟩,⟨⟨Z540,(R Z4241 u120 120),(R Z7760 u28 28),Z540⟩,⟨(R u84 Z1213 84),Z5266,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1996 7),Z5774,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z6911,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4519 u107 107),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u84 Z1425 84),Z5380,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 Z2246 44),Z5958,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3317,Z7086,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,Z7156,(R u1 Z15 1)⟩,⟨(R u71 Z745 71),(R Z4594 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5409 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2310,Z6058,Z2310,Z2310⟩⟩,⟨⟨Z247,Z3614,Z7402,Z247⟩,⟨Z909,Z4803,Z909,Z909⟩,⟨Z1653,Z5532,Z1653,Z1653⟩,⟨(R Z2506 u108 108),Z6710,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u1 Z392 1),Z3885,Z7630,(R u1 Z392 1)⟩,⟨Z1103,(R Z4901 u120 120),Z1103,Z1103⟩,⟨(R u36 Z1834 36),(R Z5708 u107 107),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2677,(R Z6843 u28 28),Z2677,Z2677⟩⟩,⟨⟨Z578,Z4295,Z7803,Z578⟩,⟨Z1288,Z5290,Z1288,Z1288⟩,⟨Z2054,(R (R Z5801 u107 107) u127 127),Z2054,Z2054⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3443,(R Z7250 u28 28),(R u65 Z32 65)⟩,⟨Z791,Z4631,Z791,Z791⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5434 u107 107),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u126 Z2377 126),(R Z6194 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u7 Z306 7),Z3689,(R Z7448 u28 28),(R u7 Z306 7)⟩,⟨Z969,(R Z4825 u127 127),Z969,Z969⟩,⟨(R u65 Z1700 65),Z5560,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u54 Z2573 54),Z6740,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z456,Z4019,Z7699,Z456⟩,⟨(R u7 Z1141 7),Z5214,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u117 Z1914 117),Z5730,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6866,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z621 u14 14),Z4371,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1358,Z5320,Z1358,Z1358⟩,⟨(R u121 Z2117 121),(R Z5825 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6996 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3503,Z7314,(R u65 Z64 65)⟩,⟨(R u1 Z825 1),Z4688,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1581,Z5468,Z1581,Z1581⟩,⟨Z2412,Z6418,Z2412,Z2412⟩⟩,⟨⟨(R u71 Z326 71),Z3763,(R Z7491 u28 28),(R u71 Z326 71)⟩,⟨(R u84 Z1012 84),Z4857,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1758,Z5606,Z1758,Z1758⟩,⟨Z2632,Z6771,Z2632,Z2632⟩⟩,⟨⟨(R u78 Z485 78),Z4212,(R Z7741 u28 28),(R u78 Z485 78)⟩,⟨Z1182,(R Z5238 u107 107),Z1182,Z1182⟩,⟨(R Z1974 u118 118),(R Z5756 u107 107),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2851 u53 53),(R Z6891 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4435 u107 107),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1384,Z5350,Z1384,Z1384⟩,⟨(R u44 Z2190 44),(R (R Z5851 u120 120) u127 127),(R u44 Z2190 44),(R u44 Z2190 44)⟩,⟨(R u126 Z3206 126),Z7035,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3566,(R Z7359 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z885 u20 20),Z4776,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5493 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2459 44),(R Z6546 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨(R u7 Z342 7),Z3840,(R Z7588 u28 28),(R u7 Z342 7)⟩,⟨Z1054,Z4876,Z1054,Z1054⟩,⟨(R Z1817 u107 107),(R Z5629 u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2657,Z6810,Z2657,Z2657⟩⟩,⟨⟨(R Z545 u107 107),Z4247,(R Z7767 u28 28),(R Z545 u107 107)⟩,⟨(R u84 Z1225 84),Z5270,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2010 71),(R Z5780 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2946 57),Z6918,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z705,Z4532,Z705,Z705⟩,⟨(R u84 Z1429 84),(R Z5385 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z5974,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3325,Z7109,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3388,Z7193,(R u65 Z20 65)⟩,⟨(R u71 Z751 71),(R Z4603 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1475,(R (R Z5416 u120 120) u127 127),Z1475,Z1475⟩,⟨(R Z2321 u61 61),Z6082,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨(R u78 Z284 78),Z3620,Z7416,(R u78 Z284 78)⟩,⟨Z932,Z4807,Z932,Z932⟩,⟨Z1657,(R Z5539 u120 120),Z1657,Z1657⟩,⟨(R u57 Z2521 57),Z6719,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3939 u107 107),(R Z7645 u28 28),(R u65 Z415 65)⟩,⟨Z1108,(R Z5199 u107 107),Z1108,Z1108⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5714 u120 120),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2694,Z6848,Z2694,Z2694⟩⟩,⟨⟨Z586,Z4319,Z7815,Z586⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5297 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2078 u100 100),(R (R Z5806 u107 107) u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3020 57),(R Z6972 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3449,Z7258,(R u1 Z36 1)⟩,⟨(R u78 Z797 78),(R Z4647 u127 127),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u126 Z1544 126),(R Z5440 u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2386 126),Z6306,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 Z312 7),Z3713,Z7455,(R u7 Z312 7)⟩,⟨(R u84 Z1000 84),Z4831,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1706,(R Z5571 u127 127),Z1706,Z1706⟩,⟨Z2596,Z6746,Z2596,Z2596⟩⟩,⟨⟨Z470,(R Z4038 u120 120),Z7715,Z470⟩,⟨(R u7 Z1148 7),(R Z5221 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1931,(R Z5737 u127 127),Z1931,Z1931⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6872,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u78 Z629 78),Z4391,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1364 u28 28),Z5327,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2131 u107 107),(R Z5831 u127 127),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3104,Z7006,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,Z7334,(R u65 Z68 65)⟩,⟨(R u65 Z847 65),(R Z4707 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1590,(R Z5473 u107 107),Z1590,Z1590⟩,⟨Z2420,(R Z6454 u28 28),Z2420,Z2420⟩⟩,⟨⟨(R u71 Z330 71),Z3789,Z7506,(R u71 Z330 71)⟩,⟨(R u84 Z1016 84),Z4862,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1762 u100 100),Z5611,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2638,Z6777,Z2638,Z2638⟩⟩,⟨⟨Z503,(R Z4218 u107 107),(R Z7746 u28 28),Z503⟩,⟨Z1197,Z5245,Z1197,Z1197⟩,⟨(R u7 Z1981 7),Z5762,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u54 Z2879 54),Z6895,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u78 Z689 78),Z4447,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1390,Z5367,Z1390,Z1390⟩,⟨(R u44 Z2198 44),(R Z5860 u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7046,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3572,Z7365,(R u84 Z181 84)⟩,⟨(R u84 Z892 84),(R Z4781 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1637,(R Z5500 u120 120),Z1637,Z1637⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6566 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z3860,(R Z7592 u28 28),(R u71 Z362 71)⟩,⟨(R u117 Z1062 117),(R Z4882 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u36 Z1822 36),Z5636,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2661,Z6816,Z2661,Z2661⟩⟩,⟨⟨(R u44 Z550 44),Z4255,Z7774,(R u44 Z550 44)⟩,⟨(R u57 Z1242 57),(R Z5276 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2018 71),(R (R Z5787 u120 120) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z6926,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4547,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1433,Z5391,Z1433,Z1433⟩,⟨(R u44 Z2254 44),(R Z5990 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3341,(R Z7130 u28 28),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3415,Z7208,(R u65 Z24 65)⟩,⟨(R Z779 u14 14),(R Z4614 u107 107),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1495 u125 125),Z5423,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2334,Z6122,Z2334,Z2334⟩⟩,⟨⟨(R u78 Z290 78),Z3649,Z7437,(R u78 Z290 78)⟩,⟨Z943,(R Z4812 u127 127),Z943,Z943⟩,⟨(R u1 Z1666 1),Z5545,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6725,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3990,(R Z7650 u28 28),(R u65 Z424 65)⟩,⟨(R Z1126 u118 118),(R Z5205 u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1895 u53 53),(R Z5719 u107 107),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6854,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4335 u107 107),Z7830,(R Z595 u108 108)⟩,⟨Z1331,(R Z5304 u120 120),Z1331,Z1331⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z5814 u107 107) u120 120),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u57 Z3030 57),Z6979,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3472,Z7272,(R u1 Z40 1)⟩,⟨Z802,(R Z4663 u120 120),Z802,Z802⟩,⟨Z1554,Z5457,Z1554,Z1554⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6358,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z3735,Z7461,(R u7 Z317 7)⟩,⟨(R u84 Z1004 84),(R Z4837 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u36 Z1724 36),Z5579,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2610,(R Z6754 u28 28),Z2610,Z2610⟩⟩,⟨⟨(R u78 Z477 78),(R Z4047 u127 127),Z7730,(R u78 Z477 78)⟩,⟨(R u71 Z1163 71),Z5228,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1954,(R Z5744 u120 120),Z1954,Z1954⟩,⟨Z2825,Z6883,Z2825,Z2825⟩⟩,⟨⟨Z641,(R Z4411 u120 120),Z641,Z641⟩,⟨Z1370,Z5335,Z1370,Z1370⟩,⟨(R (R Z2161 u46 46) u58 58),Z5838,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3119,Z7019,Z3119,Z3119⟩⟩⟩,⟨⟨⟨Z87,Z3525,(R Z7343 u28 28),Z87⟩,⟨(R u65 Z854 65),(R Z4724 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1602 u127 127),(R Z5479 u107 107),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2431,(R Z6494 u28 28),Z2431,Z2431⟩⟩,⟨⟨Z334,Z3823,(R Z7524 u28 28),Z334⟩,⟨(R u84 Z1020 84),(R Z4867 u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u36 Z1771 36),(R Z5616 u127 127),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2645,Z6786,Z2645,Z2645⟩⟩,⟨⟨Z518,Z4227,(R Z7751 u28 28),Z518⟩,⟨(R Z1205 u20 20),Z5261,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1990 7),Z5768,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2888,Z6900,Z2888,Z2888⟩⟩,⟨⟨(R u78 Z693 78),Z4462,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1421,(R Z5373 u107 107),Z1421,Z1421⟩,⟨Z2215,(R (R Z5867 u120 120) u127 127),Z2215,Z2215⟩,⟨(R u126 Z3302 126),(R Z7072 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3579,Z7375,(R u7 (R u1 Z195 1) 7)⟩,⟨Z899,Z4789,Z899,Z899⟩,⟨Z1642,Z5510,Z1642,Z1642⟩,⟨Z2490,Z6622,Z2490,Z2490⟩⟩,⟨⟨(R u71 Z366 71),Z3866,Z7598,(R u71 Z366 71)⟩,⟨Z1076,Z4887,Z1076,Z1076⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5641,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2665,Z6832,Z2665,Z2665⟩⟩,⟨⟨Z557,Z4275,Z7781,Z557⟩,⟨(R u121 Z1270 121),(R Z5280 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2023 71),(R Z5791 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),Z6937,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4559,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1437 84),Z5398,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u44 Z2258 44),Z6006,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3355,(R Z7136 u28 28),Z3355,Z3355⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38179 ok38179)
