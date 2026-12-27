import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s35368 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359035) (lf 972868785286086694) (lf 90117)) (node (lf 1008911880453062800) (lf 1053968765970890854) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691389105) (lf 125359358771296) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603336999258325028) (lf 8781316788803793485836) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1400971) (lf 3252619) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 8412580074508629049372) (lf 1400875) (lf 1400875)) (node (lf 118211393167559) (lf 1103464382010146836) (lf 118211393167559) (lf 118211393167559)) (node (lf 1974509) (lf 7305604288900155785236) (lf 1974509) (lf 1974509))) (node (node (lf 12013723795) (lf 1035922481624170540) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446959) (lf 8486403092794760036404) (lf 62126769446959) (lf 62126769446959)) (node (lf 6376005711) (lf 134703731048522) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 828753600967917590) (lf 8121147447) (lf 8121147447))) (node (node (lf 981870491076804746) (lf 1026926274868150283) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 101717107859607) (lf 1080987063388209210) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509769) (lf 90165322481672) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178765) (lf 828755800662294560) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597573) (lf 3195205) (lf 909820589526040618) (lf 1597573)) (node (lf 8338730055520019054755) (lf 1026915279751708696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9445602264933595480224) (lf 8486529212276024311894) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143526599) (lf 7453205258689818394636) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 139275) (lf 94567060045848) (lf 139275) (lf 139275)) (node (lf 1053937981793255562) (lf 8486511165991677591580) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 40136939708425) (lf 1103490770423824406) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192090831) (lf 7305658332095684329492) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 98966516703378) (lf 981883684142137396) (lf 98966516703378) (lf 98966516703378)) (node (lf 106114751766673) (lf 9150666023434607001652) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396644407632502259728) (lf 675621309442588680) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 141303956054201) (lf 101165136855062) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 103914654638229) (lf 14362402902) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953526455) (lf 126456722931776) (lf 12953526455) (lf 12953526455)) (node (lf 14698561738) (lf 93463857414152) (lf 14698561738) (lf 14698561738)) (node (lf 3293463) (lf 972865486348484640) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 909831590682116158) (lf 1409392645)) (node (lf 12148056197) (lf 1035937872303685656) (lf 12148056197) (lf 12148056197)) (node (lf 14161633475) (lf 8855473106447699329120) (lf 14161633475) (lf 14161633475)) (node (lf 8121098343) (lf 7969759128750899150860) (lf 8121098343) (lf 8121098343))) (node (node (lf 1695883) (lf 123154362794008) (lf 1695883) (lf 1695883)) (node (lf 103915728511117) (lf 8412580083304722071596) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973286921) (lf 1103490771363348516) (lf 5973286921) (lf 5973286921)) (node (lf 62129856716849) (lf 101165002522644) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 819742003734659206) (lf 963870384875814966) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282388627) (lf 8412697182392592056374) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 747680004065902600) (lf 48934106488855) (lf 48934106488855)) (node (lf 17181884606) (lf 7453205266386399789082) (lf 17181884606) (lf 17181884606))) (node (node (lf 4228112407) (lf 16107266160) (lf 4228112407) (lf 4228112407)) (node (lf 12953559197) (lf 8855491103254022799424) (lf 12953559197) (lf 12953559197)) (node (lf 12913153249393488019486) (lf 909831583300042760) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178789) (lf 7453340379872779288612) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1237127) (lf 3359083) (lf 909831583702794302) (lf 1237127)) (node (lf 15503515811) (lf 1035953265466703896) (lf 15503515811) (lf 15503515811)) (node (lf 43435608825923) (lf 134701583253512) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407546245323) (lf 5903633724897170210836) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3288604689) (lf 10470121500) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 8855464070661142249516) (lf 4228243499) (lf 4228243499)) (node (lf 120410416439491) (lf 1103492971191943216) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007267) (lf 6051225692985136201750) (lf 2007267) (lf 2007267))) (node (node (lf 10330573015638421454856) (lf 1138746) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9002857885867424645268) (lf 1026926274868150330) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 972895731106496662) (lf 855768595756695560) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3219847) (lf 972878684917268506) (lf 3219847) (lf 3219847))) (node (node (lf 53330676293649) (lf 1026940568519524363) (lf 53330676293649) (lf 53330676293649)) (node (lf 11732412989545260630046) (lf 9150611991234194735176) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6778806339) (lf 118753564753928) (lf 6778806339) (lf 6778806339)) (node (lf 3457325) (lf 909828290939273254) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286727) (lf 3522875) (lf 7969786166841337839658) (lf 286727)) (node (lf 2886000675) (lf 1117019160754192486) (lf 2886000675) (lf 2886000675)) (node (lf 141300197744817) (lf 136354475212896) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099008066820260004) (lf 7305586270103599759372) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 9887580933094851559428) (lf 3449251) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 58827831894059) (lf 117658213859356) (lf 58827831894059) (lf 58827831894059)) (node (lf 127007486173379) (lf 134702523645972) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941677) (lf 6125039689778361270292) (lf 1941677) (lf 1941677))) (node (node (lf 7748434236364146507923) (lf 819754097288069172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124826914795126800) (lf 125356405981236) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449731147) (lf 666609712007053320) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 747680006884605974) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236557) (lf 1080969473014235200) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015642742935) (lf 1080990361923141690) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454570696) (lf 101166210138120) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3293453) (lf 972878685319921696) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3260743) (lf 909828291610361904) (lf 1204363)) (node (lf 10773132750418740527108) (lf 475160) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4765294659) (lf 8855473100950141190230) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941351) (lf 7453223273088327909388) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253963) (lf 100064618266648) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 8855464061865049227292) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973286983) (lf 1103472079396962336) (lf 5973286983) (lf 5973286983)) (node (lf 16175194287) (lf 6494019607249497178132) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237015) (lf 1080962874132037643) (lf 1237015) (lf 1237015)) (node (lf 16174817457) (lf 8043645207327418089526) (lf 16174817457) (lf 16174817457)) (node (lf 12396716473473078722576) (lf 765693303332175880) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1153058410180837560) (lf 7453367393773962166294) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 846764701413228692) (lf 15033491552) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 136902151184565) (lf 8412679173491640680512) (lf 136902151184565) (lf 136902151184565)) (node (lf 120410617757850) (lf 891809487940616200) (lf 120410617757850) (lf 120410617757850)) (node (lf 3490073) (lf 7010510435711887654948) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 909835988728627270) (lf 10000375941)) (node (lf 125906229502117) (lf 14630469656) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940559313576148996) (lf 8855473108646722584676) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584129097) (lf 7453277316283856453644) (lf 7584129097) (lf 7584129097))) (node (node (lf 1433759) (lf 126453166161944) (lf 1433759) (lf 1433759)) (node (lf 6936768500368374268044) (lf 8855337969871575646252) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14497161414) (lf 134702523793446) (lf 14497161414) (lf 14497161414)) (node (lf 141303419363505) (lf 7969849205141493235732) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7896026205551422750854) (lf 1035927978913873974) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 169328347856932) (lf 9150566945342316298294) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641372183) (lf 855766396733407240) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105585) (lf 7453223280784909303834) (lf 2105585) (lf 2105585))) (node (node (lf 10805829783) (lf 981902375571374166) (lf 10805829783) (lf 10805829783)) (node (lf 864795044384964764) (lf 123158724870216) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 53332690018385) (lf 107757508788232) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211559) (lf 909817290051633188) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9739988966106397196292) (lf 3539307) (lf 891820483728162884) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 1117019159478976536) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687899719) (lf 134703462531080) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411765419) (lf 6493929535256949604372) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879456909) (lf 981870490002604060) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 8043600170231632674868) (lf 7449600047) (lf 7449600047)) (node (lf 15906463941) (lf 1103512762401538096) (lf 15906463941) (lf 15906463941)) (node (lf 2023635) (lf 6125039690877872898070) (lf 2023635) (lf 2023635))) (node (node (lf 50031738724379) (lf 126452897726522) (lf 50031738724379) (lf 50031738724379)) (node (lf 65424633159703) (lf 1117002666804314170) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108003719927611542) (lf 765699900402040840) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3318163) (lf 891797393983979546) (lf 3318163) (lf 3318163))) (node (node (lf 87046201075363972919787536) (lf 1080983766396960858) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12819292335) (lf 9150666034429723279432) (lf 12819292335) (lf 12819292335)) (node (lf 15504023779) (lf 6051198665889813790732) (lf 15504023779) (lf 15504023779)) (node (lf 3244337) (lf 1071957877524906022) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3277119) (lf 7305766430581369323562) (lf 286739)) (node (lf 11476967587) (lf 819740897712504856) (lf 11476967587) (lf 11476967587)) (node (lf 106115557105825) (lf 136354743648356) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892455) (lf 6272586616372495335436) (lf 1892455) (lf 1892455))) (node (node (lf 9731940485) (lf 3219847) (lf 9731940485) (lf 9731940485)) (node (lf 90068884532267570048622602) (lf 126454307012636) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8486430125394151096454) (lf 1103466581167652886) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856897071) (lf 7305631310497920057364) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 29139004497941) (lf 864790088797028363) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783085) (lf 136351522422836) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893198023) (lf 765688905285599240) (lf 13893198023) (lf 13893198023)) (node (lf 2023639) (lf 765694406333644822) (lf 2023639) (lf 2023639))) (node (node (lf 1946378253) (lf 13422911560) (lf 1946378253) (lf 1946378253)) (node (lf 9076653869361651925158) (lf 8412616123096857378880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454570696) (lf 909818389160312840) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3260687) (lf 7969876233336327274528) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597587) (lf 3195211) (lf 7453367408067613327408) (lf 1597587)) (node (lf 12148056227) (lf 12885426200) (lf 12148056227) (lf 12148056227)) (node (lf 6644359235) (lf 9150612001129799385178) (lf 6644359235) (lf 6644359235)) (node (lf 1108016365720846502) (lf 7010510422517748121612) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81605370723245044590002182) (lf 105562176487448) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351104630041640972) (lf 9150666010240467468316) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436416069) (lf 134702523744288) (lf 5436416069) (lf 5436416069)) (node (lf 16040943823) (lf 7453250299084138692628) (lf 16040943823) (lf 16040943823))) (node (node (lf 47832447000599) (lf 100064618299446) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466419) (lf 123157516910646) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 882786895388639240) (lf 6107586579) (lf 6107586579)) (node (lf 2007277) (lf 909809593470238742) (lf 2007277) (lf 2007277))) (node (node (lf 1302559) (lf 15301640203) (lf 1302559) (lf 1302559)) (node (lf 34638576115739) (lf 8855446067257749012544) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690034775) (lf 1071953475719790600) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 7305676355290286866468) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 1071965575314260038) (lf 13221666949)) (node (lf 56628540137507) (lf 15704342552) (lf 56628540137507) (lf 56628540137507)) (node (lf 125907571876035) (lf 8855491124144743727206) (lf 125907571876035) (lf 125907571876035)) (node (lf 1621361844068073544) (lf 7453340366678639755276) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 1187857) (lf 136348502523928) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 126455380754476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12175328513094792527882) (lf 1103512761730449446) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1153054011731837104) (lf 7969885233938512265236) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 18143619768329) (lf 1080963973643681803) (lf 18143619768329) (lf 18143619768329)) (node (lf 99517816152213) (lf 8855446061760190873654) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 972859988789870600) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249018081) (lf 7453232287984164061210) (lf 17249018081) (lf 17249018081))) (node (node (lf 12819095703) (lf 1035945571099918422) (lf 12819095703) (lf 12819095703)) (node (lf 35738356244511) (lf 131954818023496) (lf 35738356244511) (lf 35738356244511)) (node (lf 12986944728738332016672) (lf 972886377069330440) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326247) (lf 7010528451209908797478) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205143287027277830) (lf 3309935) (lf 909835981749305414) (lf 9740205143287027277830)) (node (lf 12416589991) (lf 98966515908636) (lf 12416589991) (lf 12416589991)) (node (lf 56630687948871) (lf 134706147213320) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071986469458493610) (lf 7453160227091591118868) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1543675923) (lf 819749699509993516) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 1026919677798334516) (lf 16040468655) (lf 16040468655)) (node (lf 15839346884) (lf 134704671424600) (lf 15839346884) (lf 15839346884)) (node (lf 1728691) (lf 7305631311597431685142) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897477251082) (lf 131948912001035) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11437512780695877238806) (lf 15435874362) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348761) (lf 909815090625380360) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 6125057710773940551712) (lf 3547567) (lf 3547567))) (node (node (lf 106113677893777) (lf 1117015862219309152) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356162593) (lf 131955757547606) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772475619) (lf 828743704692031500) (lf 15772475619) (lf 15772475619)) (node (lf 3391797) (lf 7453376409769309945894) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 891806190077001770) (lf 1106053)) (node (lf 12013854883) (lf 1026906483658555416) (lf 12013854883) (lf 12013854883)) (node (lf 141300197630113) (lf 131957099724906) (lf 141300197630113) (lf 141300197630113)) (node (lf 7986798663) (lf 7969687071156861091852) (lf 7986798663) (lf 7986798663))) (node (node (lf 10537246853) (lf 1105931) (lf 10537246853) (lf 10537246853)) (node (lf 783720904639398026) (lf 8412679153700431380508) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1646665) (lf 1103475377260806166) (lf 1646665) (lf 1646665)) (node (lf 13503521126143398363182) (lf 6493992585651732906004) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 99516339626131) (lf 12080021515) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607919) (lf 8855464075059188760628) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843434569) (lf 909804095508938760) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577650871) (lf 891813891356016662) (lf 16577650871) (lf 16577650871))) (node (node (lf 88521223397517) (lf 1035937874786959432) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653868811560468630) (lf 117660629778496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6107521051) (lf 101166478606344) (lf 6107521051) (lf 6107521051)) (node (lf 3162391) (lf 909815091028377632) (lf 3162391) (lf 3162391)))) (node (node (node (lf 872488965) (lf 3244369) (lf 7969903263730184568880) (lf 872488965)) (node (lf 125906229436579) (lf 1116998268757737496) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235326147) (lf 8486529217773582450784) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 6494019602851450667020) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 1138712) (lf 1433745) (lf 1433745)) (node (lf 130304007577771) (lf 100067101294636) (lf 130304007577771) (lf 130304007577771)) (node (lf 4899512329) (lf 1103473179177041956) (lf 4899512329) (lf 4899512329)) (node (lf 8855513644349823500462) (lf 7305703368091958116372) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 100615985488019) (lf 900819990360948790) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282405043) (lf 131953610063926) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 972858889278226440) (lf 14698569923) (lf 14698569923)) (node (lf 17248936127) (lf 6051252716781923729434) (lf 17248936127) (lf 17248936127))) (node (node (lf 6375612447) (lf 15704342539) (lf 6375612447) (lf 6375612447)) (node (lf 1414164371814629402) (lf 8855464081656258527296) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690001951) (lf 12348686344) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211553) (lf 7010555471708161441828) (lf 3211553) (lf 3211553)))) (node (node (node (lf 73735) (lf 3178857) (lf 118759604600920) (lf 73735)) (node (lf 10847144912192639614982) (lf 1117010363385823256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907571875973) (lf 134700240912392) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545429098570) (lf 909804095912099852) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5435957261) (lf 819740903416971292) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 8412679162496524402732) (lf 3288719399) (lf 3288719399)) (node (lf 15772278987) (lf 134702523875376) (lf 15772278987) (lf 15772278987)) (node (lf 974899) (lf 909808494898135060) (lf 974899) (lf 974899))) (node (node (lf 48930482233365) (lf 105557411708939) (lf 48930482233365) (lf 48930482233365)) (node (lf 9002857885867424759972) (lf 8855473083357955145782) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 747682203089190920) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248821441) (lf 7453250302382673575962) (lf 17248821441) (lf 17248821441))) (node (node (lf 53328528777241) (lf 1117010364392734806) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576148511) (lf 9150566955237920948296) (lf 34638576148511) (lf 34638576148511)) (node (lf 140752589619360) (lf 972888576092618760) (lf 140752589619360) (lf 140752589619360)) (node (lf 3260715) (lf 7453277330577507614758) (lf 3260715) (lf 3260715)))) (node (node (node (lf 352267) (lf 3359091) (lf 1071965570348073030) (lf 352267)) (node (lf 11812520100) (lf 8412535038512355262492) (lf 11812520100) (lf 11812520100)) (node (lf 98531217821735768159698950) (lf 1103478675124649996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726117) (lf 6051225691885624573972) (lf 15906726117) (lf 15906726117))) (node (node (lf 10403094675) (lf 864785695783780396) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 105565196386356) (lf 12819226791) (lf 12819226791)) (node (lf 15839297676) (lf 134703328395332) (lf 15839297676) (lf 15839297676)) (node (lf 2007221) (lf 6125057705276382412822) (lf 2007221) (lf 2007221))) (node (node (lf 120407194820755) (lf 12886007872) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107957911) (lf 1026938369496236090) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769417) (lf 792723697592205320) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 7231871362397781671968) (lf 3227913) (lf 3227913))) (node (node (lf 864779649745649808) (lf 1080989262411497483) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 175926222913568) (lf 126458467762266) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442787) (lf 7453151215494289850380) (lf 15772442787) (lf 15772442787)) (node (lf 3359031) (lf 7969903258232626429990) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 7010555475006696325162) (lf 155653)) (node (lf 1335331) (lf 1080990363466727526) (lf 1335331) (lf 1335331)) (node (lf 106115691389089) (lf 126458870415456) (lf 106115691389089) (lf 106115691389089)) (node (lf 125909316706469) (lf 5682272791614206427148) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1663115) (lf 3375481) (lf 1663115) (lf 1663115)) (node (lf 32438747504683) (lf 8486367050803601473564) (lf 32438747504683) (lf 32438747504683)) (node (lf 127007486189767) (lf 1103469879568367636) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175177901) (lf 7453178241490100633620) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161207443) (lf 1080958476085461003) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446957) (lf 8855337974269622157364) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449747535) (lf 134703731163210) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 7010510428015306260502) (lf 7986798647) (lf 7986798647))) (node (node (lf 981871590588432522) (lf 1035933476472012864) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 135802102669479) (lf 1035953265466703930) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930391) (lf 90166262005768) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195149) (lf 7453250305681208459296) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3162439) (lf 8781559999676346351658) (lf 1204359)) (node (lf 1351717) (lf 1053936877918584856) (lf 1351717) (lf 1351717)) (node (lf 9445602264933327044768) (lf 8634103164865969160278) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143526567) (lf 7969714092754625363980) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253969) (lf 94567328481304) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 9150593952646429409308) (lf 1417261) (lf 1417261)) (node (lf 48933703852103) (lf 1103492969447112726) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507192090799) (lf 7453232284685629177876) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 98966046916740) (lf 1008905281906409524) (lf 98966046916740) (lf 98966046916740)) (node (lf 132504104607917) (lf 12214288438) (lf 132504104607917) (lf 132504104607917)) (node (lf 12396716465226540187664) (lf 693635708220506120) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1153058410315284696) (lf 7305766419586253045782) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 103914654638221) (lf 14362001419) (lf 103914654638221) (lf 103914654638221)) (node (lf 136902151184567) (lf 128655746220096) (lf 136902151184567) (lf 136902151184567)) (node (lf 14698561690) (lf 93464796938248) (lf 14698561690) (lf 14698561690)) (node (lf 3326231) (lf 972865486751203360) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483134469) (lf 3162463) (lf 972881985465417790) (lf 2483134469)) (node (lf 15369412773) (lf 1080973869248479256) (lf 15369412773) (lf 15369412773)) (node (lf 15235375299) (lf 9150621011627589025888) (lf 15235375299) (lf 15235375299)) (node (lf 7584145481) (lf 8781415867995595816972) (lf 7584145481) (lf 7584145481))) (node (node (lf 1302663) (lf 125353386082328) (lf 1302663) (lf 1302663)) (node (lf 130304007577741) (lf 8855301941074556616748) (lf 130304007577741) (lf 130304007577741)) (node (lf 119310502125765) (lf 134701180911652) (lf 119310502125765) (lf 119310502125765)) (node (lf 7583965233) (lf 972878684514615316) (lf 7583965233) (lf 7583965233))) (node (node (lf 963857191810515078) (lf 981884783385329718) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 819754100241744018) (lf 8486484158687564480566) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232641470535) (lf 765694402843820040) (lf 52232641470535) (lf 52232641470535)) (node (lf 17181819070) (lf 7969714100451206758426) (lf 17181819070) (lf 17181819070))) (node (node (lf 6375596055) (lf 16644104312) (lf 6375596055) (lf 6375596055)) (node (lf 12685058221) (lf 9150666030031676768320) (lf 12685058221) (lf 12685058221)) (node (lf 12913148743045081579550) (lf 104458973855752) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195173) (lf 7453367401470543560740) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1368199) (lf 3391851) (lf 7969903271426765963326) (lf 1368199)) (node (lf 15503581351) (lf 1080989262411497496) (lf 15503581351) (lf 15503581351)) (node (lf 56629748359235) (lf 134701985955848) (lf 56629748359235) (lf 56629748359235)) (node (lf 130307900137643) (lf 6051207677487115059220) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 5436088337) (lf 963856091224653852) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 8855473077860397006892) (lf 7449468971) (lf 7449468971)) (node (lf 129206509461699) (lf 134701986218032) (lf 129206509461699) (lf 129206509461699)) (node (lf 2007251) (lf 6272586621870053474326) (lf 2007251) (lf 2007251))) (node (node (lf 10330573015638421438472) (lf 117656804573242) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1499191) (lf 1080969471201902650) (lf 1499191) (lf 1499191)) (node (lf 1108004270019068054) (lf 891797393312530440) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227907) (lf 7453340374375221149722) (lf 3227907) (lf 3227907))) (node (node (lf 87045020344130017658339344) (lf 1026940571136852058) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12953575607) (lf 8634112164368642523208) (lf 12953575607) (lf 12953575607)) (node (lf 7181492323) (lf 5534689831825006821388) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 101166210482214) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155659) (lf 3162431) (lf 8781442906086034505770) (lf 155659)) (node (lf 3422871587) (lf 1117021359777448042) (lf 3422871587) (lf 3422871587)) (node (lf 141300197744801) (lf 126459138850916) (lf 141300197744801) (lf 141300197744801)) (node (lf 1099004218327990436) (lf 7453160222693544607756) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 9887652990688889487364) (lf 3506553) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 58827831861283) (lf 119857237147676) (lf 58827831861283) (lf 58827831861283)) (node (lf 127008023044291) (lf 1103492969312894996) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 6272613642368306118676) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 819754091852234763) (lf 1220629) (lf 1220629)) (node (lf 11216124835161333678096) (lf 126455917625396) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6375989319) (lf 693631310173929480) (lf 6375989319) (lf 6375989319)) (node (lf 16712130775) (lf 6494019608349008805910) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214830107) (lf 1116998269764829248) (lf 2214830107) (lf 2214830107)) (node (lf 135802505322663) (lf 1117019159478976570) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159866687688) (lf 855775192826560520) (lf 123159866687688) (lf 123159866687688)) (node (lf 3162383) (lf 7305766425083811184672) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3293511) (lf 101166881570864) (lf 1335435)) (node (lf 10773348923200854310916) (lf 123151745237016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033730115) (lf 9150621006130030886998) (lf 5033730115) (lf 5033730115)) (node (lf 131407143297191) (lf 7969732107153134878732) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385035) (lf 100064886702104) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 9150611967044938924060) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166964745) (lf 1103473178908606496) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943847) (lf 828755799856988180) (lf 16040943847) (lf 16040943847))) (node (node (lf 47830433718291) (lf 1080962875944468532) (lf 47830433718291) (lf 47830433718291)) (node (lf 16174686353) (lf 8855301946572114755638) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 792714901499052040) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 891795194960723990) (lf 2105589) (lf 2105589))) (node (node (lf 846764701413228684) (lf 15033524320) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16711622837) (lf 8855401031261475225664) (lf 16711622837) (lf 16711622837)) (node (lf 794715) (lf 909823886718533640) (lf 794715) (lf 794715)) (node (lf 3162395) (lf 7453232293481722200100) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074117765) (lf 3342687) (lf 108863999836230) (lf 11074117765)) (node (lf 125906229436549) (lf 15033171992) (lf 125906229436549) (lf 125906229436549)) (node (lf 1459221259480481796) (lf 9150621013826612281444) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8121000009) (lf 7969786150348663422988) (lf 8121000009) (lf 8121000009))) (node (node (lf 1695903) (lf 128652189450264) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 119858310889516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14497161412) (lf 1103490771497566246) (lf 14497161412) (lf 14497161412)) (node (lf 140753663541484) (lf 7453367392674450538516) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 18143619768341) (lf 1035927979182309430) (lf 18143619768341) (lf 18143619768341)) (node (lf 169328347856916) (lf 8412724203990356328502) (lf 169328347856916) (lf 169328347856916)) (node (lf 103367511432038939215151174) (lf 891795194289242120) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105569) (lf 6272640667264605274138) (lf 2105569) (lf 2105569))) (node (node (lf 12819112095) (lf 1008923973335646294) (lf 12819112095) (lf 12819112095)) (node (lf 1564735) (lf 125357748158536) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 972885277557686280) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227943) (lf 909817290991157284) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760533807327459983364) (lf 3162479) (lf 7969885260326791331908) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 1080992560946429976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834057990211) (lf 134703730999304) (lf 47834057990211) (lf 47834057990211)) (node (lf 129207851638955) (lf 828744804740546580) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879587985) (lf 1026906486276390940) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 8264961099116549947444) (lf 11879702699) (lf 11879702699)) (node (lf 13624713357) (lf 134703463465030) (lf 13624713357) (lf 13624713357)) (node (lf 2023603) (lf 6272613643467817746454) (lf 2023603) (lf 2023603))) (node (node (lf 50031738740763) (lf 126453166161978) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437260579116744491030) (lf 14630469690) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1777753) (lf 101165807435784) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 909811792493494298) (lf 3350935) (lf 3350935))) (node (node (lf 106113677910173) (lf 1117012563684425818) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819292319) (lf 123159664394326) (lf 12819292319) (lf 12819292319)) (node (lf 15772459235) (lf 6124985642184786214924) (lf 15772459235) (lf 15772459235)) (node (lf 3309873) (lf 7305766428382346068006) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3309887) (lf 7453340383171314171946) (lf 548883)) (node (lf 12013838499) (lf 85765799510040) (lf 12013838499) (lf 12013838499)) (node (lf 106115288670369) (lf 128658296356966) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913024071) (lf 6493947545257412608012) (lf 6913024071) (lf 6913024071))) (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267569981440010) (lf 128653330300956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8486466154191170060422) (lf 1103469879702585366) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13503521126143666995278) (lf 7453205263087864905748) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 29138736029701) (lf 864790093830291508) (lf 29138736029701) (lf 29138736029701)) (node (lf 132503030849709) (lf 8412679166894570913844) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714443) (lf 792710503452475400) (lf 16040714443) (lf 16040714443)) (node (lf 2023607) (lf 7010555464011580047382) (lf 2023607) (lf 2023607))) (node (node (lf 18143888187405) (lf 963880280480464968) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361651925142) (lf 8486403099391829803072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354476007624) (lf 91264834125832) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293455) (lf 7453376406470775062560) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597603) (lf 3342667) (lf 7453376415266868084784) (lf 1597603)) (node (lf 15369281699) (lf 1026926274868150296) (lf 15369281699) (lf 15369281699)) (node (lf 13356277955) (lf 8855473103149164445786) (lf 13356277955) (lf 13356277955)) (node (lf 1071983720075411622) (lf 7305658327697637818380) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187979) (lf 109960223064088) (lf 1187979) (lf 1187979)) (node (lf 1351106279510409228) (lf 98967589650476) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535120437257) (lf 1103486373048336416) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943791) (lf 7969759133148945661972) (lf 16040943791) (lf 16040943791))) (node (node (lf 84022336846697872777953286) (lf 100064886734902) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 125356540198966) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 891794094777597960) (lf 14698602707) (lf 14698602707)) (node (lf 2007229) (lf 7969903249436533407766) (lf 2007229) (lf 2007229))) (node (node (lf 2214846491) (lf 15301959780) (lf 2214846491) (lf 2214846491)) (node (lf 34638576050203) (lf 9150593972437638709312) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034767) (lf 107764488110088) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 7453250307880231714852) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 111063023091786) (lf 13221798021)) (node (lf 56628540203047) (lf 16107044888) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369543875) (lf 9150666050922397696102) (lf 15369543875) (lf 15369543875)) (node (lf 1621361844068057160) (lf 7453367388276404027404) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 1140957193) (lf 136348770959384) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488437388) (lf 128654404042796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12175328519692063694858) (lf 1103478677137915946) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 140753663541424) (lf 891794096388620308) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 48930482233367) (lf 1080963975456096310) (lf 48930482233367) (lf 48930482233367)) (node (lf 103916265447589) (lf 8486529194683838267446) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 82469680496648) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249018049) (lf 6494019610548032061466) (lf 17249018049) (lf 17249018049))) (node (node (lf 855771900802187414) (lf 1035945571368353878) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738356211759) (lf 136352864600136) (lf 35738356211759) (lf 35738356211759)) (node (lf 141302345441441) (lf 108857959956488) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162411) (lf 7453250308979743342630) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1138699) (lf 3342703) (lf 909835982688829510) (lf 1138699)) (node (lf 12416589989) (lf 8486313007608072929308) (lf 12416589989) (lf 12416589989)) (node (lf 98530627489893313900199942) (lf 1103463281961631756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1062978719843958954) (lf 675621313334919188) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1812111379) (lf 94567060160556) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 1035926877187293236) (lf 11745452199) (lf 11745452199)) (node (lf 13557596300) (lf 134706147819630) (lf 13557596300) (lf 13557596300)) (node (lf 1108019663920054450) (lf 7453205264187376533526) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85232590957989897410068490) (lf 136348770959418) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11437512784544503480342) (lf 15704342586) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426882121) (lf 972865486348091400) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 7453223284083444187168) (lf 3383707) (lf 3383707))) (node (node (lf 123705863938193) (lf 1035953267681312868) (lf 123705863938193) (lf 123705863938193)) (node (lf 175926223028272) (lf 136353804124246) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 7010429357724455305228) (lf 15504007363) (lf 15504007363)) (node (lf 3424565) (lf 891803991053746214) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 8781541985277836836906) (lf 1138821)) (node (lf 15235080355) (lf 1035913683047514136) (lf 15235080355) (lf 15235080355)) (node (lf 7121298999747529801888) (lf 136355146301546) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6912794663) (lf 6272613637970259607564) (lf 6912794663) (lf 6912794663))) (node (node (lf 11610988677) (lf 117656804573195) (lf 11610988677) (lf 11610988677)) (node (lf 8633859947400709554314) (lf 9150548916650155622428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 1103478675795738646) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503516619794991923246) (lf 7453223277486374420500) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 99516339626117) (lf 12080734260) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953460909) (lf 9150611980239078457396) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192783) (lf 76971182751752) (lf 62128917192783) (lf 62128917192783)) (node (lf 2039929) (lf 909828289865531414) (lf 2039929) (lf 2039929))) (node (node (lf 103914654638235) (lf 1080973871060746312) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115288719541) (lf 119859653066816) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909905947) (lf 855777391849848840) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211543) (lf 7969903254934091546656) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409359877) (lf 3260753) (lf 909823888060923952) (lf 1409359877)) (node (lf 12148121765) (lf 13422362648) (lf 12148121765) (lf 12148121765)) (node (lf 13624729795) (lf 8634103170363527299168) (lf 13624729795) (lf 13624729795)) (node (lf 7584145509) (lf 7010528436916257636364) (lf 7584145509) (lf 7584145509))) (node (node (lf 1695889) (lf 117656804573208) (lf 1695889) (lf 1695889)) (node (lf 103915460059301) (lf 8043600165833586163756) (lf 103915460059301) (lf 103915460059301)) (node (lf 5973352521) (lf 1103475378200330276) (lf 5973352521) (lf 5973352521)) (node (lf 1974385) (lf 7453277320681902964756) (lf 1974385) (lf 1974385))) (node (node (lf 118208171532435) (lf 12214919222) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170915) (lf 136351656640566) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 81370168852488) (lf 14698569875) (lf 14698569875)) (node (lf 16577847487) (lf 6272613645666841002010) (lf 16577847487) (lf 16577847487))) (node (node (lf 2080595991) (lf 16107044871) (lf 2080595991) (lf 2080595991)) (node (lf 1414162721943142426) (lf 9150611986836148224064) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909938767) (lf 118759604551688) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244321) (lf 7453277329477995986980) (lf 3244321) (lf 3244321)))) (node (node (node (lf 188423) (lf 3228009) (lf 7453367415764194721854) (lf 188423)) (node (lf 10847144912193109417990) (lf 1026943867054456856) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15369543813) (lf 134700912082952) (lf 15369543813) (lf 15369543813)) (node (lf 1630363545429098538) (lf 7969903243938975268876) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 2214731785) (lf 85771235573788) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 8412724198492798189612) (lf 4228259887) (lf 4228259887)) (node (lf 14698504387) (lf 1103486374122078256) (lf 14698504387) (lf 14698504387)) (node (lf 679987) (lf 8781559987581718446100) (lf 679987) (lf 679987))) (node (node (lf 48929945329673) (lf 109960491499578) (lf 48929945329673) (lf 48929945329673)) (node (lf 9002857885867424759956) (lf 9150620988537844842550) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 765696601867108360) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 7010555466210603302938) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293661) (lf 1117010363385823243) (lf 53330676293661) (lf 53330676293661)) (node (lf 96111964126363120197550110) (lf 8855446071655795523656) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859683) (lf 111056983244808) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 855785095410728998) (lf 3309867) (lf 3309867)))) (node (node (node (lf 614411) (lf 3391859) (lf 972888576092667978) (lf 614411)) (node (lf 12349391012) (lf 10469457948) (lf 12349391012) (lf 12349391012)) (node (lf 113812943986883) (lf 134702523580428) (lf 113812943986883) (lf 113812943986883)) (node (lf 1941739) (lf 6272586620770541846548) (lf 1941739) (lf 1941739))) (node (node (lf 12013707411) (lf 11543085067) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 8412580087702768582708) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 134703462613062) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 6272631657866327261206) (lf 2023543) (lf 2023543))) (node (node (lf 711654513434574986) (lf 12885426187) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105015777091751) (lf 1080983764853276730) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287234073) (lf 855774093314916360) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260681) (lf 7305658338692754096160) (lf 3260681) (lf 3260681))) (node (node (lf 1008894837821505680) (lf 1080989264223535204) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115691421881) (lf 128657491050586) (lf 106115691421881) (lf 106115691421881)) (node (lf 8634112179769926238370) (lf 666609716033650700) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408183) (lf 909818390502785062) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 7305703380186586021930) (lf 286725)) (node (lf 2617548835) (lf 1080990363735162982) (lf 2617548835) (lf 2617548835)) (node (lf 141300197744825) (lf 128657893703776) (lf 141300197744825) (lf 141300197744825)) (node (lf 130307497435301) (lf 6272568601973985820684) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 32438613270563) (lf 9150449837458353291292) (lf 32438613270563) (lf 32438613270563)) (node (lf 127008023060679) (lf 1103475377126588436) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941733) (lf 7969687075554907602964) (lf 1941733) (lf 1941733))) (node (node (lf 12013756563) (lf 1116987274648551468) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446929) (lf 119858847760436) (lf 62126769446929) (lf 62126769446929)) (node (lf 5302214727) (lf 134704670638160) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 7305658333195195957270) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 1035933476740448320) (lf 1286173) (lf 1286173)) (node (lf 105015642841239) (lf 1080989262411497530) (lf 105015642841239) (lf 105015642841239)) (node (lf 136903762043081) (lf 1071946878649925640) (lf 136903762043081) (lf 136903762043081)) (node (lf 3244301) (lf 7453277327278972731424) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3211591) (lf 8781623050071129653290) (lf 1335431)) (node (lf 55528894275619) (lf 1026919677798285336) (lf 55528894275619) (lf 55528894275619)) (node (lf 9445602263833815416992) (lf 8855464093750886432854) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 127008828350631) (lf 6272631652368769122316) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385041) (lf 98965106622488) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 8486529180390187106332) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436416071) (lf 1103500666028621846) (lf 5436416071) (lf 5436416071)) (node (lf 16175194343) (lf 7969741118750436147220) (lf 16175194343) (lf 16175194343))) (node (node (lf 810733704834072708) (lf 1026919680415924276) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132503030833297) (lf 981884780365168694) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716473473078771728) (lf 720657306387382280) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1153058410315284664) (lf 7453340372176197894166) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914386137229) (lf 14630838362) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711622839) (lf 131954281152576) (lf 16711622839) (lf 16711622839)) (node (lf 14698496154) (lf 1071950177184858120) (lf 14698496154) (lf 14698496154)) (node (lf 3408153) (lf 6272640672762163413028) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3211615) (lf 107764488208452) (lf 4630618117)) (node (lf 15369281669) (lf 1117002666804314136) (lf 15369281669) (lf 15369281669)) (node (lf 8338874188302428700867) (lf 9150666047623862812768) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121016393) (lf 828759097855049740) (lf 8121016393) (lf 8121016393))) (node (node (lf 1433735) (lf 125353654517784) (lf 1433735) (lf 1433735)) (node (lf 103915460010125) (lf 109962706092076) (lf 103915460010125) (lf 103915460010125)) (node (lf 118760746303684) (lf 1103512761596231716) (lf 118760746303684) (lf 118760746303684)) (node (lf 1657386792661942320) (lf 101165002637332) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 963870385950048390) (lf 1026920777309929483) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1482805) (lf 8634058111277509328950) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 792716001010696200) (lf 47834326425623) (lf 47834326425623)) (node (lf 16510730430) (lf 6272631660065350516762) (lf 16510730430) (lf 16510730430))) (node (node (lf 6375858207) (lf 16643981323) (lf 6375858207) (lf 6375858207)) (node (lf 12685058205) (lf 117661166649416) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 891820483057057800) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 7453376408669798318116) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1630343) (lf 3441003) (lf 909831584642318398) (lf 1630343)) (node (lf 15503646887) (lf 1117018059967332376) (lf 15503646887) (lf 15503646887)) (node (lf 47834058006599) (lf 16443179016) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411962059) (lf 6124994653782087483412) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5436219409) (lf 963856091493089308) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 9150666019036560490540) (lf 4228243495) (lf 4228243495)) (node (lf 129207314800843) (lf 1103500667773452336) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007219) (lf 7453178242589612261398) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 125353386082362) (lf 1269787) (lf 1269787)) (node (lf 30239992635415) (lf 13422362682) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 909811792090447880) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3252619) (lf 7453367395972985421850) (lf 3252619) (lf 3252619))) (node (node (lf 87046200935750735069642768) (lf 1035947770123173978) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12953575599) (lf 8855473093253559795784) (lf 12953575599) (lf 12953575599)) (node (lf 6913024067) (lf 5682263784414951669772) (lf 6913024067) (lf 6913024067)) (node (lf 3178801) (lf 972878685722574886) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286731) (lf 3211583) (lf 909828291207708714) (lf 286731)) (node (lf 6644097059) (lf 1117024658043895920) (lf 6644097059) (lf 6644097059)) (node (lf 106115557171377) (lf 128658162139236) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003074083391570215076) (lf 5903651734897633214476) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9887652997286160605194) (lf 3539321) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 90067113590792198824411146) (lf 123155772080156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127008023109831) (lf 134700107169812) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856929895) (lf 828750302298767380) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 15944596496403) (lf 819754097556504628) (lf 15944596496403) (lf 15944596496403)) (node (lf 11216124835161333661712) (lf 128654940913716) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 7449731143) (lf 738667307118723080) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 7305676347593705472022) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944730714125) (lf 1116998270033264704) (lf 15944730714125) (lf 15944730714125)) (node (lf 135801968320663) (lf 1117024657037197370) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354476007638) (lf 882796790993436680) (lf 136354476007638) (lf 136354476007638)) (node (lf 3211535) (lf 7453340377673756033056) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3342663) (lf 7305766433879904206896) (lf 1597579)) (node (lf 10773348927598900822020) (lf 125351036928024) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5033746499) (lf 9150666042126304673878) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 6272640659568023879692) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385055) (lf 9060171800) (lf 385055) (lf 385055)) (node (lf 11068262641749675245580) (lf 8855473069064303984668) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 4899528713) (lf 1103475377931894816) (lf 4899528713) (lf 4899528713)) (node (lf 131407411994831) (lf 7010528441314304147476) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 30238650343447) (lf 1116991672695062580) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607889) (lf 109963377180726) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107619411) (lf 101165002031112) (lf 6107619411) (lf 6107619411)) (node (lf 2105581) (lf 7969885235038023893014) (lf 2105581) (lf 2105581))) (node (node (lf 846763051944411276) (lf 15301640199) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16711688377) (lf 8855419045659984740416) (lf 16711688377) (lf 16711688377)) (node (lf 745501) (lf 96762392346632) (lf 745501) (lf 745501)) (node (lf 3195163) (lf 6494019616045590200356) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 972886383511928902) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 15301640216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1459221259681832964) (lf 9150639028225121796196) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 8121098313) (lf 909828289194442764) (lf 8121098313) (lf 8121098313))) (node (node (lf 1695919) (lf 131950455947288) (lf 1695919) (lf 1695919)) (node (lf 8707655931444491223180) (lf 123156845821996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 1103492970520854566) (lf 1663051) (lf 1663051)) (node (lf 1153054011731837104) (lf 7453376399873705295892) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 13745439023113) (lf 1053942377691824182) (lf 13745439023113) (lf 13745439023113)) (node (lf 1387137825643986964) (lf 8486511180285328752694) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151126) (lf 909809593067159560) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105537) (lf 828753601236353050) (lf 2105537) (lf 2105537))) (node (node (lf 10671579287) (lf 1026938371845161046) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244535) (lf 126457259802696) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332689952801) (lf 909835981346619400) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 6494019617145101828134) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205138888510980100) (lf 3260783) (lf 909834882237677636) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 1117024657037197336) (lf 11879637157) (lf 11879637157)) (node (lf 56630151012419) (lf 16442327048) (lf 56630151012419) (lf 56630151012419)) (node (lf 1071986469458690250) (lf 7010438369321756573716) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 96767761850508) (lf 1053928084040663068) (lf 96767761850508) (lf 96767761850508)) (node (lf 11879702695) (lf 8486322028001467220020) (lf 11879702695) (lf 11879702695)) (node (lf 15906463885) (lf 134703731900490) (lf 15906463885) (lf 15906463885)) (node (lf 1859795) (lf 6493974572352735019030) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 128651921014842) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11437512784544503578662) (lf 15033172026) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348809) (lf 855771894291628040) (lf 53332287348809) (lf 53332287348809)) (node (lf 3449251) (lf 7969903251635556663322) (lf 3449251) (lf 3449251))) (node (node (lf 123705863954589) (lf 1053965467436007520) (lf 123705863954589) (lf 123705863954589)) (node (lf 864796144030826654) (lf 125358687682646) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789635) (lf 6272559594774731063308) (lf 15369789635) (lf 15369789635)) (node (lf 3326257) (lf 7453340380972290916390) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 7453367404769078444074) (lf 548899)) (node (lf 15235063971) (lf 864776894657298456) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695665) (lf 131956831289446) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449927751) (lf 7305604284502109274124) (lf 7449927751) (lf 7449927751))) (node (node (lf 10537279629) (lf 3383707) (lf 10537279629) (lf 10537279629)) (node (lf 129204361732267) (lf 131951865233436) (lf 129204361732267) (lf 129204361732267)) (node (lf 8486466157489772093574) (lf 1103472078725873686) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 110620845065368920025317422) (lf 7969714097152671875092) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 83417800140907063963435012) (lf 900818890849321012) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953460911) (lf 8486511179185817124916) (lf 12953460911) (lf 12953460911)) (node (lf 16040714439) (lf 855760899175186440) (lf 16040714439) (lf 16040714439)) (node (lf 16577781975) (lf 7453277321781414592534) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214830101) (lf 1008916276754251848) (lf 2214830101) (lf 2214830101)) (node (lf 9076626847213796245654) (lf 8633977051981774651456) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 91265773649928) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 891800692518862880) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 891809488611885104) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 1053947873035026456) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624713411) (lf 9150621008329054142554) (lf 13624713411) (lf 13624713411)) (node (lf 1108012517094375590) (lf 7453232280287582666764) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1187975) (lf 1105944) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 8412526040109193527340) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973286981) (lf 1103492970118201376) (lf 5973286981) (lf 5973286981)) (node (lf 16040911055) (lf 828759098391920660) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517438318590189256710) (lf 864791193073483830) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959857203) (lf 126456051843126) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 909808493555515400) (lf 14430134467) (lf 14430134467)) (node (lf 1941693) (lf 909809594409762838) (lf 1941693) (lf 1941693))) (node (node (lf 2214846487) (lf 15436144742) (lf 2214846487) (lf 2214846487)) (node (lf 32439015923739) (lf 8486529200181396406336) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034719) (lf 108863999754248) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326235) (lf 7969759141945038684196) (lf 3326235) (lf 3326235)))) (node (node (node (lf 882795696851353733) (lf 3457381) (lf 972888582535184458) (lf 882795696851353733)) (node (lf 10846928735012479320070) (lf 16643981336) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15369576645) (lf 134699569741832) (lf 15369576645) (lf 15369576645)) (node (lf 1925227) (lf 7453376395475658784780) (lf 1925227) (lf 1925227))) (node (node (lf 2214731789) (lf 810733704162213916) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 131952938975276) (lf 1433647) (lf 1433647)) (node (lf 99740291233317385788735498) (lf 1103490771766001706) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140753663525040) (lf 909808493958610964) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 48929945346057) (lf 1116992772206690358) (lf 48929945346057) (lf 48929945346057)) (node (lf 103916265447573) (lf 8855464076158700388406) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 720660604922314760) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248952545) (lf 828755800259641370) (lf 17248952545) (lf 17248952545))) (node (node (lf 1318945) (lf 1080981567373705302) (lf 1318945) (lf 1318945)) (node (lf 35738356211743) (lf 8486466154184659615816) (lf 35738356211743) (lf 35738356211743)) (node (lf 17181712600) (lf 1071965570347876360) (lf 17181712600) (lf 17181712600)) (node (lf 3195179) (lf 8781415882289246978086) (lf 3195179) (lf 3195179)))) (node (node (node (lf 106507) (lf 3408241) (lf 972886377069412422) (lf 106507)) (node (lf 101166882275492) (lf 9150395794262824747036) (lf 101166882275492) (lf 101166882275492)) (node (lf 98531217785703672605851654) (lf 1103472078054785036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071985919098699946) (lf 7969669061156398088212) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1812127763) (lf 94561892663307) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 1053941275965210676) (lf 12819226795) (lf 12819226795)) (node (lf 15839346828) (lf 1103492972131467326) (lf 15839346828) (lf 15839346828)) (node (lf 2040053) (lf 7969714098252183502870) (lf 2040053) (lf 2040053))) (node (node (lf 120407194837147) (lf 900825487650652224) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091763) (lf 16107044922) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106505241) (lf 747687700647411720) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178761) (lf 7969732118148251156512) (lf 3178761) (lf 3178761))) (node (node (lf 123708011454621) (lf 1035953267949748324) (lf 123708011454621) (lf 123708011454621)) (node (lf 175926223028256) (lf 123159932829786) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 7231790286609372577804) (lf 15504007331) (lf 15504007331)) (node (lf 3473717) (lf 891803991993270310) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 909820588586516522) (lf 1204357)) (node (lf 12013887651) (lf 1080949679992307736) (lf 12013887651) (lf 12013887651)) (node (lf 9445602264933595545776) (lf 136355548954736) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 56631493189671) (lf 7010483400919983849484) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 11611119757) (lf 123154362793995) (lf 11611119757) (lf 11611119757)) (node (lf 1053937981860438154) (lf 9150566931048665137180) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 48933166964805) (lf 134702523662358) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192090855) (lf 6272640663966070390804) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 810733704834072708) (lf 963869285364187188) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11879686289) (lf 8855473082258443518004) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192777) (lf 76972122275848) (lf 62128917192777) (lf 62128917192777)) (node (lf 206716307161176) (lf 101165136740374) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 86322065875085) (lf 1117002667811340360) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416639157) (lf 123158187999296) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 891806189405683720) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 909815091967901728) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483101701) (lf 3293521) (lf 8781560002974881234992) (lf 2483101701)) (node (lf 11611185285) (lf 963880277192015896) (lf 11611185285) (lf 11611185285)) (node (lf 14161600707) (lf 8855464099248444571744) (lf 14161600707) (lf 14161600707)) (node (lf 8121016421) (lf 7305676342096147333132) (lf 8121016421) (lf 8121016421))) (node (node (lf 1302667) (lf 119855827861528) (lf 1302667) (lf 1302667)) (node (lf 130303739125901) (lf 11543199788) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933703852041) (lf 1103478676735262756) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584211025) (lf 891813891221798932) (lf 7584211025) (lf 7584211025))) (node (node (lf 118209782145171) (lf 12214255627) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170899) (lf 8486466144289054965814) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 693636807732150280) (lf 1761367) (lf 1761367)) (node (lf 17181884654) (lf 6493974574551758274586) (lf 17181884654) (lf 17181884654))) (node (node (lf 4228112411) (lf 16107233392) (lf 4228112411) (lf 4228112411)) (node (lf 12953559221) (lf 8855473088855513284672) (lf 12953559221) (lf 12953559221)) (node (lf 105784551419033653416149022) (lf 12348801032) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277089) (lf 7969786163542802956324) (lf 3277089) (lf 3277089)))) (node (node (node (lf 319495) (lf 3309929) (lf 7453376422963449479230) (lf 319495)) (node (lf 88859811120685952352403462) (lf 1035951066443415576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026930679425286276) (lf 134701180551176) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1630363545428901930) (lf 909804096851623948) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288473609) (lf 10470088732) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 8486529189186280128556) (lf 7449485359) (lf 7449485359)) (node (lf 15772246211) (lf 1103489672657010736) (lf 15772246211) (lf 15772246211)) (node (lf 1666396739890462770) (lf 972858889278717972) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 48930482233353) (lf 1105978) (lf 48930482233353) (lf 48930482233353)) (node (lf 9002839869819446395028) (lf 9150666024534118629430) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 792718200033984520) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 7453277323980437848090) (lf 3187075) (lf 3187075))) (node (node (lf 35736342700049) (lf 1117010364661170262) (lf 35736342700049) (lf 35736342700049)) (node (lf 11732417495893935505438) (lf 8486529204579442917448) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6913040483) (lf 1071967769371164680) (lf 6913040483) (lf 6913040483)) (node (lf 3375405) (lf 882806693175001126) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1155211) (lf 3424627) (lf 111056983294026) (lf 1155211)) (node (lf 12349472934) (lf 1116978477548388380) (lf 12349472934) (lf 12349472934)) (node (lf 118210990497987) (lf 1103490769752735756) (lf 118210990497987) (lf 118210990497987)) (node (lf 15906726061) (lf 6493947549655459119124) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161191059) (lf 11543863340) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 8486367063997741006900) (lf 16040583343) (lf 16040583343)) (node (lf 5436465227) (lf 1103500669249847366) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 7305649325995941199894) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043492070650799079562) (lf 12886040640) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015777091735) (lf 1026943867054456890) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769369) (lf 891802890870751240) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293449) (lf 7453232291282698944544) (lf 3293449) (lf 3293449))) (node (node (lf 1008911880453079196) (lf 1117018060974129252) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691421873) (lf 131956025983066) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876069) (lf 7969660049559096819724) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 8781559997477323096102) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548869) (lf 3473723) (lf 7453277332776530870314) (lf 548869)) (node (lf 2885984291) (lf 1117019160485757030) (lf 2885984291) (lf 2885984291)) (node (lf 106115691323553) (lf 131956428636256) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099008066820260036) (lf 828744804203675660) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 80999653353768227677749252) (lf 3424633) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 109961632350236) (lf 58827831877675) (lf 58827831877675)) (node (lf 118211393151171) (lf 1103478675661520916) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906676909) (lf 6051252713483388846100) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161240211) (lf 1116987274916986924) (lf 14161240211) (lf 14161240211)) (node (lf 11215908654132681342992) (lf 123157382692916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989323) (lf 134706147213392) (lf 6375989323) (lf 6375989323)) (node (lf 2040055) (lf 7453232285785140805654) (lf 2040055) (lf 2040055))) (node (node (lf 18143888236565) (lf 1080969472745799744) (lf 18143888236565) (lf 18143888236565)) (node (lf 100617327796375) (lf 1117018059967332410) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930377) (lf 765703198936973320) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260685) (lf 909828290536620064) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3227975) (lf 891813893100847152) (lf 1597575)) (node (lf 55528894341157) (lf 12214255640) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 9150611998930776129622) (lf 1597507) (lf 1597507)) (node (lf 135805726941383) (lf 7010501415318493364236) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647185) (lf 98965375057944) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 8634103132980131954716) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120453641) (lf 1103492969715548186) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194319) (lf 747678908312502292) (lf 16175194319) (lf 16175194319))) (node (node (lf 98966516703364) (lf 1053941278180196404) (lf 98966516703364) (lf 98966516703364)) (node (lf 12953460881) (lf 105565330604086) (lf 12953460881) (lf 12953460881)) (node (lf 101553901350691461298454544) (lf 738671705165299720) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9445854497302812229816) (lf 7305793441184017317910) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 720662262378037388) (lf 14630871130) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953526453) (lf 136352327729216) (lf 12953526453) (lf 12953526453)) (node (lf 120410617757850) (lf 855780690384781320) (lf 120410617757850) (lf 120410617757850)) (node (lf 3424537) (lf 828753601907441700) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3277151) (lf 972885284000301124) (lf 2483200005)) (node (lf 99517413499013) (lf 14362001432) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 8634112179761805312100) (lf 1613893) (lf 1613893)) (node (lf 8121098341) (lf 7010555458514021908492) (lf 8121098341) (lf 8121098341))) (node (node (lf 1695879) (lf 126452897726488) (lf 1695879) (lf 1695879)) (node (lf 130303739076749) (lf 8486403088396713525292) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490503876) (lf 1103478676869480486) (lf 13490503876) (lf 13490503876)) (node (lf 132507192107185) (lf 7453340371076686266388) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 963870386419851398) (lf 1026920779927552054) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 29140480991253) (lf 8855419040162426601526) (lf 29140480991253) (lf 29140480991253)) (node (lf 65427317907527) (lf 101165136265224) (lf 65427317907527) (lf 65427317907527)) (node (lf 2105593) (lf 6493992588950267789338) (lf 2105593) (lf 2105593))) (node (node (lf 10805829787) (lf 16644137080) (lf 10805829787) (lf 10805829787)) (node (lf 12684992669) (lf 119860189937736) (lf 12684992669) (lf 12684992669)) (node (lf 6510338081) (lf 909834881834975240) (lf 6510338081) (lf 6510338081)) (node (lf 3162407) (lf 891802891542118436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852209157) (lf 3457387) (lf 8781560010671462629438) (lf 40133852209157)) (node (lf 127005875298467) (lf 1080990361923141656) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630151028807) (lf 134703328296968) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962027) (lf 6272568606372032331796) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10805715085) (lf 981870489734168604) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 100067638165556) (lf 7449468967) (lf 7449468967)) (node (lf 8634058124478159274122) (lf 134701986332720) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023651) (lf 6051252714582900473878) (lf 2023651) (lf 2023651))) (node (node (lf 32437673631771) (lf 125351036928011) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638307581975) (lf 1080973869248479290) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270018969750) (lf 747685501624123400) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3293443) (lf 7453376403172240179226) (lf 3293443) (lf 3293443))) (node (node (lf 87046201075363972919820304) (lf 1053962168901124186) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953575583) (lf 9150620998433449492552) (lf 12953575583) (lf 12953575583)) (node (lf 7181459523) (lf 5903624713299868942348) (lf 7181459523) (lf 7181459523)) (node (lf 3211569) (lf 101166210596902) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548875) (lf 3244351) (lf 972878685991010346) (lf 548875)) (node (lf 11208532131) (lf 1117024658312331376) (lf 11208532131) (lf 11208532131)) (node (lf 106115557171361) (lf 131956697071716) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099008066820014244) (lf 6051225687487578062860) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 86321394720901) (lf 3187075) (lf 86321394720901) (lf 86321394720901)) (node (lf 90068884478223274941366282) (lf 125354795368476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7896134315035445444742) (lf 1103500665894404116) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129856929871) (lf 7010483405318030360596) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 29138736029715) (lf 864790093561856052) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702701) (lf 131953475846196) (lf 11879702701) (lf 11879702701)) (node (lf 7449862223) (lf 747674506507681800) (lf 7449862223) (lf 7449862223)) (node (lf 2023655) (lf 7453250300183650320406) (lf 2023655) (lf 2023655))) (node (node (lf 1946378261) (lf 13422878792) (lf 1946378261) (lf 1946378261)) (node (lf 7010591510958326464662) (lf 109964048269376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354006221000) (lf 891803990382395400) (lf 136354006221000) (lf 136354006221000)) (node (lf 3244303) (lf 7453367399271520305184) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3162443) (lf 7453340386469849055280) (lf 1335443)) (node (lf 11611185315) (lf 128649974464536) (lf 11611185315) (lf 11611185315)) (node (lf 5570617411) (lf 9150593986731289870426) (lf 5570617411) (lf 5570617411)) (node (lf 1108016365720846534) (lf 828753600296828940) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647215) (lf 9328607256) (lf 647215) (lf 647215)) (node (lf 1351106279510458404) (lf 9150620974244193681436) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933703852101) (lf 1103478676466827296) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411994799) (lf 7305676346494193844244) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 47830836387863) (lf 1116991672963498036) (lf 47830836387863) (lf 47830836387863)) (node (lf 8855301943827497320592) (lf 119858981978166) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839151171) (lf 855765297221763080) (lf 5839151171) (lf 5839151171)) (node (lf 2105533) (lf 891795195900248086) (lf 2105533) (lf 2105533))) (node (node (lf 846764701413179532) (lf 15301927012) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1116998273120780468) (lf 8412724209487914467392) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 794653) (lf 96763331870728) (lf 794653) (lf 794653)) (node (lf 3244315) (lf 7010528450110397169700) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 108863999950918) (lf 11074183301)) (node (lf 1368103) (lf 15435874328) (lf 1368103) (lf 1368103)) (node (lf 13490495683) (lf 9150666049822886068324) (lf 13490495683) (lf 13490495683)) (node (lf 1621357445350457416) (lf 101164465651724) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 7600842271574581133446) (lf 131950724382744) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488486540) (lf 125355869110316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12175256455500754599946) (lf 134701315129382) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507124990128) (lf 891794095449096212) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 48929945346069) (lf 1080963975187660854) (lf 48929945346069) (lf 48929945346069)) (node (lf 169328347742228) (lf 8634085132875273601078) (lf 169328347742228) (lf 169328347742228)) (node (lf 103367511405016791359471638) (lf 82468740972552) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17249018097) (lf 7010510430214329516058) (lf 17249018097) (lf 17249018097))) (node (node (lf 12819095707) (lf 1026938372113596502) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244527) (lf 128656283091016) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510223393) (lf 108857020432392) (lf 6510223393) (lf 6510223393)) (node (lf 3309863) (lf 828755801064947750) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205143286557491204) (lf 3285391) (lf 972885277557784644) (lf 9740205143286557491204)) (node (lf 12416508069) (lf 94568469331996) (lf 12416508069) (lf 12416508069)) (node (lf 56630687883331) (lf 134704670638088) (lf 56630687883331) (lf 56630687883331)) (node (lf 1071986469458690218) (lf 7305586274501646270484) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1204243) (lf 1116978478555529244) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 12080070708) (lf 12819243183) (lf 12819243183)) (node (lf 15906414733) (lf 16443179088) (lf 15906414733) (lf 15906414733)) (node (lf 1859763) (lf 828750302432985110) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 131950455947322) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11437512784544503578646) (lf 15301640250) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769431) (lf 891800691847462920) (lf 66526963769431) (lf 66526963769431)) (node (lf 3514795) (lf 909811793433018394) (lf 3514795) (lf 3514795))) (node (node (lf 123708011454623) (lf 1080987064931844192) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 126458199326806) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 6493920523659648335884) (lf 15369789603) (lf 15369789603)) (node (lf 3375413) (lf 7453367402570055188518) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 7453376411968333201450) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 10469212184) (lf 11476983971) (lf 11476983971)) (node (lf 141300197695649) (lf 136354877866086) (lf 141300197695649) (lf 141300197695649)) (node (lf 7449927719) (lf 7453178237092054122508) (lf 7449927719) (lf 7449927719))) (node (node (lf 11611021453) (lf 9059893259) (lf 11611021453) (lf 11611021453)) (node (lf 129204227498147) (lf 136349911810076) (lf 129204227498147) (lf 129204227498147)) (node (lf 8486466157489704943750) (lf 1103473178237517846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13503521126143666798638) (lf 6272631656766815633428) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10182728842672787832836) (lf 12080701492) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16174686383) (lf 8486529193584326639668) (lf 16174686383) (lf 16174686383)) (node (lf 53331750412361) (lf 891789696731021320) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781943) (lf 855785094336987158) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223397525) (lf 1026930675532202056) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076653869361651826838) (lf 8855337980866691924032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087579) (lf 792726996127137800) (lf 6376087579) (lf 6376087579)) (node (lf 3195157) (lf 7969885240535582031904) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3211601) (lf 909823887121399856) (lf 1089541)) (node (lf 125905692565667) (lf 1080969471201902616) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161584323) (lf 9150666044325327929434) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720617126) (lf 747674510265991180) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302673) (lf 196619) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 8486313016404165951532) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933166948361) (lf 134700912476192) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911023) (lf 7010555462912068419604) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546408279781031942) (lf 864791188308672523) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959873587) (lf 128655075131446) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 81369229328392) (lf 14430134419) (lf 14430134419)) (node (lf 140753864851644) (lf 972859989193064470) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 4228128799) (lf 15435874315) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814629418) (lf 8634103152771341254720) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690001999) (lf 111063023042568) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178785) (lf 8781415881189735350308) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1105927) (lf 3539301) (lf 111063023206474) (lf 1105927)) (node (lf 10847144907794593103878) (lf 1026938369496236056) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495621) (lf 134700106678280) (lf 13490495621) (lf 13490495621)) (node (lf 61030076604459) (lf 891789697402585100) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473613) (lf 819740903148535836) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 136350985551916) (lf 3288719403) (lf 3288719403)) (node (lf 14698537163) (lf 1103492970789290026) (lf 14698537163) (lf 14698537163)) (node (lf 974947) (lf 7969903248337021779988) (lf 974947) (lf 974947))) (node (node (lf 18143619751945) (lf 1116992772475125814) (lf 18143619751945) (lf 18143619751945)) (node (lf 101716973625493) (lf 9150611981338590085174) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 738675003700232200) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248952513) (lf 7010528444612839030810) (lf 17248952513) (lf 17248952513))) (node (node (lf 35736342732825) (lf 1080981567642140758) (lf 35736342732825) (lf 35736342732825)) (node (lf 34638576148527) (lf 8855419050058031251528) (lf 34638576148527) (lf 34638576148527)) (node (lf 17181712544) (lf 111056043720712) (lf 17181712544) (lf 17181712544)) (node (lf 3244331) (lf 828759099599880230) (lf 3244331) (lf 3244331)))) (node (node (node (lf 221195) (lf 3482023) (lf 108857960038470) (lf 221195)) (node (lf 101166882275492) (lf 100066027552796) (lf 101166882275492) (lf 101166882275492)) (node (lf 98531217821735768226848774) (lf 1103475376589717516) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175177963) (lf 5903651739295679725588) (lf 16175177963) (lf 16175177963))) (node (node (lf 10134659219) (lf 94567328596012) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 7379562419573154644020) (lf 16040452267) (lf 16040452267)) (node (lf 129755929673868) (lf 1103490773510832196) (lf 129755929673868) (lf 129755929673868)) (node (lf 2007269) (lf 720658410059857942) (lf 2007269) (lf 2007269))) (node (node (lf 120407060603027) (lf 900825487919087680) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107957927) (lf 16643981370) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882073) (lf 765702099425329160) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211529) (lf 828753601639006240) (lf 3211529) (lf 3211529))) (node (node (lf 123708011454609) (lf 1080989263955099748) (lf 123708011454609) (lf 123708011454609)) (node (lf 1441187619047604256) (lf 125358956118106) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772442819) (lf 7305577262904345001996) (lf 15772442819) (lf 15772442819)) (node (lf 3522869) (lf 909818389563260966) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 7969903260431649685546) (lf 1335429)) (node (lf 15235113123) (lf 11543085080) (lf 15235113123) (lf 15235113123)) (node (lf 9445602264933595545760) (lf 9150593984532266614870) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029808136231) (lf 7305631306099873546252) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 6346382602072256233604) (lf 85771235328024) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1053936882281627786) (lf 8412724189696705167388) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 4899528773) (lf 1103486372377247766) (lf 4899528773) (lf 4899528773)) (node (lf 16175194347) (lf 828753600833699860) (lf 16175194347) (lf 16175194347))) (node (node (lf 85771907383428) (lf 963869285632622644) (lf 85771907383428) (lf 85771907383428)) (node (lf 16174686381) (lf 9150620987438333214772) (lf 16174686381) (lf 16174686381)) (node (lf 53331750363153) (lf 1071933684510195720) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905775325369) (lf 972878684648833046) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88521223348365) (lf 1117002668079775816) (lf 88521223348365) (lf 88521223348365)) (node (lf 136901614297269) (lf 125357211287616) (lf 136901614297269) (lf 136901614297269)) (node (lf 50033349713947) (lf 909820588183601160) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 8781559994178788212768) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3342673) (lf 891817192172601406) (lf 4630585349)) (node (lf 15369347237) (lf 981894675969933336) (lf 15369347237) (lf 15369347237)) (node (lf 15235342531) (lf 9150612004428334268512) (lf 15235342531) (lf 15235342531)) (node (lf 6913040457) (lf 7453250294686092181516) (lf 6913040457) (lf 6913040457))) (node (node (lf 1433739) (lf 119856096296984) (lf 1433739) (lf 1433739)) (node (lf 97318390243469) (lf 105564659515436) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416009) (lf 134702523777060) (lf 5436416009) (lf 5436416009)) (node (lf 7584210993) (lf 909828289731313684) (lf 7584210993) (lf 7584210993))) (node (node (lf 118209782210711) (lf 12214951990) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388643) (lf 8855401025763917086774) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 720658405899026440) (lf 52232775720983) (lf 52232775720983)) (node (lf 140753999085758) (lf 7305631313796454940698) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 6375596059) (lf 16107044875) (lf 6375596059) (lf 6375596059)) (node (lf 12953559213) (lf 9150620994035402981440) (lf 12953559213) (lf 12953559213)) (node (lf 12913153249393756454942) (lf 891817184522125320) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326241) (lf 909828290805055524) (lf 3326241) (lf 3326241)))) (node (node (node (lf 581639) (lf 3342697) (lf 891817185193279550) (lf 581639)) (node (lf 12282290339) (lf 1080987063388209176) (lf 12282290339) (lf 12282290339)) (node (lf 1630279) (lf 134701314785288) (lf 1630279) (lf 1630279)) (node (lf 1630361895557480490) (lf 5682272796012252938260) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5435957257) (lf 10469212171) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 8634103141776224976940) (lf 3154468903) (lf 3154468903)) (node (lf 15772377291) (lf 1103490772168654896) (lf 15772377291) (lf 15772377291)) (node (lf 2023669) (lf 81370169344020) (lf 2023669) (lf 2023669))) (node (node (lf 10330573015638421454868) (lf 475147) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9002857884217955877012) (lf 12885426234) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270019068102) (lf 101165404733448) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3195139) (lf 909828290133966874) (lf 3195139) (lf 3195139))) (node (node (lf 53330676293657) (lf 1026940570868416602) (lf 53330676293657) (lf 53330676293657)) (node (lf 11732417495893667069982) (lf 8855464086054305038408) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7181475939) (lf 118753162035208) (lf 7181475939) (lf 7181475939)) (node (lf 3440941) (lf 891813892429758502) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1269899) (lf 3539315) (lf 972888576495386698) (lf 1269899)) (node (lf 12349472932) (lf 105563585773596) (lf 12349472932) (lf 12349472932)) (node (lf 127007083520195) (lf 134699570298892) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175177957) (lf 7010456383720266088468) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403111059) (lf 963864887586111532) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 109963242962996) (lf 1450033) (lf 1450033)) (node (lf 5436465223) (lf 1103512763877933126) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 7453223278585886048278) (lf 8121147479) (lf 8121147479))) (node (node (lf 981871590655615114) (lf 1026926277217255488) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 135802505339063) (lf 1035951066443415610) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426767385) (lf 909817289648668680) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326217) (lf 747685504442744864) (lf 3326217) (lf 3326217))) (node (node (lf 1008911880453079184) (lf 1117018061242564708) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691421857) (lf 136354072559706) (lf 106115691421857) (lf 106115691421857)) (node (lf 6778560549) (lf 666609716973174796) (lf 6778560549) (lf 6778560549)) (node (lf 3522871) (lf 91265773994022) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p35368 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f404184f4a26744cc058520585be43fa901c82510632244418520181020bac06751f980b202c43c5888f0eea01b40029102864b0c940675135912220c42674827816244d409a478f81621e2c3c7888f11021dd441391f908e5139e04184e6a3ff018c17680cea3fb12cc29051f5837a01dc8fa51fb8d82148a8fcc00700d947de1b3910ea3eb03d41b39164a3e70a4c008816ca3e30a9c8f751e3a3c6139a8f7c039011547b68b487d6a3d7037428291d2a3cf13f402c842d23cd47a602c91e7894e11d28f2c0dd0a16186c8e951e3804e033a8f0c2df22dd1e563ca80b0a3bf02c43c5888f0eea01b28eec05902a204d28edc16d0b5a05ca8ecc3cd03c5475e44788350a4547568b48838a3a712b43b2c0590ec947462a49164a33305448cc51cf8f1602c28dbc4a70a41440e8818256912746dc058487b912621ec36e51c380b2470a8e6c3b307b5472e8b487e8a39310cc24751c781b6471602c8070a38700f403451c182a2036c16c910ea37f016489351bd80b200fc25c806aa3770fc418551b98b9a149a887c059227e21243e7825500220014887513f80b21df43d0913ea26744cc12d51b78f2220464378810a36b03d40dd807907660d9c0b6919d236744dc3d75117802e02c488b875ea36321243ed51ad837a01dc8d651af81ee45da416c815105946b61ed816d2357204c8d4c8490f651dae3b580b0a34f1e340585119876602c488c816ca14302c429390a10f15469617886caa34746341fc51a1a2d6078a8cfd1690f09467607a8132851b0ecc146519b80f20a32401c8931005466602c80db036a078c09991370f75465e43787d8a32b0a3c8c9c08723231f6c4248788a31f01f407482bf22a94636443881a8ed31da441f4a5194a204445495113a226079a8c5c86f0f21462689b87d6910f222444351878f2602c28c2c14b0695460e19a834aa2a308248a890fea1c70fcc400d0e3100146061368390a2ff43ac1a4517d83ea10828bdc335069145e6073912ca1ef02dc05e90f6a2ef01840e8837d0281458619a9160a2eb02c488b87d48fa7223c3e9517382a201a28b8c3ef061545be058913321fd45b644087caa2d71eec8b4c8810ef1455e02e9156a2cf05440f1516580b602c489a8136a2c71f9418551618692457e10d83b8a2bb2254400515b886a13e28acc0750556022a89cc7d522720c228abc03b00d11e0e4488782a1f743ec184416b8f161f4c058816b05254556025809ea2a701e402e82092286454614787c9229f22443ea5133a2661f2a8a6c05d228544be05880890ed71e2c44787808ed302c43b587948ebb1f1c3e7875d0ed21dd4415912ea2971e3c058476581621e2c3c7875d0eca1dd4413912fa25e01b28a4c881104d451e3e39142a28b1f3c424882aa287082412b5141833e07e289fc069000604ca89ec087060e44ee3c1913991221f9a898d131016144de440879ca26b1e74899c8810f1d44c63c890b502651fae3b487eaa25f001c23a512d80fa067c87b512b911e1e623b0c05b0ec144a602d803d01b60544893c06921f302c487c8774a24b21bc3d8510ba2161f1a891c1bb0265448617c8394a23f223c3e3511d91221eb2411c88f1045446e05891198f5a445e448878ca22b1edc0f25113816243e43db417f80fe05fa3b0c0f501621e2c3c6878f0eba1d843b287b70f5a1e740f2816f0b6204d2888c0f702811e7e3cf886f0f99443e0998069221b1e64885c88f0ee944264488796a203020488051078ed21f3a882c1f50bad218e4498862a2071f3c05887690f25440617a829c830701fc0c150ff841209520c1c0ff030543f618390fb81621f9487cc88f0f1543de024809ea1eb090c7d050df80fe060a3ffc7490d4a1cfa3b8c7710ffd086e86f88008433086410d86f2a1e7025427c50d9a1b22002878c33521df1c741a590eb910a1fc644987f090831be4875477390821dcc441871ca1db0f1439b50eb86720d6a874c6f50e9e1c92873c6f50e9e1c8a872c2150069438e3b98816a1c3077c1fa47f9902e1fce44a87f88edb1fcc1fa876d1035437e44a87eea1bb0ccc1a550db82620dba43ec87d0db91ea6383873e8edf1dbc3d450d9912a220a86bc6f50e45435644a8840a1a722243f94319865a0c6406750d1805e00c42fd50cf8e0a15c4098854ca19b1b8484950cb85ea0a62182c30503ba0fe2864c2f30535431e3a38724a18b020410882f505350aee10882bb0531430e04185110876139a7d0c6f9074e0ef41ac44a989523e5c2528fa0895312ec2548f94a18343046ef84a51ba11ca63a88728a18312ec2548dcea17f0c243e3888f0fc942f63a690bb877e1cda85cc06509221c5424750b7905242d6437879ea16703040638034842b084c10a86f28ac31c542b080650a221242858c0650a22123a857c35702392b86340868915c142b60e481f8a1571d4c39450a989fa1492853c357024d429628085250b8220d4421c88f1085080607b811e83fb080405b81fca1471bd43838726a143223c41a45678ace1ba42b0509f8df2090c307509d8eb21cda11cc24b047200d284dc7010afa1c7284cc6890dc6425e1e38736a12b1b8c849c3c10e6d424617b829ca11f085c14c508d8c564202845c6ff0aee1c72844cc070ade2fc2843c7010e39421638e86d90691420e19b83cd076d420610b82f304d5) (ReplayFast.packedGroup 6 0x22443bc878d0fce01b4058830b241314647fb509d81ce01f404f81fb03f21a24162909ca3e703bc00e83b300f20b6c03e82930f3a1f540c28891013e1f9c90451db80c207240a051c980ee03bc07b816d031a3aea8d4c5012075467634482ca8e4716143858722a32701743eb92210fa945ce14787d511221f9c594515581ae0a9c0c4912c968b2d141538e4ca2a303bc07b879d228f451c0c481871bf1451e710818d1d2544b603c83b305261f6c42487890f3a000c0434b2985b62ca25a2c7d511221f9c16d8f87165303841f8830695771b0c7cc480b851e1f543ed889110921f9c3c48307010e0fbc90547c7838a3dba3cec079037a0ecc405816c8f3317347fd479380f21ef43dc886f11221f643d691f28847464c148416b837a01741b3919c80e3108c3c98fed205e3d8c8098dc11e4a017416c8077208208240dd807102a205347c68ec701ce2aea038c79d01ea06ec06e820900ee0b6402e816b1d8e1e640388f8c8f33039c89682a3051e2d148324497837603743bc88810f76095e2d581e482d703d40dd80dd041201dc16c805d0076455c3ba888f0eb61e643e3816b002e04d412b84fb084e11b429e905d00ca125a3cec1bb01ba082403b82d900ba1e747c6815100e3451c14787d70faa220444887790f1a1f9c03880b116520c228a3c15101ba0b6402e9061215e419224bc05d22a2125c3ba8611111e451a092c031024945460348071007e12648e4905aa15f486428085cd0f16223c3db883503d20c0c292479d8376082403b82d900ba039c3ce814d1d8e2aee89682a320ca1eae14787d511221e3490c90608f3b03d40dd80dd041201dc16c805d0f56454c14786110fae1f543ed8881112221243bc879d0f1a1ecc8ab91c300d201c409a80b102de3b1c7e080370932119427d8185215e4174011803109211eae07380dd00ee01f415182a522f23f04763804b22ae027c3ba8185111e1eac0b747b180ee2aea3c9c4230f263f647e98d911ea23c1c03c83b3037a03d43d891da969301e403e82930522081c15191551f552d163eb87d5110222443ce878d22a204d23d8c0dd00b20ecc03c82db0f5e1ec4440886f0ef21f641498291000a0a8c5a291731ef92d1602c9179241e3a8a3e0c0f5037a037402c83b300f20b6c3e081731ff62c9644981370f422ba68d483e0912716ec44983e08f83016403c87af0f622204437879d0fb246741488151029a0a8c7be91791d451e4e211805d05ca1e4c1b38ee51e2a3c3c03b81bd0766082414987d511221e343e08f34901f01dc0c2819f02da03cc73847c1a4323cc23c9c2e500ba1e4c6b28f5d1eb23b9406e8079041207048e090ff221e3d043e5814d11023a0c3eb917905460a3a3c9c2e500ba01dc3e081bd05ca401c7878d9f19ae470406e8f83221e40340aa814d203e3ac40cf804922f21a243c9880f03fa174c39b8355024d1e4e57481fd0e9616943a08b450dce19ca211cb4908461e4c7ec8fd31b223d4471a82db00f20ecc06e82a705221f6c424878923dd1e4e1b3922d1dc9108e5a48b251692108c03b81bd0f263f647e98e3505b60ecc1538291245f1f54448880d07c11e4e0de807700ba0b943c98dab200e3c5472483b3041203d4069803905261f5c3ea888111221d8c3ce87cb0f1a005c09b825d016248ae213846d0a7a184427d91cda066204e03284968f270b9402e80770f261f061d9820905261f5c44087cb21fd1e4e7878d9f1c7e037440781bd05ca0374887814d1d62055480f900d23823e0c01c805d00ee40843c985d30e8240743839219075e1e2c1a28357111e3ecc3e08205055608a23c9d0210f260b9402e81bd00ee07f40c2881323ea2d3e280901c902716ec2d880b1169e1e2c919888f16a21e041818086901f0fbc810879381ea0b9402e81bd00ee0f7c4078813110221243ce8793026e45462dd80b096933fb48178f632026370472882d900ee082406e8039054e48ac1474b298a324182211d23108462c967a88f5d1c2e3d6402e82e500ea0a9c8a84423a46201dc0de922f037a01dc1728423200e3c541d9820901ea2aee0b9880ba32e0a4a211c2e500ba06f455d83ef165203742118e3f00720f7c407880b1102223c3bc87cb0fca01b412d864306152ba620b85a5164a0e9c1d68ae91692460c3fb881f111a1d0437d871c965306f403b8d9f1a9a0ecc8e680f5235605ca55dc5a5168a2ca49198b4706062aec33e8673059e1b9c3978740a4671a7c3a48742a46348c47a883671dc948c603b81bd245a48be7ec8fd31e0e38d416d83b301ea0a9c0b98291232f465c3d8522d80ee0b941b38f151a9a3c3c70580dd0766082401c82a7052648ae3ed88490f12022a89fd13f23532124409442385ca01740de91cd084643fa3e7d1a90f9d48a617281bd076643fc1f084238f962204407441b88461cbc20d52279fc248961b38f1a906720544195223911e1eaa910c88111221f143e587e70456095c31d8308a43f03c40a58132a43b0724067521b886611728bad17505254246040909096872d0c5a3863b1681462e02e82568b7f16fc058918b108d486607285010161485e3c880b0a42b1b0c2915213830a05b28dac05d236948463b5808a862f0c5c06751d78162475c3c5520f829a01a2906c8230ee9482e0c281f8a4130a8c1835135885a02c489a878ca40f)) (q (ReplayFast.packedGroup 6 0x42ae04090c8a11f0204865508d8dea431a394c6f50e512b863428ae08577020415d50818dea42aa304c6f70c110d7637c835c86bf1be41af4f6780c64232135c06304d50a8604082a08533020414c429b81020a6a14ec08105392d16040908e853f020414f449180ca12420a0c0610281051e0308146829301840a4409f80fa027a0a2c0610289050e03081428c0f1bdc303460f8dee183a305c6f70c15183637b860c86b71be41ad43618df20d821acc6f906b11c9637a87248e4f1bd4393417d80fe05f20bdc07f02f5060603f818089270194249449580ca1252247c065091d1f6e21d90b08f57018c8404423833e2bd2058c74b0e6d01c603880b11fda40bc2118f8d1ec606cc80980771b821f5476390650f560a947e087cb20811eae10482d900ba1eaa3eac0e101e6055c0c3803b1ecd108e80982091ec601dc81782d922223b1c2118e5101ae0a9c020818d2329108e8888ec71ec6370481781c9202633d40308141028e007457a81850846146e0df9064884700ec06e80f3041201dc16c805d08da056c831855720ba1e2c832410d8d0a1cda058c0710a3602c47ae8dab1fb2401c7248077037a0b941d9820901a60a4c3ed88490f66472481491db1f0a062490c912d1d760aa43e58fba81630b6c08680b11ea2385c7ac8f4100ea0a9c104917281630b6c03b81bd084602c46cf8e3f1f06037401c83f10312455c89e8eb105563ecc80687cb86ae013c3c6c0f702451de68d08068816301740de807705b601841d982092426454414981450fae1f543ed8881112221243bc878d0fce1e2487f80dd01622d148a191550f3a000c03487cb2441455606e8077030a45548f892219c4239740ae850b1cb6482e2ab8e54a2ab01748e18069006e00e408e83571c51450e7498df9054e2ca287fc2db1ae2455468c47cb854e44b2211c07705b63f4c6c88f7d1c6a0ecc06e818900720a9c211410d821a3d6471f8fd31b3e06f403b91111d62072416d8061028e1f2c0ad901f0aae405c8f290208f9706347e9846d1b3d1e2e28580b122061e2c3c6888f11221dd43af806d08c6005a236c0dd007603cc7b3410da222072416d806100f211b47418f511aca385c01d805d04120374153828f0fae1f543ed8881112221243bc87cb0fce1e2485290ff060e021c08683d5028200c4905446da222072416d8061037a0ecc910814105b601e41d9820905261f54448878d0fae22043e587790ec601740de803101de1e7491680dd0162450c27d86112462063401d801700da11b424c84911ca948c630884fb1bf200e400b806d08da12642488ecca45b34d40c68d18a44301e471a8ea3054e03cc0c68291232e05b2888c1c90f730184888451b80e2146c7ae8dab1fb2401c03b81bd07660164172820905261f543ed889110921e343dc87b320521e447c280db0162486475d80f701b601dc0308141028a467481d81850a1605c481985b30aae07940ae9038a43301dc079818702d91e4603081c90282007407780f714a1146e038851b1eb23f4c6cf8077037a01749108f8307e2455c75880f700920b6c03081450f220574806901f245a00f47b68fb28f2340841f880dd0f2207a42e6901c8f230b6c3de886f0f22486480e515781ba055c0c391a122ad48860e48cd71fa601840a0801d15ea0724030814101ee3ac401d818501de051c02e81bd00ee0b6c916901f02b64882916c0dd0aae405c810850b01621e2c447877500da129c80e5221807603747b3d1570f2f1ddc4488797022d2e5615887e18fea1eb643b87e08a3701c45ca80610f5a017410492211aca3d0428d8e8301ee05040a28f5f1ede03dc02483f1036e037403c82db233a06147b388910faa0a3c1528f491edb0d5c0914f678f1a1ee405881e30a1605747b385571ed94676024811d21ee0d5c1aa919c8a370fc40db80dd00ba01e416d815722ae1dd43bc888f11021e2c3dd87e9016207a48dd851b1ed54886104805d00f20b6c0de83b305261f54448878d101a48841f88f9d24323e62910c1bd05b60f72909c2db00f208241d982930faa22443c687d711021f2c3bc8763037a0174079879d030e35c406e803b0162450c00b806d09f618442138463093212447c947ad80f20b6c0308d911ea23df406e81bd07660fc48f98ea301ee050405b922111221eb43ea8293169200449095221901a0f728f9c157030e1e4c0f14b9580e22e548f950a581ba455a5cac20903920b6c0308141028e00bc00e803101de03dc5288e830f8e3d7c0e48ca715ea068c6b2803b01ba14f410480e700f20b6c030920b051e0a8c1528f49241e07fc2e28f6b172a0c0c8528f6e972b35949108f6b097e1b0c5cb8b950cee1d5436a52219aca16047b68f6b02b61b0c2ea8755146d483e20b87370d0a0e9c126520b8412017403c87d70faa220444887630ef21f2c3c6801700da450c05884630932184427d84911ecd2bd6073807d013e07e484e8689077e0b2a528c0e700fa0ecc3ce8185013e07ec0fc86890eb20efc39b86f90dc2322c3398a5115e947ce0388d911ea20ecc0de81c901ce01840a0814701de03dc75191f30076037402c81c900f20fbc0fc818502da1ebc440877900d201b40ad8ff90aae3fc42538ff6a3e700ec077801d076606f406e8059199a039c03c82db23e6081c7d5909d030a05b43d787ad1102) (ReplayFast.packedGroup 6 0x38d406b82a703960b5c03c886f1d46063402080870f0a1e048b487d3051e00246c88069029a056c7f08f071ff20df40a385571ff63fc40df850b10a121be7f08e3515ea3eac06b82a705ae01e48d78f071b22016c0dd80391fee21bc0c280870f0a1e043c4916910a21fac0368519061146e6904830895eb035c15382d70086081c14791b10f122bd23e2c7c500e246e47f051c9887210dc3794a23858e46ec33d8a23060628d28e0c1bf10a146ee340867b14d546e61b181cb199a0df42118f071d46364406e814d00761f2e034910d218d1f167f08d9101ba01c40e58ccd0f8a1f2c2118ea28f97100c07381cb079607e40ff81850f963c1c8d0c147233b0fb417e91958e9643e6388873c8f9700ec07981bb029a01a43ba8777225644240998135022a0ccc382834906da1fcc3f747c581ba0b5c01e82a5040e0a3c3eb914f22d21f143f3806d0456192418442918d0a049622a84f080e301c409282911eba401c817820905c20ecc232c36322850e5e0c69154852301c409283971eb20a4471f84652026367c3e5900c9edb43e4852451b8a36050a3e5c03901ae1f2c3e48783232a3ecc7b68088a32b00e406b87c90f060aac57ac191010d1f2e0de82d906c6095412d82051f663db457a87cb1d61454e1ab912f809e048a57ac03901ae01dc16c805d225e00e406b8af521971ddc858c78301112bd6036806915ea056c80f4f6d830a06343e38eb088cb404c1c78f0f06c601dc0de80d705b246741b180d705b206f403b80f51b3e443c0a68eb10072005c1028fb30c2221bc0c286170c36408c80b851508ca1e140444465a2d244dc0368137093214f424a401780ba09543e69107216a1df48c3813709f614f4036801709321194213848f202d1f1e07b90b0872f049410482d9052201c41b183971c2e0a9c14787d722da43221cbc20905b20e5c149828f07660a9c7284291824a01c41b1829122a511860a890c68523049403884611eb2404c6cf81bd0f8e3e0c1f890cb1d620d8c43c8f0f0092404c16c900d052209541028f6d1f650a461f882908f8f0b6406e87c70392404c0de807719ae01741b184231d6200ec8ca919d969e44ca8cac1c901ce03745a7914b230e1e548b487eb107e01b4321830b07de07fc2e2852520392d3e5a7902095eb13ec308849908ce405c2ab84948847012421147c7a02606f403b8cd706c60e3c78780f5221e05347588049033e2bd481080cb233a00c41a083990e2e1c6440990170a164742230c12505b201c41b1820908c21f1c6e08f631f1a21e43ea90c91e4a3b1c3e4914f051e0a947e0804920823db607b8f6ca2e70a4c8a7880c8f8f082416c836321921f243e6914f10220a4c1d98f4107e206dc1ef451b8e320e42230c20900f20b6402e83630f8e37047b180dd21921f24883916d229e1df414782a322f23b1c079803b214a1d7c036814d02b63c9483184610a36452a230c499084e13ec230905d0aae123a3e3c363041201e416c805d21921f248b6914f05260ecc6b280dd22ae1f1c8a551579ed614047b7515581e61e728a9d02f1eba401c8a8c2e1076608248a1c293072f1f5c8b68254871f0e3c375839695d3096c3e0d14508e90a463e6881107bd04967a88fed1fa63f641d982e1024a38d415380d7052246c43c488731b2104967a88fed037a3f4c17083b31fb201c41b1807d1b2203743e08f0700c22ba47be83f107b6450c4068ea3229e012407b8293040600441038035235a3eac0c2812506ae3f82574cf510f823c1c0e481bd07664544574819f1d452ba67a883b3037a1f0478381c915d2454607382e103f22d241f787d910220f6a574cf5101e606f417083b3030a05b457487b2a15f03948574b25838a2c928a1c1b323e51d860df8760824b0084092513d80ea4842881c05d220544ce02e9132a25b01ec8f5512985b247923aec05f0eb9448e0da91288ac315842b1479d85c21e72853c05d24510a3603c828c912b037c8fe48918a0246e2447c2db2375222628785c291030b948fa487f836a487a43ec1b523b921e60da91c090ef13fc8f4487380ea47ba438c2df22a521be02790a680db0164036406980b201a2037c05900dd01ae02c806a82db01dc0b6425580ba0952045c07501150a3e03c828e82df01dc0b7417380ee05ca23ac05f08e9021e03a808689a301ec268447380be11ca23cc05f08f111de02f847682e301dc0b8425980ba096212ec05d04b9096e02e825a826f016c09b413580b604d2099c05b0265133e03d84ce89a701ec269408980ea0222046c07501190a4e03c829289ab01ec26a429180f20a42391c6f50e4521ae444887c8ffb22243fe47a791121e9a3b1c8810ec5216e440885a8f8b22043e24851911e473a3adc88f0eb520be447886a903f223c417481d903e2072404c81f10111fde40f87f68fc7207c3f1484f90a2213a433c87710cd215643b88548ecf22543b34861912a218240ac81510e5217e40a885e90972054425483f902a20fa424c84910e12176424885c908f21bc42347bd90de1ef23afc8910ebd208644888208f8722443e146dd90fe1b723b3c8790db9005e3b380168ec71d8c00b475f8ebe005a3adc75b002d1de606d80590ef143fe1d981bd05c20f6a865c059036603740ab803b030e1de2864c05d2409431e07a805b224542c61ab804f0239))) (q (q (ReplayFast.packedGroup 6 0x46e40c281e70b9a376a6e3c071001211b40ac80e10366375c63580490412017416b807923fa461c4289107236220d412a828f06c60a8c152809f1afe06941ab91e50e6e13bc6e386c30962148a2d9c5b70b6604d48d9816ea22716cc6ed4e5ba47e3b520acc0e10366017416b80791cb602e405b8d351bae061c8f9814b02b235346ec837d028e0fb42ab83ef1b9a376c28585cd222547ce05b80b901c206cc02e82d700f247cc1f683ef03c61edc8fe8850a3e70d8c1be91ed1a9945c63f591712495396e0ea820905ae47cc72d828f05460a9469a8d7f029605640258d4d1bb2027c1be81d1028e15640d4872f0782482e91983eca3e7082416b8e5b051e0a9415181d51afe012c04f91d183521cd439783c1078a474451a830323e5474633985eb0bf209326eec6171bb9396e16b805d01c201e40d9914f234e47f46eb480b8866204a236c00904120b5c90c80dd08da202c9058e20901711b490c800900e2202c05c80dd04120b5c8e88e5b1c9a482e153828f23621e244394e5b9cb6072c06e82d7080646bc9258781249e39760e5805d00f2396470581bb07da0d8c8649107230e140472e4e5b84120b5c72d8e4d054e494c3e9828e9cb7072c06e82d70806492c3ba92531bf2396401d814d02b601b47058e5b094e0df49058146a4a71e0406e924f854e21ca8e8c0dd04120b5c92791d0a4a301a401c8e4ca49f072c06e82d70806492c3ba8069238a00e48c9524b8412447c8f8c25515770d8c1f6480b88da4864004807110162aea8e8ce4d054e00e48e8480b8396037410482d7101647c472692498396082402e8079080646bc0ff8e0b0b8a06ec72c8e5d0a02461c90b9107108e095409885c0a3e308240e5880b01ba0b5c72681cb00ba01e420191af03f2382c0c281bb01ea464c8e287752256488c428813502de16ec72e5193897e39627c9c0dd04120b5c438828f22721f5c32191ea9d9718444098e54957701c40e5846d24320024104880b1bf22aec1b190c9220e1df48528e4d029a0df47054abb8012082490c80710396202c2368abb1c99202e06e82d700f20a9c01c880a9577072c20181f9035a1cbc1e283ed075e0bf43c5c7070e7911b690c80dd0012082402e82d700f201c42368abb0f163a4c7c391af1f263bcc05c80b703763e648c983632192441c7659186a32746bc77981bb00ba0b5c03c83ed07de3b2c8c387eb0d860c2a7cdd10723e13e4e236807100f20b5c00482092432037455d878b1d26012402e91af1de606ec07a81551f363e747c9836321921f243e69107223a453c85a9187051e04dc15185bb013e06140b74f9380e23e4c0d28f99196a0374104805d05ae01e42809187229646c48b4828f054a3dcc1ab84050e6e13bc7c7803f096601b2202c4050e420eba7c9c04901ba082416b809f249a0a8c7b9828f007a464a3c5c05d01e600ec0a6815b1de63e1c7cd837d03a2051c2ab8f931f3a06fc3c54abb88da4864004807124923e1c8d78ef323da0d8c55d51bb8a7a18444094abba47a3dcc1ab8cb5249a069455d924aa32f05b48cb829295772aec8dd524d86ae46e2925d1e50e6d4926236921901ba0024104805d05ae01e474980f3214a00ec3ba87770fa64424149811702ce2144923cf991d9714047ce446da4320024038846d1d9609f2922c2150499490e036910b21913b2e07381cb01ba017416b8079080607fc0fc819f03464684765803b029a056c6518f330ba63cc479a8737037e14042778f29229612cc76cd16900d93b2e7388ed5191617140dd81551dae174c76c87370a0213bc4288ecb106a2252920c1bb234e48fe2808ed8a473145484ec433092111b60e59239247e012c6768423213a3afc0c2846ca47f48e47df923d81ba0b5c15291dca473039c0e5820905ae100c0ff81f9030a067c0d1921f144648e43ba911f04aa0d8c3a5873724771be437a83aea473039c51181f90346067c0ff80dd214a471464587371daa174c25e8ed6a43f487c152846d1d3548de3b387eea43f037410482d723ba0a3c74d87d722d2429290cc0092432487c1048d19054e44e43618dd6a45308243619138a43335c490c9228a46b0fb4388923385fa1cf2914c071001248a46db52318b8a07fa914c0e70396100c0ff8dd7245235348d0c37d234148a62e2805d05ae01e40dd8ddb0a02214441a86c30a4948862148474a43f035c0728e58a43303946eb521383a21ee2908c2fd059b145406742c9859a1cd4164513985ae44e414752098096039c16292058346027a8fec5011bb547d633d8736a3e71b5453551f18a16461a8f7c61b08ed47b6864879f218d473e17e83ec8fcf0fbc1f6400980123df407080711b221f9c71a82a7031200e404387851fc245a48e780691d4605448d78f068fcf1f9c7f051eba2d247123f3d1cf1d4646bc783815101c21f9c1528fab06ae46e40c28497238a12fc7fb449781ea05440d987752446125c0b751b98092049a3f3c15100b203840d982d700f2062c8f58005051e1f5c8a791690fce469c8dc91c4a3d706cc070815101ea47a603487750ef6488c3de825702dd47962028747075d4776103803d23a30a3c8f68068a39f03840c3815701e600ec3cbc79700d13fe633e82ce9fe3010c1038af5810e464414747c58b7604d2004c0710f8a0022437c36306fa3c1c0a690c68013) (ReplayFast.packedGroup 6 0x5660388159092e3f647ae90071c9201dc2028f85036603546d58ca70072181475d91af1d9a3c52302cca70c091d8e06a90ca88c70aa47f84405a00e08247ae807705be392467081cb080636ac06980390f2e3aec8d78f15037603d476b81552072118c0c281a10f120a8c1548fbb009e101481882df097201b43ba911f2496453405f80c5017240f2231c1cb04120b7c02e81f9017202ec81b903b249614043ba914b220601b43b186110932118c213849120651e5e0698403039601dc16f805d0c0a056c0a690391e2a0df40a3853d0aae40ec81981bf0a16485c42383ed017248c42e047898072034c57a4605831a03cc01c80d30f2d125e0ac807100120b6430280e1092e3d6470b8209054e0a3c3eb91690f123a0c8d78ee51aca00e40a880688f1303840c980410f6d125e3c484971c7e3b2c0ab81511d6246bc7874ecb807206240708873a19601a23eac335076d125e16c8209092e00e443944978faa37e48d78e0b02a248f4714835701c2382c3ea8df902a248f47148ecb030a125c8c991c49d97013c093447182a2082402e80690eea44ac88f88510eb621f48a684fb084e14f42388eca8f131e246cf4a23a2f6086c1db47898412038416c8d19054e062414791b10f120232439c0e103121ede1538af48c0b002416c81590c0a3d6470b8209054e035c14791b10f1221cc6b2460580120b6402e815900e201dc2368e3f1f06035c0e58d9f0c0a194c787837d235e051c758815b203e155c8109017037e44a2329c077037605347588e3f0072407451188510eea01b424c84b3094e405480b80510866117434284f48c0b367c01c84030396035c66b82d900d21ddc3be8783221221743028f0f06fa46bc8ed81471d6200bc00e80ef020604040c68115010e0d1415182ab075e3ecc38d870b049a1bcc2fe86030bd640543db84b90d76194a302c03900d21dd403b805d0376108e5a7885080133d440048fd282b301c40ac8fd91eba401c6d584231f0a329c30290369e530d243f8881907e53b5e03b8ecd81ea0b7c104805d00d21dd4895911f10a21d6c09a922b2299329e0ab81511d7646bc78a460581b606cc6538f15235e3aec01d81b300ee1812653c0f500ee3b3401f9031194e0b7c02e912b223e214409a914d09f613fc29e8611101640ca766c2df0412017403487752256447c428875b026a453427d84ff084e14f476b44239eba401c67082c708463c5475d814d007601dc0dd8ecc9daf18448e64ecda06e181606f82df00ba01a43ba91a910a1056603881591fa6335c6cf805d05b203743028eb108463e0c80e91af1e1e3d640dd8077144605444288ca78eea12fc8e244238396108a302d01d01ba3d6403b82d900ba18147c181b302ae42943ba885114471404810460581ba3d6403b82d900ba2d3c1638f0f037605347b642c78806039c0e591a103fd0b1616382c50e6d056651180e7236601c47c981591aca3dac3028e83235e3b940a891d08c0b034405b80b904120b5c1e58157214a1dd43bd911f0fa6492c3de8255229a0a4c1f78703066e0ee440287fd06de173c0ca81b503cd056651180e71f2646cc038860502b121c692587748c0b06cc068820900ba329c02491af10e205740a88ca31e623ccc8f98eff24520a8c92681a5080a3ca401f80d1016e02e416b84bf0d8645c4036440586ae048c01780fd01f6093430186050de61cdc1bf840490e3329c8d7923d10e23b3404a81b300ba0b5c03c90af249a3f2a766d23d1f920d5c04a91b8994f06cc06880b700ba0b5c03c8ca723a2055c0ae81511dae39c41be81470aae14f476684ff094e1e3a8e8c0d1016e02e416b84bf0d8647148b8c77522e21df27c9c46d1e8121c60d980e10412017416b8079051e21c48f287d7229e18447989169226e469c07a91c510fa13ec23384990a7a12548384ca78faa3b52511d1b300e20f2c6538f931aca474474191af1dca05440da923d1e9249340c281a51445474610482d702ae00ec852923d0eea1ddc7a4911f0fa644240258255229a0a3c14987030546458419b809f0772061440281150ffa03c41b74f93994e46cc03881591f260074024804b22ee47440ab81511ce147ce16b8079054a00f414791390fae453c8b491a70a3201b28f2c2d700f20a3c89c87d7229e45a48d385192389474691e921f030e3a6a7c9d1d1235e06cc070805d05ae01e47c981511e6212fc36191d720db140479a4f93a35e06cc070923d1f260a8c04f8185034a288c7e48eff097e125c8e24a23a35e03841ab8a23238a46f425f84c11a0241b4798907b09de21e439b83630809288e070820905ae1dd43bd911f0f7a09540f1836307de0ebc8f28a230dea1cda8e8c1b301c2075410482d700f247440ab815d02a23b5c738837d03a2051c72d85572206186c76651d19f260a8c04f818523a2487a653d1b304120b5c03883cb08da329c6b28f410396100c0ff81f90846061474191a100763b940a680f1247a42943ba87770fa644241499161022942fe16c86170d7e42fc8c551b380123d4288ac549026d40f630b861b207a48448194dc790a2445236ec8090db929ae017824c946b046411880348f6f28d41818a6a82b311b4004807102b2371c05c80b71bae03840d9820900ba0b5c03c91fd230e214488391b10f6e09541478363054a35fc1f6835707de)) (q (ReplayFast.packedGroup 6 0xbbc7f791c509f6033c0328273095a3f1208bc6050f32002408b8f631eca40a47c283d90ee93e167c28e16a053181408b80090f323d9470b82df0412119c14782a91e9209cc7af4f659ec63d940db8f4107b21dd48e180691e9200ec8c7819f1d050f6616f8209223e1f4c86483d905253d967b190291e823d7c16f82091eca40ec3ba877b223e1f4c3de90c923b20a4a81dd1c304e63d227b2c0e905be06148c78f4923ba470c1518777013e2084026844d1ec910362068736889b00f42ff84b9089940a67af841301d23d8c16f91f71dca07240b381ff033e3a0c01d80690eea447c8648363028e3f0e3888e9b8e961d0208bc6050f32002408b80e901d63a6c7288f8d03120b7c2318fc104e641027aed0cb00d53a6e7c982df04120ecc23382928f8f451c3e38e0b03123bca3e3c1851caa1f1c8148e4c9cab38a40c48f728ec340ec72641678392059a1cbce29072e3a6a235ce0b072e39c20b3c41303f1045e302879905be0824004846b037a045c728803900d21dd43bb87d30f060a4c0b38088822f06f47c982df04121d848bc8ec701e600ec03487750eee1f4c884829302ce045a235c0090f32181423582df04123d7423382930766394401c80690eea1ddc88f878321920d8c8248ec722223e34729c1890111119e16f807900ba1f5c8a7916922da469c03491c5229a13ec01f80390932119c3088e53213a39527aec0090f3218142358f5d1f86410281ec2f1065e1b2634086c90e6d3f0e7ae82df0ec23f0c7c6812905fe41547638049013e061485290af207943fe33d8672a15f0b7c10491c30eea447c3e990c9229a0a4c38183b506de42b63fc83f2a14b1de4139803d1f814156079803b030e47a27e1c07d00c20b7c03c805d039245e4763803b00d21dd442884fb019e0bc4833850f20c93d7616f820900f201741d98f5d052606143eb914f231e45a48b691a7238601a48e2914d09f600fc24c84670c223f0c84e8fc4a0930634044503b872e3afa235c2df041211ac79283b31eba0a4c0c287d722d2470c0348eff007240ea235c2df145e443c1b3904101ea11ac81ec2731f8111ae16f910f06ce082403c805d007a470c3ba912b223e21443ad8135229a13ec213853d08d61844409905ca077463c705476185460afc8ee8fc08c0b1e6400486050ec2359281cc40107d91d863b090379a9a405c6db50338312118c1398d7e8ec30b7c03c88731ae240cc6ed87610a02375a819c873031635c2818c5eb0c0d40a60c48f86a02f0744177840106fa0fb280ac6770ce31a7c3384ffd836606fc7ce4ff1836606ec7794fef85be082403c805d229645b48f84f33837e415a439c1cb080e0bbc1f6836323d918163cc82df0412002430280e901d635946e08d711a323e4c1d981891e66465a302c6051ac91e4e2098f5e8c0b1e6410480090f2618144398dc10f3a3cce79980031edb1e040444873831235c2302c2df041221cc6e083b3072e46d41498d351a9a1f5c302911090e7021416f8209030a370491683b305261f5c3ec9137102205ac66690ad1a991e4e3cc82df041201e402e88731eda3e4c6e08d7107661e4c14981e50fb2453c89291a7222605c27b6c8730f320b7c10480091b8234641d9879d236a0a4c0798d4d0fb234d40e48811033e33340fc4605a2da1812515c79d01e63afa439c0090f320b7c10488731f2631ac6e08d191ae20ecc7b6829305820b0c3ec88110e6e1d2c1ee81db14553f6682b850120a521ce439879905be082403c805d1b8234641d981bd00fa0a4c3eb914f226e469c0b584fb1a9a3e6e030921c945f06f40dd8f2490e7061400482f110e6370468c83b31eda0b0c3388a2e9f2706f40d98f8c9edb061404f8d710092061c69a4873801221cc765c0c903f121ce2098db68f3300247a88d910f3238d47b68ecb01a600e44394f85807201a2765c18503123df40758eca9edb3d447e98d910f3238d4069803900d23fb40de82e101a6016403b877510a23fdc766c5011ff533361f7841321fe0d8c888922690df1d3439f4799801203a46c880591ea201dc7e98ccd10de3df40d980db1d9a3d747f682ef0f3200f401f803b1f563fbc751918f057e13bc0d2873708123fdc19784bf0d9247147fe877505c6140c428479981b606cc034877b0f7a07943cc8ff69ebb3ccc3ba8069000600143ce4f3387660b8491187d31dae00441494ecd81b603a40c28187231e3a8c7d58049013e0a8c16082c323ba0b841718fed1ffa333439c873690df21bc7f04e49880e0bbc0749209057e0cbc3408b498e921cda437cecd1b2200245a4819f1d4600ec43787751c913c561398faa90df3d4407984131fa644ac9118ed71fda0bbc0e5886f07d93b5e1d981bd02d93b360c28b49801203a47a88fd316923fb4765c4071d77072c0fc4b499b22463c7d5803d01d20b841d98b490fae45a4724c069194f037c7fb4af58d021cda3dbc11f024e03ec1ac46a1885211ca0acc6a1019d00260ac800920511e5e0a18031091d18161b190c880130564004900c88db472422e44058bd619ca004c15900123d7a038d1d50a41002623681b301c201e400482d900ba05640388db7080a055c0ae815120aa3afc78d81d101ee05040a183630aae415c8648f9b209110160d9820905b2017482980e100f210148f24497a2d60792202d0af20ad) (q (ReplayFast.packedGroup 6 0x140c83185d30e6e41940df885109de20d444a905a90e706f408b8a5101e63b542818eda84531f1c1048115001238846b28d71045235946db8dd710e6370416f8d7f01d2394a6bfc2df1afe06cc6ee8e53a06634626eec40118d60b7c104805d00f247f48d39187229e441c14782a3013e069481e8ddd231535fe024804f1a32394c6bf48738366082402e8872845335c469a8229029640dc1ec4e5588c63bfa729c18908c53926177832e9c6b1c4c39e4e21801203ac3e382df0412017471a8d651bae388472481f9030a067c68c84631afe09cc6db4e49880e3704666c3b322e6333271ac0090f8e36dc6b284131bae03ac104805d1c4207e40c283d905de405c6a681bb1bb614047f74e218362072c6e0887390e6376a653ce5108c63f021cbc79d072e03cc2318df890e31a0419747c7822a00247a88d9100b221c47be80db02ae05447f08ea31e0e46bc7f68ffb0f8e14047fb443d887e10f437947c79efa06cc08b8011040e1f047d58185231e1f1a438cd91194e21c47f04c8b80f20b8408b8795002a2a9e416847290e33fdc6c88009022a3d4402c88711d462a9c71a841301d6322c0e581f9030a3c5401c82a9010e1e14681d169196b12fc0364c8b9fda3c540de82071d9a045a553c41301d645e40cf87c5057e07e47f68fab1ff606c47fb820710e7140408b487181d601647a880f3029a3f847838167030a3fdc7fd81bf0a021f0480b8fec8f8301e417091188f330f141ac411780f20b841d99174822b045408b8d9f0f23037c80e46dda216462a1b4c6dd076d05ae3e0918a822f045408b80df1ed6045408b80d301b60294068879900120da4710879102d6394472691af10e6382a0b5c20907660a4c3eb913722da05ac3028e0a8f2337e407987911ca2072c20382ef0076492c3ba919300dd1e4610483b30f3a0a4c0c287d7226e05ac23581670ec10da608a811701be036c068800906d21e447cc84070f891e461b48115022e037c06d8799014a3e64104917905460a3c3eb913722da43241b1911120c205ac7984369822a045c3cc800906d2037c06d8f9901be414c16388731e610da608a811701be036c7cc8115022e037c05280d10f320da400444118832104439b446584120ecc232879086d308248308ed5076603cc149879d0fae061489b816b1e62059c82941179aca04543cc800906d2045a3e2c1cb22811d8e676873686d30da468c80d51ae221cc81b436986d217866b885cb81c6375a1b4cdb7058e21cc6a641178bc2045c3cc8115014e028c0528d71041237041d982930fb2211c3eb916d06d203dc864914d06c605146ed853d0c3637342ab8dd90b9617022f0c1170f32178408a4605a1920d8c88845e1841202946e083690766119488841178f320824004811501a2045c1eccdc122aa34d21b4c2091b8235341d9816b23120a4a08bcdb7022e08a669a81871ae1045e0c281671b8235341b391ec822b1e640048115022e0f64114900c84af1a9c39e422988020bbc7ac82571d6246bc78782291c7e00e403487cb06c60d943b183ed03963e0a1b2c401030a06247c180eb1d7508a675891af1e1e03d40dd840105de01dc02e80e904e601247d98205007a470c3e587750eee1dec1b1836906ca44ac911875b0f861ef409a852f045205bc1f681cb20423e0c115c5b103c908a60c2809f054608a4115834b0bc248da12bc40105de3d643028e3f031a095a302cf5908020bbc302825784ae405c7874257807601a43bd87bd0eea488c07981bb0f9605bc1b183ed0396095c7c1460581d210040c281871d763e0a1ecc115201a04543cc811707b200222d9c18503123e0c238c0eb02cd0f6680983d91eb1119e10291c30847442c12a43d985ca06f403b805d04e63ecc8e184230ee9078e19c8358822f367c08ac7990012181408b81151ebe0bbc16f840104e63d248e181e30eea06c492541e385be01e402e91c30eea455c4284115822a06fc0d98f9d08ce078c08a81b105de0b7c20383d888cf078c08a81b105de0b7c2338ffd080e492c3ba91c5097e3f246808e4888cf06cc0d882ef05be470c3ba924b080e3e1a0f1c11503620bbc16f840124961dd48e188712389045608a846703c649443bb87831c9a3e1c01c8e5288cf04540f182ef05be101c0e583d9a4961dd492841e3a02e078c139820905be119c147847100f201741ec87750ef621443de8f731caa3bfc2d98fca88e30b7c03c803d0552382c71080f508e10f668e18069007238a20f1d01708020bbc16f81cb24960fb4139877506c6470c8f68efe822b0f6416f805d00f2322c3ba885104121f4c14782a30ef61ef488f90c906c604547c381e320aa3afa0f1c2ef00fa03a427d844d0092027c0c281e307de0cbc1f687491969113603081d1019d04566458775223e43241b182df229a08243e9828f05461dec3de87771042442402e807910a2488c89580e905de100480b832f07da09cc3a48cb51cb600ec2268185030e04547b9444d81e605bc82a8ef30f8a3e7208ac2a3013e0134340860f01e6185c2268115044e4154553869f1f3d11360c3844d1f1d32d687b81a5030a1a0439b8cb51946340c2d9c1e501ea16ca645d1c3238a21c425f905290e309cc25f8fc887b30bbc16f8407039621c48e1806907b200ec7df8e49231e067c64543d9a386072c20380e900fa) (ReplayFast.packedGroup 6 0xdfe1f881b70ef10d960e0836702650b0629985a083a703e40e3819702f505fe06c80450115059e33c8404822b05ec0bf81070b41005e152820722710026004811503a63f4c6cf80171f06055c0a8900d1d62059c78742298eea01b20b3d1af20260b947ac81b300ee017480e902101b614042e68795107e12fc2904017a01a367c3c882291b3e3d640b38e3f0072005c78791af222216cc809836305ca09cc7d9820504aa42c43e440179b3e3d6411481671c7e00e420980eb00ee017466b81bb01ea055480f82c1002e404c17781cb0ca60d940fc81ff05ce06842e990230e6e1b1c19782a3010e1e148b4806d097e407200bc2e5002d0b0610282731f65059e20980eb00ee45e40cf87c5057e059c8098fb31e1e28bc1728205007a03d400bc367002d08a66cf8eb1029a3c3c7ac9021037e407406f8b4f1d6200ec03b805d202e404c172846a83a7045400487c703a608a406d80df01a60b047cc42c78392101c0ff42c19cb2414c6808413058e3cc40a681551daa41ec8bc819f05860b040fe85d30e6d0b1e7b582df058e11948304229845217840e942299b6e1f1c16f82091aca0dfc1149111235e0d8c3b18dc0845300240e987c706fe072480b822886ff074c2e58d7106fe074c3e380091b6e028c06884131a9a375c06c8d190f8a0f621bfc3971ae2074c3e380091b6e028c6a6837f03960f6616f82091b820ecc1b383da86ff375c06c841301a208a40fc81ff05de174c1f6837f0e7a346420981a318d61cdc36382c3065d0e5e0e987c7022a00241cb8d711b6e028c06882df0412104c6a68dd71bb203d406c8d1922f21f141518dc1051e0d9c3eb8ddb226e14fc09b43979a6a35340a78dd884530344104841303f206141ec41d38f8e0454114839703a63d047b58f5f02ae3a0c0a88ee5235e3d8c0db80f71ede0b7c02e80790a0217348c39217220e211c8648363028a14f42e041d3872e08a43e3811503a60022231c09d03550ed601e806c83a70b7c104805d00f2074c17783b5016e06c40e8846302a23cc478d8e211e6a10048c38851236220d414782a3065e1aec25f889088c701e47cc92471f0e452c8b482731ee600f465a43b583a6118c16f805d00f20ed407b91af0286415c7c390530a7a06e428085cd242e211c2cb85bc876b0bbc7f8859b02a23c6c71083b48b370bbc9238f87076b10047f741d388c60b7c104805d00f23e4c0e9812901ee18148308f8d20ca057428085cd20c6461c90b91072362211c14983b5219245341b1870306de05143fd853d0aae16f482e859b0c3a21ea302c20900ba045c8a8924706c605740a286050aae1e24280850b20e11e2683e84ff20e5181683d850120fd074e23181d30c09189e31086270de518167c982df0412017403c860501ee05040a1836322a241847c6906502ba140483191870aae441c82e861b04b91d8e1d991428c0b3e4c16f820900ba01e430283b3022e388407a815106ce1ec45928f9c8c0b3e340a88f2488c70174104876308c6405c7c98605022e396c0ab92468ec73afc0ab8f868c0b3b1c0ab8f8c88c7118c77981571ce1118e0a681511d250e5e11487c7022a00241cb8f6b0c0a3a0c16f87930ec63d8c0e584628ec71e4c16f876308c7118c7af47639ede14043b181c91dc91d8e16f805d00f207041b3916e88c703ac0fc8185033e09cc70b84631e9118160a6803b1ebe3b947b58f6f0c0a405c7b146058a020b7c02e8079038a11ae681914a87b748bc1494397801204543e38229072e03ac16f820907b6101c0e581f9033e068423586048ec31b1c197460581d6101c0e581ff0e9607e40c282ef1c9a1d8c3c483ed05461c4c19786c70e7911ae1cb81cb080e0bbc16f80eb03f206140cf87d924910f6e1ed846b2082082402e81bd1fb2045a235c2df0412017403c846b03620724302906120ca14048c391b1051e0a8c8bc8e5104e60aa47e0460585be082402e83b3022e0a4c3eb916d1afe3882235c0eb05be07e40c2819f08d60b7c10483b30f3a0a4c07a87d722da1814705846304e63bfa1edc2df0412104c6669040872f03ac16f839707b60bbc20381cb03f206143b08e4d0fb300e49258f6c8ec31d84177807d089a13ec79982ef1fdd1d864078f1a87b70e5c10490410ec20e5c82080eb07b61f640648ddc8fb30e5c82083db041203ac0fc818514550f6e10482df07660a4c3ec8811037a0fbc1ed8363244a3afc0e4814101e60074528480f829a3afa1cbc0eb05be104c1cb82ef039607e40c28873202e09cc72e880f1ca921ce209839703960bbc16f82c7101e3cc4738803b24961dd465a480f839606ec0a68ed5247e3fba1cbc2df0412017440783971d8e39440c6846b84e6329a1cbc0eb07660a4c8a7887308d6059c0c28273072d21ce03c814d24823b52407c41301d621cc00e8037009a203c8308ec720b605342598f2500da07240a0877506c6447c864480f85be08241d981bd1bba0a4c06487d70fb207e48b691251afe11944074873882603ac16f820900ba21cc6ee8ec719ea05340ad8f2520c607240b381ff0346174c39b8871858621c26eec2df041201741d981bd022e0a4c27d87d70fb245b48928d7f1bba0724710d06d1e61377603e81f9019e01844074d7f86ce4322439c0eb00f2032417881f903fe068c2e2887320c23b1c67a906702b6))))) (q (q (q (ReplayFast.packedGroup 6 0x390c35f88d48f23184415580431e16365c803805b01a61784802862b20161e4446a87750c9a01b246ac50911971a64424918691570e9c1e090530826100c0fa859907de02fc041807d010200ac4558faf1f4a3bec7128fb31f5a06f41eb826b00b6035c3088d77225a3ec43158fb70d7e1e448b148ab8546006c015824d0dee0f0490790528b330a8c041807d00360204015828711560ecc7dc85991c4d22ae14382a30106006c040802b1c263d1c2ccc24d02ce253449388cb13da45ec875909a80130e9c83980290036047400484130806166445588d5123639f246ac0290036047403e83b3123637cc1538eb69157103c20184130052006c08e82a300fa020401588d5121a22ac0888c851bda3aa4155920f1d2d2356014801b023a01f4040807f117e41fc48d8ded0556397c7568e9706ce09bc74e48bf9c223b8c7a98f5706ce0aac7a5826f1e89166603e808100fe236446a83370b3222fc1dd8e111ea6201415588e5a1a645ea45fc2a30106006c040802b050e384c4768f4702ce09322ccc89f017a02cc0fd808301023f0c4728131117e0a1c1d988ed02ce166245fc083010201fc78785a51e221674474459991aa0a8c03e801b010200ac12688eb044e389c7d740098052006c1d3811d075a271c8398083010201fc45f88d911aa227c38083371242278c14383b311da059c475822722f61fbc3f9836f06da04c412788e500120b042cc88e893c7227c014801b023a020448d8e8b1cce054469449218106020403f892102ce23b41438ee31cf6052c79d492191aa0a8c00d802b00fe093447582271cf23ce40a58ee0917f00a400d83a7023a0a8c839808300fa0204015807f1c360a1c45f8e7d1e7a380c706814b1196229c0b3824d118a089c70748bf874e05a4830892102d200a400d811d1c360a1c151808300fa020401589e7117e059c088824d13c6089c74381891bd13cf615382a903263cf41398f389cfb01f403f8de5054e0aa473e82731cf141fe03e80811c7206347544fb985520a947234e1380fa01fc15482a51c25389e71382a71f714186041807f0b49386e04090611c3606240c68e8a9c37418403e80811bda061c70d49e793ce23b283ec1f503553e967d78efb06ce3e9272fd07d1cbe100c736491b91c222e4088891a9cbf397c6f181891cc141f673383b31cbd41ee38290da9e8f01f4040807f1c1e3d141538f46a0e702f40148140a0e30b24483506d8e9a1d02820c3c32081419e344905d877e01f4040905ca0cb0a1c1dd865b20c7219c403506180fa020403f8e111e76064c73d45e18a0a17824f3c16913cd19c604180810ce1417618d82cea08308ec16847718e021dc270ed0411d1e063470e505b90061fea3b8c36f0e3a1dc44464e4d8df2393282bc08300fe40ea82ac6f921d9414e03e807f03551c9e3858726a0931a7c3685041830e06246f94e23831a388a81dc5330b5140de8de9033a21a04ca814c21d043e1bca811c07905ae461a3adc05d040a1d6a810c0f5104d407e76d84e6a03b01ec2838850a02f0b940e2914aa01b17242e04ffd839e05ea7fdc0eb1fef072c0674ff18a2a12527f7c2eb056a3f6610882989fa7072c1778fcb880e0fb27e4c413080640b27e2c3f51f83206440d87f1110e42125f2c64b0c8e2f925efc6410c8a18f45ef4f9d80c23e727dfc1cb233a07fa300c5df0c013eae52890869e931c2c7a4446588ca11ca7cfcdfd02aa378a7cec0650acd3e6628a873c8b67039c6fd437389fe129c2d9847686d70dac36c8372887f10fc39e86210921005e32b80169f2716742674f8f854e021c8c8919a9f1b18ac1354f498b063d22799c0431e653e1e8ea85229f0b00e40444f83a33e021a7bec6850c0d3dce32b86969edf020417a80ce9edb19ec3374f6b81e203d46f24f6588060fb27b1c75f0eed3d7e05c83ec904f016c4134f5980a600d27a8c74b0e793d263a890d69e8317cc79ac7170de50a3e16b8207054a0a3a799c2ab011644ec1844f31839a03fc0a44ec78a223b1a792c339078a0d6a78dc1cf05ea0fb278ad0d310353c1e04e81ae9dff0eb48404ef384760d62772c7530e6d3b6e29985a2824f03e40bd4121824e00740904ed58dea1d3c57a42bb85ee0aea766c6770e6d3b1e21d84909d7f1d3c39b4eb18cfe1b52751d0d70dce1822749c7f7069139c6377860c9cbb1c642b44e5b8e320e4a72cc75706521b3272ac3bd04860d82729c7590ba939463aa87369c9b0ef439b4e2186720d7270bc3bd06b5382e26f85a69bbb201486991829bb307d420f4dd789be16826bfc5ef006935c622a84f89a6b221438e4d038dee043267ac7570e6d0c96192834a99af17bc2f68034864b1b6438e431386260c92666c6a90d4e329e51785d6969f1aa40674b258e3a29468c683f4945f07cc0f680ce945707542eb48738f5a201a407c2fd0d711f8e3f182b08fb30cd41dd47d784220a6a3e3c07b00f2197a3e2c88710c9197e2ef865e8f63144c35c479d8e221d123c9c05d10564524883914b001a462a3c8c07b0a1221423c4c07d01ce033a3c2c73509e11d8e21984c3091d1b1e1d983e08ca7456c27346058f0620922f0c42d095a172e23a85b3a41a01b22cdd12b0f01165e01f80dd097201b2235c5f10cd91196906806a880b03fc8ed43db839a03fc0bd43d98d1213da1cbc10502f5) (ReplayFast.packedGroup 6 0x54424b806899eb394467a50a5895a10540329085897e41a269bc84b0f45105683c91290932009c0118019210a45c485284ad1a6d103620a840ca2e3129485247698ed21492852c065214a41e48948499004e008c00c9085a1da117484281230e420d5c2c7916b0c1145be1439082a2d7019403086ed0dce15a283cd16b20f212b46dc5079a2d6129c83c516b80ca36d48b1c4bf2095456e37f871ca2af037416c8851104e1dd40018068a27712e4260906aa25344a4256913aa2ab1a2419751518412440a8a6d0ed0e6d450e16f914ca2830fec1f6513b80ca42ba89cc1c123ed44a603290c0a23305ec6b150dba1b63742889c3ed1b7d442601380190dee117287bc02300321be409150ed804e0064342845ca10b009c00c845d0d0a4212875c49f1b65436e24f8dcaa16322143f890dca15f12fc2609074a14b34cc25f8ece841b08341058766a11b4234503509d893e372284dc5e90c114236322864b13e5421601180190246415408f4f3f85ca47da67ace1f1eae33d231bc7f1069d18ce31b86e70c65387e06180b503fd385600784788a3f0194252851f139712fc6da45cf8b9e3cfc0c68e1e8b9f064c0c38e148a3f147c25984bd094a12641cf88b50b9e164c4e545cf873e030c05a8f5703fe105c68185cea0ff053474845cf80ca009c00c859308ba41aa2c8c4df0cd9147e1cf851f0af2270a28fc065094a37440318d8f00c2352c28b851f09320e7c06180b50b2214f42e78d6f03f607fc2018dbf03820d9c17288811ac606640cb8d171a6601d40789164a0fb1a2404e84f89e8b1c3c7a25021885a133a805c1bb20412416482892d044e27f279dc0c3016a07fc7d2484d8eda460a1cfcfb71f62213445a839f0b0a263c06180b503fe008c00c84bf2016419c0a58f3b02460eac83cc065094a36d279dc065094a34ca77bc3a51e150e7e77b88b5134204c40618fb7016a07fc0118019073e24ea77bc0c31f6e02d40ff8f3b00c23bda2e5c015000a172a1cfc39f02460e947d2506780ca01842528d4aa01701942528d6ea00f19fc3035005807e01ac22488210eed3e960308fa49f9b1dd441184729f7318140444fb78ea60eb44754f2d8e1a0e8c4704f298d0e1cda4e5c06500c2129c79681511f2d26568e1877504a621424c9c06509910e7e386839f1e7123061998f289167472c184456d8ada22cc4e5857b132522ce2b88575132915b646088b30ada22ea7d8c7071f61378633d86b89aa701940308de11aa615046e9484d8e0e21347d8c74721ad3ebe6dd81531a8d3e967c78fa51a5a01847d6c14b1a8d3e960308d6b1f1f3e3c0a881571cd53e3e746814d1ddd1e7e12e879f026d3d5e06180b503fe0f040fd4f538756048a7a3c61b0c2e41e2783c019004a1a14344824c90a70f1c783484d8ad63c2c1d587071c0a0e947a38063122e26a449d89790ba20ccc42688530fe220741a483f904463d2e17f82789e8f1c1c7028f3a9e8b019403186a50c6d3cf672188b49e7722d44d481df12f139c673883589e73018c030833907293c4603280631e1f17a431a4f0b8e0e423277dc06300c20f8c1c74ee38ef620a42538473000e01aa3aec75d23151fe63fc83f49dc31bb437882209db30b9c8c54eb78a423b6441c4eada166124274ec51509213a4e2f8867484af1d2412b4e7d8d5a17c431747b38e261cfa0b6c3b3054e1ecc0b68003002239f23d9c7b3224a46c43c3828d000a021a743c59d02e539f616b8f8e9cf3016c0e191869783110c3794b6385be0972369c2ed056e085c14d46cf8d9e1cb43694b3f8206156c0a44127833a049a595c1c1026d253e5ba8b2b232a3f0c1e5874b0dfa1bfc38086d90dae2cfc76d81650772201c40188671032253c515ca2b07e92cfe17e874b17fa16b44e089bd182a2a5435a8ca696571bfc5f8498982ca13342d246538ca613d24a7c94f167e384c5d5494f9f86465417e89891c260f9c5ac8953129e1ad40678ac383ee175a4c4cfc3232a0bf43458987177a262459586b50d560fac0678bc116c6196432d84cd050e2b0c04b868909e9397e5848a8f02222932721c8dd0222245a71fc061028600a40674e398d4a38b6387873c9c4f1c643794e258eb242ea709c71307c641b2708c5330b423b1c2b44e0f8e6a1cb48be4e0d83963dba702c3ad11c10aee2f58167057619b2701c4df09ed32162f4860693db1a342f1865888b30f1c344809d059d114622884590069279e6c48fdd09423f7a4f1cfcf1fc2195c7f449ab8e12238242bce9310ad269e8698348929b08ec1b046dd8dba01b23ffc70f0ffd24fe1e5873e924f0ef41ac492185be2142475c7070e4923863a987248e4f160c393479191d61e4447085ad20c2269a47ec08300fa19ec27a46718cee19c23c8c791135523b633f8736821b1d3408648eb810601fc2d585a5134d23a619486d491b3090c30440098012419c47e48d58d02481a45fc23f059122ae03e807f0359002600489608f230f0403e807f20f916663a6873680130eb44e3907300fa020403f83a700120f048298413080607d42cc893f117e0e9c1e090530826100c0fa8599017e020c03e8073010200ac45588d50f2223641558e0506ce38b246ccf0b06ce3f323c8c79104d5235603e808120060aac71d47918c2206f41eb87911c7e381471c8d1100b644b406e8e3d0c56)) (q (ReplayFast.packedGroup 6 0x1404806437381be0dca363c2e10d8d0b1e07582c6a1db010c8ac487f80ba21fa84ec4ad213943ae256913a85771cd415d4e87837e3a1a5f2c63d17c9430606c80889ff70bbc7fd48918d021b52146c2e10519223e071889081c303844474889838a222282fc4fd20bd3b660748ed881ab010406a50af8392050a7c6c2fb1f1939561d38e548e4f1d443934e398e9238e23d4c7470f512d161798b448097012c12650ab8c3e172a707c07700f21f623f1c3cb1c1d1f1e3e382270fc621a2437c71110dd429607392048f8b1f1438e50a18dde18d2846c5eb0cf21822842c6f1072941e6886806a9f7f100c7df5077854a2ca23aec51305ee19a435c45cb8b961d725b1c20916c53d0e38885330abd388e32386411705231e4638e231e85312e52485ad142d2f9e38c87170925291632486430c9a312a520ca450c8229025f0d0c1095a42ba5efc63b0c92191c5f34bdd97c22f7c5ee50678bea00d282fc42b099d40d6334901ea033085c8554e359c6a0fb27e4c0ff22ed3f1e33d85f709ba19b27cac33902453da6107826a9eaf0b6c07286c321413b6615b8e57809a027a712c07701ea06ec88b4e1f8ae215dc6044de183f638940fc4d93935236362b789a0913b187c76c4497818e03143408de0804f0184013889d20ce353a013c497095a009a20ac6e30dbe15a2013cd8d1c3e12648949079092e105445a814d004d1c7e2d184e6804f009c00c845d1b2617a478891710e3e163a6c9c063136a186c6c94e1f894a125a70cc7c9231533d60ca81e493df06147fe492186c63c6a463c193030e38622ecc74b0bb1227625684968a3b070c28bc5490269125e28b806522c6105428b851d092d15b60e181328a3b147406280c300ca018c2b6814d113a100c25f8ff3206a41dc16c80dd03862aec887489d8ada019403184bf1fe640d482f82d901ba44e22b6c06500c215b23bcc30307f1147644e851d0ef12276209889c914312e4842489d818a02d4340915490e309cc304477980ca42bc3bc841300ca031406180b500c2009470f81f90ba61cdc1e3829904e612fc7958fc71cae40640a682a911411de6209806510e214743bc90ae90e3031405a88708ef3030c05a8e1f03f2174c3b9c1a30e6d147624c80652212147224bc517092e019425f8f948adb12fc79544978ada125a3b0c1b50ef1125e3b08517082a01840328f2b036a03c40ab80db007612648948069092e1dd42e2912b10fa14f42c54761882a030c0328023030a061c2b6817b1ed115b625f85168a971bfc3b9854a8a3f1e0c043451d897233da28cc2e705be406a28bc065082a36d42b687611ade145c6e785c500ca01846a581b501e2052c09a91370f761e8c42580c30046038c0f28185030e358c0be85951ba614042de451780ca01846a584151b6a15b43b08d6f036a03c40a58135226e1eec6e780e30a3207940c281930a2e345a28cc5cd0a3d145e071806500c2352c0da80f1029604d43d087eb216a018c6c780b500ae006404f85171b3a231c15b851d0a3236a444e82d9242d145e071806500c2352c0da80f1029604d489b87bb00c6363c061802300f20b7c4138517211a0792463c0b50032027c151806300ca363c15b8da905b2038418440d58326035243fc07904121d7a06ac0d501111d8603280611a9603c43b08dcf1c3e01940308d4b080636fc0e080631b1e104c6d482d906ce21fc07288c722ca220403a8d630332345a463cf5700ca31a428b851913de1a0467a48978d0218223b0c0650ec237440308d4b1ba6070c44b487f80c601946c780611a96030c05a802303f2374c20984031b5236fc6e780e50a02220488c476180ca12ec6e7456d80ca373c2b684bb1ba115b60328dcf0ada10540308d4b1b6a31a443f8131029604bc6b785d31ba6140446387370d12140403180651b1e031405a8921214a0b6417282e71b523f243b08dd4a14b429403180651b1e031402b8025229645b486482991b3942960628065004a01e403d8d9d1b9a198c14d4921818a02d403280e51b521a04209832e918f018c0328d8f018a030c05a8057004a103c0fc81a3078e345c14c807501b247846ce489780ca373c6e985010ba6018c6c78c690932031406180b500ae00946c690ed0e6e103c0fc818503460f1c68b829900ea010406c80891b3a24843c0487f80ca373c2b685c50a7a018c6c780611a9636d424c80c5018602d402b80270032009444b887f0ba6374c0e1850121d61c7c6c690a508ba103c78881f9118e068c1e386431a2e0a6406c8d9d05be1da2875c06300ca363c0308d4b1b6a31a406280c3016a009446890eb0e6e103c0fc83c5078e066c1d782991ac60d8c8f68d9ca1d7193434088cc90ff01946e7856d0b8a14f46da84151ade038c43f90a580ca31a424c858f0ea245346c6487f80ca01846a581b501e2018c6c780c50186015c85281e50f7644dc43f836506c645046df50a5818601940118185211b061c88c456d893214f4032856d0b1637426c6c0651a6342746c68dc4882b429420a80651a6243ac6da4d31a14a10540328d311b8a01946c6c4b11b9d34c620a90a51b1a127c6984d8d9b1a105489484990046006409183570c360eac2c7916b0c1642348b8c06500c61c5431a509d894a427289ec2a922793636852841500ca018c6c7849f1b19429625c90a4892f) (q (ReplayFast.packedGroup 6 0x3eee15283f29f6b1c548d84fb38e5e06ba714ce291f760a9c7d94e4b81064c1a720c72f0d9938ae71590091c960aa47de4e2b9c560a941558e409c5738ac1538fb4a5c305dc9734e278a66389a93bd2e124ed4c8e17582f10cdd4c861758298a63f0a1c1db531d839a050a860c04521814c6e108829ea633073407f8140a62f073c86f5307886a00d273ad30716d934e66a88e951a72054473a4d7381e204d26a8cd731aa2055c77a4d73829605346b95313872a0e44950c1d1028546b637b93130dee4c04950476d8eda0d228d5c2e1235504661e28118a3570ecc8d64ed781e63b5c8d586c6a62b152480553138672389a988c4db09e1146e28d838ea61f3a7436752c9a5922ffa986c1750b45046611c92f902320d6a985c03b00d52186430865aa61310cc97c53078af22d92982c3952607040c37949cb894a272a980c71923614bfe30486ef06b14bf630486ef0bda17bc1af92fb823200d297cc33b067a00d297bc33f25ed0de61bc86f2a5ef0d0401a52f5947615f45e4515780ba455a2bdca550af63022979c1770b4d4bc638c853706821bca977c09d09e94bb609f8e5c81f703ec07e86f2a5d702ec06581fea5d30d041c851558bd619f48aa41178412045a973c53b0b454b9611f82d0a5c715dc5294a478afe291a96ac02925a94b8638a86308aeb2fcc52a857517a54b7e22b84f2a5bb18f43238b1c8ed31b043b452db8866124a96cc5df0cb1478e28991e298a718fc62952d782623c7a96ac01b024622aa969c74b0ba92b965728227164120de4188836a5a31c24967c7510b0e435a966c5871f614b2e3a58ccd0e794b262968bf2a58f15f452651ad81e646b2962c6c321f54b0e38a86f320cf17cc83352918bea4a423dfc83f0f7d23a634088e8a48f1d5c923485790ae1802960c231048200d295fc71704ca17cc23f8634a57b1a0427c4f418a6a3d0295dc7490d4a1b2a3c0c81f0f0134d63808d34a573077c6b9814d1de949ae354831924d6033a2ded217108e16f295bc099035d478e04191e294d7013c53552b5875a26aa959c4cd09e5439e385858521cd4a161819284a56320643bc4acb8b562b2a957c5df0cb53c568708f1506951e963f887a4a55b135c2d252ab8b562fda954c5130882139a166c06505994a9e1d58f0aa54b06a40d592a38092048a927c67f249e18222bdc57b17a54a8629a8238a53f1c3c39f529d8a6a11f4222529b8486182a94cc5350de5428e39290a30e16162a94bc3cb23d14a5635386caa50f1c549435293890a1322948c2610c6949b6108926ca51f1214907528d8e2e4a1a945c67f21354a2633f860ea50f121431a528583be0fe279ac6f70bd23cd2941c2450c1d4a062bc8c02a4ff16ac5e3527d86661c041b64b0780c609f2582cb070b562c1293cc5ab17f928f693c8a3d14aa49ee70f8bf2a4f32fac6048573179149de2478632a4eb16ac4d252738a261e2a938c5e30d1a196a210c41f04e61082580c64d160128f62be856f0af228f2829c0b3017a07fc829526f835206b407381fea4db0bac14d4b498dee19fc5a4526b83e21082934c6350c62499e28a848ea36b1a148da4a93980a16bc5494bfb980a16ac5fd478b8e8e1e2a932c303044e2302931c1410ad1498634586cc985f1c5c2fa86f295470124074809e953b2a7461785ad15452a762d585af1539497e37686e904ce18e292ec5ef046618225fac2610bea0882474c75711d12a3659785ab16612a2e54585ab0b5a2a32545cbf50b5e2a2a918c2ff246147768ee8b9aa4b72ffc2d58c08a4b32fdc2d58c00a4af014c22e4d35866621ec69a525581ce027a929c6df0dc218ba928c5491bfd493e13986d4a49b0ccc3818766a4970cac36a52498b5e30226bfc60f0c12116c6bf524786521072920c5af160d46968d286d4a47f1c5c1ca523d8bd21c5c90c5237844e48169029086a2ff0ccc8bf871ca4671d3c386523183aa0fe218bc32b062d48be38a922d890a157a386c70d074a1c92915d22715ad48a62c390e6a44f089c5e0c333069111062208bc0a44b1d3c365521f8e4a09c43664e598d16396290ec513019d0c8e19186d4a433099431a5209863e4822908c4430bf5483e38a862ea41308fc1655205866645fa8fec7110de5296e0ed81d714b545f61df917c8c6f18dc38e5141a2822a028f9c3a1071d47c61df8ee4a3db0f347d551e98e8e44624cec027133925d601389748fb3200c0b287d8a3cb00c40108122a3c305940d551dd8b562e728ecc6f50ea21cda8ebc5350069468e8d1871ca3a31d542ea51cd8e9638b28dec74d0e791f1637e87c513d946e637686e70abd46d622a8c8482fb073407f817ca29b0c6c8a651b384fa0ad413d46378c6e22128d8c5370de546a629b813d1cb9468678a83f8a33f03948eb4ebf8dea3afa8cec7550bad465e36f8736a327009406282a09dcb1bd4772518d819207fa8c4c7d9043645ea8bec31b05a545d622b84f8a16342c4843517388aa131a8b8c86b10c945ae0e380cea2c7191461c5159847e183a8aac23f0c11453611f82d2a2830764519513b804e263a89cc21705e60a82894c0b9016e0a84017817aa2331c1c3a051178ade291a884c31d05a53ade06f8eb682db0b6c0b6443f8aaa10fa51ac24114691f060de87c0822f06f408b50358a2640d2771c0df1dc5405e02e9016a01b) (ReplayFast.packedGroup 6 0x453c3c184cf233605a4046451981ca47ea276c05923bd10c641f87ec882f05bc973806a8817070c29f8d7287ff020417980ce879f1414216847281e703cc0d9816e843f0a7414c821f0cd90e7e0dd8134868f102c1ff873684b3070c88a425182ae0544734420d8bd619ba0f0c2511031031e380851922fd02864d08027131e019426480a10b1a245c45a81310e8e031c1cf8741079626a42d8870506660dbc3fd87f110060d8c2dc89a521ba031c3a387411c8625741e580c5018610bc1f68165078206b42d284ed1dc902ae06e806c81430284709893a814307844d485c712f2078405a80c303fe22d40328023003215040f080b5018607fc03280611de2150c2a38d3f1dde26a445a83cf122e105c2b8802700ae153c870881b102e1e9c106815f0226043c050806d0eea447c12a8259015611bc7b140a180c2083469f80651de2015c05280a101ba095477687c904e61d7c7738431068e1d9a2a7c3cb23d216322a0c5491ade05340918e90882f019403180611dd215247bd43cf935215c406180b50a820f3c4848e13121e07fc0ef84168a83150470989308a8326a42b880c3016a0184011801903fe048c69c441780ca01842a043cf935215c42a780c7018602d40328061079e105c0ff8d5108ce262c0ef85419dea15247cb44678dfe43c220bc0610e9a384c3a0895508061bfc6a890f0879f47a41e583cf075a0e9449a43cf866a26a406180b500c20fbc78a81ff257107864d480c3016a0e7c20b88d1114a22a42b7915b1c26221444681ff116222b43f8881d03c245ec2c6806300c2354c8008f371f4621e423383cf07e5105e06389a9018602d403085710c3a15046a98f3702a23e8c0ff841708061d0230ec39f0b1917463bd806a8b73008c00c81228a8301940308f2120b2150482740c78e0e031c2dc87111b2516e6063871126ba2762063c707018e270a2a7c06500c241342a48f1e8a631c1c4c54519844609e2063c713018d0786446881d1116213c0f085d101ca0fe2063c91712761bec063871d110a1fc45e08223111a207403185191e960fca28cc3cd12b9031e063897884a3200c217416b8b5e2372063c6fb26e626a448b870f0e261c446c9871d110a200c3a6816b0dbe1ba412885a10b464dc4266868102ca031c3a183cb085e25a4498896f0f8a25b433e867911e648dc4b2425184a20f042d585af11cd094637d870f0e261c7444187f304a20f2c39d86fb00ca16ac4a189e506663d1c1b642518e9a1c3c36f8743092e1cda0b5c91713524dcc388816b1b1a1c4c37d871d110a1fc428c936f1152235c4f482508a331bec389871d110a200c3a683c10a3214c44a085b1128514c63a686fb0e3a221440183c10a3214c42d589c88a6316c409888bc8a331c4c38786df0dd216842d1873702ca1a04063874307960f7421788ad026224c2217c33507710f764e8864113a909462be933a82d7245c9b9871102d6364c389894106661c3c4e8874d07de1bec38e8771110a220c3f887f306e2094c12883dd0c3a14621eec1c5004e226c02b85190a1610bc23988251052204442383dd0b86460c8bd8531008e1d7a28cc6e700ca018478c863d0c82273492789d482d71c4c387891713524dcc37d856f0b7216c42db89df12922794199915b0ee2220c3f9837102d6150c28c416b85ca4354013854f041a1d9c218816a93bf26a49b9856f122e1bec4ef871d11061fcc86a854f1c120ccc1b8861d8c3a34d2704c6fb0ade1c7444190d50a9e27a4309876693d31c4c19a8930818f031c06286610d71277e4d485b70b6216e49b985430a320194030874d0dce3c6431e864113be493c4f4451980ca01846a580631e0a1d3438786df0dd2031c06280570b42168c9b8868109be1ae48c984e909da3c1c78685191e4e3cac7048efd007e037c89e53738e0e270a9b8c0c300461cdc1e0817aa6df3cf486e536d8e22019403085330ad14dae37786e707294da601e8eb68eb714f42c64229807a1d6c114536789fe3ada7b1cf6300d94d962c28f9ca6c7152423247b38e921eca9b0c337079a0db29afc06522e54d7629e8d9313854d6e17b9359a0520a828a6c3bf22993b8e27f8ee28d8f06f4363535382964d4a1ecc09d07b144163ac9104a6af1d3c44850ed81ae43b2701c67b1c0544663a39118846f1a1c11b535581ee42ba4cac05d132933363a48ccc991706f4645513180b644c29a9c1b51ae54d46259803f00d54d3e3e6877b00d200148c5446582a23b8c25390b510fa004c0018464a01701dc80551a1a342460a188c3210622033a9a6c74b0bad4466383873d05fa4462779c3c31de54d2e38786b70e7d4d2633f92baa68f181c92e8450a68b0f0c39b5343867a0d6a9a0ce9b267f072c905533d83ee4cda99dc11121dd2d3e3538b4ea673135c2d0533787ce0f9406748d98bd22362602cbcf0af2301299acec31b76053478f5333809a01440d3533180fa020c27b50eb80fe020c2d350dba1d6436a997c13d0ac54cb609e8394a6570e4c1378398a6534bdc9805327879a0fca992c67f08b64a0a983c157029635122f7c6ef0dce0e4a110c5ef0466097c11052e7a23a1dda94cc6290de546c638b8634846f17bc11b8608a31b02e48c65009835e06ac07c912e9f7b0144091424b8e324a6208cc24b02310abe14382ae9f5b3e3c6b58fad1a59)))) (q (q (ReplayFast.packedGroup 6 0x504308805f010601cc03f88cf114e05b46d38dab1aba351417081bd07661414216914b115e24cc8a4813108f105b630888cf114e02f40148141016601f400d807f1226245496881ff0246069c48d8d211a4634946848d2f037605b248ac99b12b624e44bb86c3079a370a489c02d00361264486c45d213905b60c4816c914f017c0418073010201fc6ad8d9f1b36365c282842d037a0b6c8a5914908ea12946d046c58ffe1b143a38f0b07560eb405e80b30052249449589130c9224549688723074a07fc4918149123e229c48681df026234fa362c9ff141624bc3c88a0f0c9218444c68969073a1b124b4c07f12e6017c041807d00e602044ab9073079a34546e08d611a92366c282842d01ea0a1c1458475120e209411d875f008635ea362c339017e02cc1328ef3065e09f22a3c547010636dc03f8d5f1e1641844b489ea8a8f151c36288ff87460022467c07d119e344c0728d1a919f035c06c8dac90eb01f40408d1101b23682362c0bf017a0e941f64547918a1844451808300fa01cc040807f13fe282c2ef88ff0d161a945078649119e359468c8d9f0cb2376c43181bf0a1621d42a38d9105be082488180d701b21b122a3c08300fa020413782710a8e41c2467d06113d6184403e8505085a11d4412882b0f06441c4679143132e167468e8d9504de09c46c190ed1b5d265e03e807f1ab2342c13782711aae43b46ae48cf8106020403f8d5b1b46167446748ff80fa0204319826f04e20b2448388ff132e195c4e7cd111aee0aac6cb49979a3e36c41558d8491ff020c03e80811a32151c6cf48c58e1e17c477648a3918a228c47f4965876636fa47fc07f1ac6020c4b248cf8b4a27aa451cf0b0102367403e92b507560e9447f827104de233c6d482c91afa0a9445148ff8c2201fc6b180811b3a02fc05e801b0056363c10491430f92453c4cb8d7d049a0a8c47f499781023674104807f1ac601f468b80bf017a0aa447fc28d2225233e05e8029074a05046a583ab01023674059807d04e209bc6d482c91afa0a94478813111fe3d2446781ff1add23164fa8a0511aa2312467c0290036052c0918d32918b3c2c05f80bd005200ac4fd88cf132e0e94462814104d6251c6a58d8f06ce04c430b8dbf1baa273a467cf0b017e02f4014802b0c76266c1d28141119e09ac4a98d4b1b1e0d9c09886171b7e275c6eacdd50e721c8a4fdc63f0c8627ea502c9ff0c76235450749658b4a25944f549f594123ec44fa80bf017a00a4015937f13321924502923304d6252c6c78db5075a05046a5836722254dfe05e80290b0a23240a189d31a9604c44a583a51b6935fe3428d7ea6fb1cbc39a937b88aa13e4307918f11214de62f485ed0e46204c8b953779d8e13d29bac03300620d0a9b9ca7b0b5e2db29b8c5390b414dbe5ce85af14fd4d762d78a8ea6532dac2d68a7aa63b02040418166a60f0f0c11d82caa5cf133496c52dd8dea307295cc58125a5486637086df090a486258cc72b0e621b5258bd2dd162e190458c526f81e2070c09a524f81be0374671522da3fe18c2105c20504160d22912d20d079d47ee18f8890a28b081489ec2d9231540068768c7e9f73140475b4faf81b23e8e7dc83ce9157037c9a845658422153a226c44d1156159497a856b1f45159637b8564915722ac25d84c118d93e5e37b921a91571bd45e945658afe192c526444d8ad63ebc8a291fb232644f42b59145115647ec36f872b0dc6464c80085650196158c2268e428acb15947cb80cea41f190453151fb8ad61bdc7d191dfa34e18f48e5d2c71801469e601857d149d464e37b86f522fd22ae08587330df222ac48d517f9822307431d8c16a28b1b7c371922ca27b1cac39891a4a1fb1bdc87e91158c82191c60550fd8dee42ae60790598c7a3052800c72b0e62492a2b2c6df0dc6018403285649f5f1bd45f986f70e622fb4323863d17e24aec5f74fa38e5617527cbc6df0dc612042af4f4b8e2e0e627a3c335050e0eea79bc6770d3e4892793c5f10d5619ba790c2651e2b1aac2f8870f0c613c36814829a927f1a2c49f4ef5890a1aac9074eed8d5618ba773c23f0d0e1822734d3290069390e38887409c5319fc3654e19875e09da479c0dd0d8623ca704c7350355374e4a491c2954b191c5524dcd8f921e0c8764dbd8d0a183a6c9c0f901fa168a6c6c39d03c5354e39981a89aa3136c2224ae98c360b945744aa1a28a450a541c6690535286e28690aa93d3034c03649e585ee0a824efd083079a438a4eac74d266e1d024e4c9c91bed27366fe8e8503123a524e4ce9103123a024d2cfaf02ba054478f498f81ea04d24bcc3c1035525be814829892db073c08a49698b3a36f24b2cdd30b3a37324a4d1cb060d250e30d85ca926b10b42828474926300e403543b9866e0ee2128c251260e34aa487c03300620d0c8e4490980f20b5c15290fc91e70b5c18548e79542286c0ef8a8291af49bc0e481a8917b03fc98e48b38a2210ec40948b1801e0054881420d8cf20832456c50f0d3521fe43f8e1891371cd436a487981ee0512427c1d1028d205e06e88b300d91fb627e85228f4f17cc24586348c3b19ec77245c78be218c22b8c3bd0ae116e61de82430ae30e6c0f1454f80a6392a2a3c281055238a22a1c41103f115060e3817a811b10b4282805f00f606ec3ca91a71066) (ReplayFast.packedGroup 6 0x4ad40ff807d00fe069c0148f528bb71cbc8294387870e03040168009091e0a0c041807f20762a2a1c3c009090a0304041807d070e3ec21d2c2a9054e3a621c3c76309e50a0e00480c1005a271c7a4848f25a2204a039c689212d0026039800902da0e1c0398009050628244c685b913fe18ec4748a0e870f01cc141800907de05b41ce8387048609fc46a8874870f0a0c1c342c9807248344f4416d873a3c2a004c07300124a9c4b9400980e61e4400492a71319002614180bf005609ac0399073001202f405983ef07da0b249538957079a234c1d2816d0c363c8c098815113ba3e2c7e181fe874b01cc1218a04859302fc03983ef050600ac13580b314120eac13d827d04760cbc3a788ea850701cc953861100e6002403e808112e6176c4ab82830c660a141648791120e184c4c683cd0c5e282c14383a51c7518be04180811d250e9601c80d30106020480985e120210b2603e808104763bcc13882c8850b1bac377862e8507002403985db00fa020414183c304760e92141d07312ae25cc02c80bf0166020c03e808100fe1e444838613131a0f343528a0f065e0c0c7ad9003205a391c8178f13050a0a0c282842d01a600e471245db92e60e7419c82651de618cc8d8827d04f6241c34585db0be20bfc1118a0b0fbb0abc14388610fb901ce0048073138d0e9634482d085170a1c4ef4073817a00a477b8141074a3edc05f80b300360fb4422811d03f2246c041807d00e601fc1458de51d0639fc7408e7701a600e417081b7095a14142764845805201f400d807f10890e9603e8029003601fc1d28845908a048c0d348459f6e02f405981ff0ea21c3430c91e88d8b14b492645cf895a22821d2cfb7017a02cc0fc891b003600a408e808300fa01fc36285cf228e22e4422897d017e01f401581d71bce3a340698039074a1784308861b04d63a22362c01b0052047444f88450d8a236a422c0bd00523cb41d681411f1d1b1605f80bd00523bdc0a083ed05160ecc362428b8102386c745828b1ccd1b1603e8e1d1d1e39b4145c151113d05b602c808300fa01cc040807f1fa23d3c7188fed1e063fac7d4820701a600e407a84ad085a3d8a046c685240d002604680090e1a1cb49034009801221ac362931d1416241c0b68973050e211433f87490da905b6004886b0d8a241c98e8a0b12e60a1c145826f02d921164228a0900124c7450580c1017e020435c8a0f0d1a228c80d486b908a0234004931d018202fc040886b1e5a0ca418d8a0b141225cc35c8a0f120e0a1c3468da49147186c7ea486b8012023443589c690eb21ac50480bf01660cbc5078687047e190c3078455133d21ae05f80b300fa020438692330e5a1cbc972832e908b023491e8008811b002404688450f2217a405f80bd07da3b9c05f80b30ffe0cba422c08d00124c7405f807d010200ac135886b0f22184c4518273114e211445788bf055223c447b887511f122fe6be861b1ae922be6ce861b1b0d229e309808112d6252c4c28a0112020a1c1e68d9a914702fc015826b1e1628246c4861b1b6921ae0048687011a4c7406080bf017a01f4040914d1dce08fc18f86e705a21ae439783ed0e7d182e377860a8b9f173c4e448459a2e186c687408d8c260232145c07d0102273c1458d0d054a344a145c2a7055235e2046c009263a020c03e808100fe1e44422895714162634839897310d60f346b08d9b1a2a37046d38d4905120a1c14580d7011921d643583cd0c36362a422c845001121ae040807f1b3a25946b148458e8e1ea47858707263a030405f884504de3c3c75886b8908b02fc015827904d61c8e342909a8d8b01f404088be8c3302fc05e83ec8c2702fc05e879107d9167e37590a08a8f04c473145459bd217fc6fa43b18eae39321c3ca05141100262a38009114600b4040802b0d8a186430d86150c263bdc4ff89730c76283c3a486710bf6282c2a283870762361c1b180830102367c6cd85050712350c6d180f5037615242ce85c31a6e09621c3c3870e451516040807f1ab60ec614391fb120d0e1e389808301020ecc1d88c611b3e4abc432886b0a56167c37989eb070e415c6a1854513b91c8e040807f1b0e0ecc6ac46c59dee28222a3c009114600b400d85470c3628243a386c513a61c8c48689988d8b186c4a580bd010600a4040853d02921b1446481311a863534282842d154211d2362c4a5119204c46a74547817e00ac135854720e635022a3c0bf005609ac6ca807f1ab206ec0418d91085a14142a4859d0b86211441884ce82db02046cc40098c22228c38788c50a8e1ffc362816d13fe282c5078649001221fc3c889ff10ea263243fc2650c6a1bbc1c84009918a282c4ff870f0c22030405f80bd0166020403f8009131a21d41b182650c6a234c37783991c7e3f0c4f881ff03be35a46aa8d6d214e359a43ac97300be020c03e8073010201fc4ab833320e60f3468a8dc11ac235246cd8505085a03d41458475104a1d7c022804310ad00261d0800882db3c2c47f8f0b0ffe02f401483a502820d14308808300e6020403f816d04e209cc4b0887f1ab6367c6cd88751b0e35dc0de8505040a0b94881487f810601f403f88a71a2a37046b08d491b1635ec21680f505be0824021887e914f020c03f83b31ab2359469e8505085a0d9c4a389530c922ba20b6c0bd0052)) (q (ReplayFast.packedGroup 6 0x37ac02e81b1224e01dc6f281cd039e14622ddc2e71171146628c8df281c306c40708de7038e072c6848de51bfe37cc03b8df104e209bc6f78de901ba0b6c01e8dfb08c312fc66540e19a1203840d881511bc637c40e881cd04e237cc6f28dff1bde01dc2308dfb00b212fc28bc5011ead11866ff85cd1bf503862a280e107a7037468440e19a1a06c40648df104de34246f480591a161df46ff87eb0a2e37cc16d901d1bf203846f181c91bce0fc483b8b29120e37b41518e01042e2a0a070cdf10a2e37cc16d8d091a161df43f58dff22d201643e5826f1bd23434911912b08c203847008de7038e0f4c7b583070a3a0a946fb8f671bd9145e686912b0f9606c40e881cf0a2e378c7b58df708c204d47008a051f190f4e0d881c9038e072c4a38de31bca3dac6f983d3079a04d403b81730b76452a28bc1b103a2073c6f18f6b0a2e37fa686c7751a163422483c2dd120d342e2a287cb0196032406e8597238a470c6fa84c1095a37a46fe8df71ed218ac3b18e010aae11846f147cb923637a43e58544928f07240e38de3218e37923e5cd09007a0d8c06e80690eea44ac1ef8df10702378c3e580e1128e37921efc1cb03a2073c6f383df1bc533fe49c8df299a312fc06f8ccb8a0213b2574cdfd1f3e05740e48de690fb152423b446190fa072c6f3846102a2342243ecd0910fa01dc6f281c71bce0544070487d9a1237cc17481b11be209c41378def1bd237fc06e803d0a1e283c2764545943637ba230cdff0a1e073c6f280770362032c68480db0a8a21f2070ca1b01c10f7e2308de481c303847008d091be606c40648def05b62ba41b183de95d334246f983f105b6036c48d8de9007a374c15182a51bda085c7b387ab053637dc30886690bc237e2070cd0901b637cc50d8def0d7e03843f4891b22d2470c6f44aa180f237b250dc2711be10f7e06d83f1227e0f7a483c6bf061521f698a8a1b1bed151606580b70192030c68480a505c60ba416e8ded1be637bc10b8e0d03a2073c6f38de31bca3dac6ff815104da37a401e80690f961dd43be836322562174135887d0a3a184429e853f1bee37f43b18df50a8a12e4483864e943701dc80591bf0a7a14fc01f8dfd0ec637d2507c4bf1bf5282e17384fb0d31282606f84ec940b28243158a04941314f40198a01140b49446fb4a018a2a204a4ffc0eb1f35134627e842b09a127ee28a86b893eb1b0c3f649f18e36164a4f5c499097212442198df490db3804360850301ca184416a80cd0a7a12144368de300b6070412e8deb05e637b481188490d3109760e0805b06ce1e7c8a5916522da004412e479f801600343cf486d891621b24ebc6c1233d274e6f183891be518a6684862b1bee034401e84ad00da1dd43be86290fd637bc16b82a506121b0c6fd46299bf618a427f85031bee18ac700462981d6379c6fd80d1016e00f4308807918e6274c6fb83730a7a275c17082e31be63804311862913d649446f149eb871205244eec1012605275e02c912310a2378c0d981b71bca37cc1c48f3093a703ac6f380d100b201e43158e0105c621440dc8dfe939f442c03649cd82a227260a08de28fcf0b5c15287e71ba525a629e854912d110160e181bf0372378c6f284051bcd270641189391ece1eac6fb8611095a11da4d9c15d2389267e2818dfa933737c41378de8933319541504997830a05ea4c6c07905c2452a4c2c5011bfd096e885825a92fb47247ac49779be20e046f149738b6634244ab896b807a25924b4c1491bc5259606f806c92c30394361852692b7186c8c54957894e34224a9c2a50611252e1c08df0928f071c6f3493986f637c2499c05d0f2a440c419801509a924be03c9150925737b478d8de4924b005444e492389fe37ea34ac6bf0c2e0b6448f8079001a37b485f918b05ea0a8c3e8829d102a195434a491f85b2017488190fb04060824151908f1bd922e630b88b90dbb000400686dc8a33378c7cf91f688eb185425284ff123e11d48a48518923f129427f891f0a3320e428c491f800e0394252916900da342248acdef05ba03942538a1b1bd6245448dc26f1be124566f784a709fe03946f4803d00da1dfc41f8518922706c44898de723b603fc0a38de5037a37cc2018f5f1f7d244e0d981b71bca3f246f9490d913a37da436c2e90a06123c248853d0aae18446ff8dfd038a1a64806884710d9241e35e8dfa92030f1c04981ae8aff15fc6e584a720dd15fe24d84a11bbd15ee2bd92f50afe15e4525484186b22104027811e91ff1a0c18f930691f33da413f48f79f1235ac0aa8eee91e305540ad815d1cc123ae06d916691b7157437948d9a5ee396a469c5331bad233e09f87190ac523263a48e42918f3e1c03648bf8aae053464e48b985ce47e2115c1bb216a44943de8135045605ba457c8af0c2e186c67f48af99a2185466548a7809a3e5a451c4a5097e31a2450c2e31ee5171e384869d0b8d227e009847290eb49fc5e4478d80a21e32435c32904fd2186132827c908b0c0c4ef462f8d0a2362309d08721b2420a2edc07d01024102060c8c71399002646a89c10012191c32689b3018226421c3c68501610a0e3a4801a8183020c03e845509e5006e34086ca8013271c004801b005a00ac01482831d5a030440985851f610a0e1418709256a0e1c2ed8725050602cc1c3801b017a) (q (ReplayFast.packedGroup 6 0x7e46f344d387a6241a1c6c3d31bfe143c684831900ba03fc6f28077014a452c8a49187220e03841c68df70c3e2274899801506c611e429e8146871b0c6408b80cd01c216ec24c87970aae13046fe431981fe0e346f2411781fe37941c680290046038426980cf0cce379c2d983191c0227fc6f786c10a06034408b8df30c5237ac07f8de500ee1a6c48f4667863238044cf80ff1bca06cc34d83191c0200a401180e109a6033c06886291bd6017403b80a5005e199a34dc3191c0218a430b8dea8ccf461c49788491bda266434d43198052008c07084d3019e034408b8df30c5237ac02e80ff1bca01dc0818101014a00c40178c730e761bcc6ff81bf0cce37e4283901d0b3a485c8c387950fca211c88388330b8614f445682a11bda24bc864861106c61ae41f686bb07de0c641858dee915b19542f884d5140210b46fb46678cca1c7a269c6291bd62ca43338ded09f6017407f8de500ee02944568df70a2214546ff8df91c0206fc2ce86570f2a20cc26948ad8c5237ac59486671bda13ec02e80ff1bca01dc05288ad1c02144c6ff8df9037e167489a48ad89f603fc6f280a50c3e0e344974667822e37cc3338df106fa244a333c4fb0c5237ac02e80ff1bca01dc052918722961e5488391491066199c70088ad0a2237dc6fd861f124a21dc68448ad81fe37943148deb005e0a846fc84fb00ee029402e879510661954269859d1bfd134e27d84d28ccf13ec01785150a2637dc6ff8df90b3a10b457441178c5237ac02e80ff1bca01dc05280ef005e06f44568b291996449408b84fb0a2a144c3ca8df71bfe37e4419859d1d0e10b41d98b3f09a9045e6659125115a2ca407f8de5037a18a46f5807702060404052802f18e6045c30886271bee15746f682a10caa19a46ff8df90a161674499455d837a0294077803104120ecc497914302e614143e485951bf2453c27386550525045e4568b2901fe379403b80a5037a18a46f5805d006204040818a0f0f2a20cc665912501de00bc6398dff022e37e42ce8e87076637b415086670caa1bcc26a842d1bee157450041179bca1c7c02e86550cd2045c6f64a0f98e637fc28585071bee37e446dca01141e236a67fc9231bed332e59480ff1bca06f43148deb00ba01dc0529217185f37fc2808dfa915b2ca44564b3f8caa0a846f648ad9c0203fc6f28077014a06f43148deb00ba267c8c388491bfe185c05288ad0caa03fc6f281bd0c5237ac052802f054237b44cf892e8c53252c31447658a1a342425386150ec918a60818101005e31cc13586291bee18b6312862d0de518a60818101005e09ac07f8de5014a2ca41c6862896530e7c6fd4ae993321352314cc7306423424700850d0c2201dc8e9438d837e37fa052c2d5071a18a4700802f014a2ba4355826a95d3029450d8def05b633fa541c031005e3e34315866506822a0a314c62901492a0e9808a00871b02941c68e010c530b742a243df87be04da1c6c0a505aa03bc01786290a2a144c6fd8df71bfe37e4541826b06c612941c68de30a9209641efd0b7079d0e3601780a505aa2a0c1358c7302060e341c48df326b60f7a541c6b50c53029416a8023005200bc07080cf054237b416b8def0c4618a44cd462386561ae2190c623253102966f582d91bde038401482d515d234241728df300463fec6f380cf1bf60b7c6f682e71c0202bc0528031005e31cc150908f0cce0c841f6834126022a0c3558dff020628046f193631bed2ba66f582e71c020b7c6f682d5005e1ac41504a838e76199c3794a0b8a0203846398fc906fa45dc6f28147020214dc29e85570ab237dc37984a7141637e42ce83cf1052211c2e14a0ba2ee00c4070837d028e3f245058def141e380417382711bd5283e2898665203d282e16e82d71c0240d46f64947838a244c1be8df29173185c173918b0fa2205450542198bea1a2c019802f01c231cc45c8de302922cfc2468715090a086493b48b98c2222e41308dea917314641cf82030056009407082e7117201e403d8ded1bf20bac10885111bd2033c68480eb1bce462c0a8911f0eea470a45cc2e70a060e7c10191028a33070c6ff4465867e497c61743df85c237b21b2c6110c5621dc6fb42538a060ba48a5422b80f20a9487d40e19a12283c6fd89851a120f7c6f38dfb073e03846f5822b00ee00040058de5039a073c6f18df302a241e41b2422b87be379c6fd839f04a603846f581b123f237fc1728df303a2073c45c8de31bca3dac8e2877b031608aa1efcdfb073e094c0708deb0362071c0e58d091bca37cc03b82e523f10e7e06f8d0884a7342430884651bee06c40658253073e124476384331bf237d403d8a8284a703846f582e504a637cc45c894707bd0e7e3088b291bfa2ba41cf80010a312ca62328df701c237ac0d884c31bea16ec01f8e0109da01e403d80771bda37e46f288b30eba073c4644a83807e13b2232cdfb08ca378c0e48de701c613fc0e68de500ee06c40708deb00ba07446f982e510a220d46ff85cd236e3422502c49b0d4111969288dfb140a379c27f80e308ca3422502cdfb09fe03846f581c7039634246f28dff1be6037c2a48880928f44348e248b9839607446f381511bc51f2e7f78dec873f03846f58dff098247143ba91692256405c6f981d1039e378c6f2853f1ed60e7a28ccae901c2) (ReplayFast.packedGroup 6 0xd8c50d8def1be20f4c137842d1a1237a401e806d0efe134c276882d0c223852216c4ad1a110c66594831887f719a44f24319822e378c0e180a71bee152405281378c361e4c4588478826b04d42e88e01022e378c03b80a71bee0294011802901c20bc45948137019e03ac6848de71bf6054427f93151bfd04de2e88e01022e378c0dd8077014e37dc02d80a509f6144c3ca8df91bfe37ec4168136826b174470081171bc606ec03b80a71bee016c0528def07a614fc3ca882d026a144c6fc8dff1bf604de2168549094a11ca09acdef07a6045c6f181bb014a01dc02d853f0f2a212c09a8deb026e37c41b38df306c60c646ff80a71bee045c6f185490ba238040dd803101c231cc39c85c30b2a16746fc84e70cc20fb41fd8736826f029c6fb89231bde0f4c09b431987a6174470081351bd6045c6f181bb014e37dc05280ef0062033417e82f71be637b41b383b3063204dc0b985050b2a37e435984e68ba32ca40538df70a1a04d46f5861f022e378c0dd807700b602948c38795220e20b42e8889d1a12005400284790262449a2e8c0a71bee143408b8de30376029403b81351bd6187c8994135965214fc08b8de3037601dc0538df7014a04d47008d090c2a474a09ac077022e378c0dd80a500b604d429f9217216a029c6fb80ef005e0bec13583630b7709646ff453f814e33fa1c6c87d1bfd04de0538df7022e378c03b81bb01de02949289164826b029c6fb89231652184408b8de3037601dc0538df7014a474c68440a7822e378c02d80a518e604dc3088c2f014e37ac3158e01026a379403b81bb1652461c4248a1b1bde1afc34c4135820a041c31640a7822e378c28c81171bc6029c1b38df3014a04dc3088c2f071a0d8c0708df1026a40e46f74135822e378c0538df106ce37cc6848c2f026e184405280ef00620f4c29f85150b76100c6f38151269e42d409a853d091e126436e91f88b7704dc0528c2f0c22045c6f180a706ce37cc1c6836301c20fb229fc3d3185e045c6f180a706ce37cc34a8e00871b0bbc17a8def1bda0f4c49741379bf637fc1cf81171bc6070c2808d09006204dc2488499102614f408b8de3014a03bc1c68135104e42d400085d0871b00c409b84910932029c1b181171bc603847cf8151098637c46f38df5007e134c6f58367071a37cc7008403239d134e05287ab1bda01e42764137814e0d8c08b8de3014a03bc018802f019a02ec27d85110a2a09ac6ff8df91bf638046f581c300f60e7c1b38df31be204dc413838d09263efc68481511bcd0e3624c85bb1a1104de6fd839f022e378c02d84fb1bfe070c05285111bf201ec4288775014e00c429e81310a7e124c6fe84c31bea4d4468440a7822e378c02d80a501de00c405384fb0a2214546ff8df91bf638040e1807b073e1e548b2883f0a7a04dc24984990d7a1fb209bc0a71bfe045c6f184fb038637ec1cf80a50a2237e403d805b230e212428a8e010c221af434c40a79bf637fc1cf8031014e1244308848f0a6e14f408b8de3014a03bc63981c30a02459403b879f1bca37ac082862c814f045c24c8137216a1dec68480a71bd60e346f784d31f3e130c2cb8df489a70f4c8e2438d80520384639838d05da47fc4cf84d31bf5029e6848137216a1dec3d091070932029431486231bde029c1c6462389320294311806c8c5302ac311c00504a904de08b8de30a3218a46f98499022e378c05280ef0062008c0148137026614f44098d090c223e7c0a887631bce37c46fa8dfb1ff600fc1cf89851bde188c3618deb09da18ac1bd86cf12a118a624c81171bc60294077803103822cac099853d102618446848f9f0ec637d46fd8985007e0e7c1c686231bde37ac361862b09da1b3c13289508c471b74899438d822e378c02d80a501de00c431182ed05de0bac6f58df31bda070403c838d1652452a311c1171bc6029407780230052038406780d101d637ec6848de702a206d40999131216a00043bd84bf00d5157650d8dea89a713f47008df90c562a0c311438da26e45b409b91bb16c50c663d7916d04120a4e1b38254822f0294077803118e603fc08081031bca01dc08b8319071a380417882fd05ee0bec6f78df31bda37ac1e983b300ba15741498df71bfe236c6fc8e870a0e446a149c117071a380417d8deb05ee37b410480a512b6045c1c68e0105f637ac02e80ff1bca0bf46f982f71bda0ecc10482f11bde0f4c18c80cd00ee029407780310f9245b48a7911d22960a4c0b985050caa134a2aec117071a380417d8deb05ee37b410482f11bde0f4c17e8df3019a03fc6f281030202029463986110c4e37dc2ae87cf23150e3608b838d1bde0bac1768ded1bd618a43e486670c22450a333c6290f92045c1c68def05da37ac1758ded0412243408b838d1bde0bbc34580cd00621e74409462981fe379408b838d1bde0bbc6f982eb1bda0ecc1768deb04120c6406680a501de00c48a7911d052605cc32a865709a716542738df8871b199c6fb838d1bd6342402c80ff1bca045c17c8df305e637b41e98319019a02e403b80a501de00c40708263133e204c248918722961f042ab84990fd645a40c28dfd238a134c0ae83ef0c51199e1c68deb1a12016407f8de5022e0be46f982f31bda0f4c18c80b900ee029407780e10a1a461c3e087eb030a134c1f783f10c53)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12f44d94107851e04d46fb85571bfa3424260828f026a37dc6ff85571bfa34246f781491bd6005c0688107107237ec28085c90a4104d618387751bde05246f582d9051e14f430d81351bfd0c1e05280e1028237bc0a48deb051e14f41b18dff05b2342400b850b026e06e46f385b312ae0b9c3148007154e1f4209bc01701a204da0a4c0a501c2252c0a041358a16208c00b80d11a12016423b8479094e003c2d9840510a102060a48dfe802f020409a8017051f02940708142845710cc24740178102005c09ac5191bc5005e6fd8c2f045637dc00b8deb026a0f4c68485571bfa37fc25e85c9020e20e429040819bf630bc1158df700ca04d400b8deb05b234241e980a501c20e2c6f680811bea00fc25982f309da1dd403d800d223e37e412a851106c63dbc2698df281030e2c6f680811bf630bc1158df700ca04d400b8deb05b234241e9805901c210cc147914b00f637e42888f6f019e37cc17b8e01060e184443686dd09321f6a183c0171bd6185c4db428f871637b40408dfb045637dc032813501c20c1c14784911ede033c2478df305ee21b2147c3071bf630bc1158df7026a005c6f583d30a2a14447008df90d8201ec1c684930c220a3c48f8df2871b14f409a80171bd60b641e98d0900b230bc1158df70a2237e403d8795102a212c6fd85151c021b0487d82a31bfe03341c58ded18e6403434b8dfd0caa15442aa8f0c871737ec617822b1bee04d400b8deb05b234241e9805900f224bc811914b0c2221248b482f31bea10cc1838ec71d3a37e470086570d821a5a183cd09026a005c6f58dfb22d20bcc6fa822b1bee1264261810685e700fc2598964851f30bc09a80171bd60b641e980a501c21424899412d86c60294070812d139108ae6fd8135002e37ac16c8d0907a6129c27f8942822f0164428914b09da1e3c3ba916d000a47140988254802f04d417f8d09002e0bec7008dfb022e24546fb4117851e005c17d8e01026a37ec17c8df305e637b416a83d31a1212fc11582631bd23b1c08b428f802e0bec70081351bf61b0428182f31bda01e417c8df305aa02fc03183d31a1212641158de9041e11d46fb8dff1a12016405281c508c2214401b88350ab108ae03c8059007a0a94103806d0eea1df43e987eb051e466c244830707a21a3c4284117841e04d4684801705e637b417d8e01019a02fc03180a51bf2195c08b85971bea014c01a8433087237dc33a84ad0c2a098c5f14017802e37ea0a4c39f1be1005e031813505fe34240708009097e033c0a480171bee11d4700822b0a2609ac6ff8df906c60ffc4bb854907be0f3c001882d0efe0b9a0a4cd09026a0294070850d1bee18ac288848d1c0237fc6fc826502920e341c5450d8c2213ec68484bf026a1b0c1e980e108ea380428986ad1bfe37e48f3882b22921fac41c8961111e17146f381ff07de23cc1868ded05464062244c2d712a50e7e4a3838d8386378a09ac1351bdd0b9e2538964859b27346f341358aba04d400480e10c2e186c7008df704330bc416641359a1204d4030806300ca378c5948deb1bee12b46f882731bd2081401e806d0eea208c88f918b015e0e32104c03d139d04d62e18e010012038409a8deb041248040678ded16520bbc03c91431be645b44cf90171bfd04d609a85c31c02002407091ff043237dc1368de916520b9a10cc4fb014a12246fd839f006e42cc1338218873f34246fd84bf0d7a0e7c4634135826a1572173cd09095a00f427d80a501c201b43ba88231bfe11dc43e897712d104d62e18e010012342407082e7041248040678ded16520bbc8a18df30f9a447c4238775026a37dc28685ca826b34244f58d09238a01b401f81351bea3e7c21984c3092108266fd86bd117208246f68fef040a37a22e5c4ad0b95170e0048d0901c20bc46fd80cf073e14542898df71bf2479c41591070bc200f46f4826d1bd6450c3e54559806a14fe219843b1bea37e425887ec8a130d8c269c367139110b627f849b244110160dc8de6845737fc02f839f09f6083c10b8de91bda0b5c20286c3045510161ff8404802f37bc36183d30a2a14447008df9085a083c10b8de9002e37b2216c5111bf237fc28a8e0104d60ffc684838b897e0e2a1ffc1c3038a274a1c5c05900f60b7427d89d6820f0b641e980a501c245a48b691c50c52041c7cf43798bd6183218cc1430282154c2ac837884b33ff46f24135814a03840a181410a7a0d8c6ff8889214e165486f8de4822f038403183ff1bda1dd44178009019e47fc17d8def1c021afc28488a0820f0d8c0a040a79e7e37aa052c0a71bee248c6ff83191bd602941e98544814b04d46f2842d04b20d8c01783191bd60be41358c73020e0414190838b1bda01e470081171bc6070c0538df7014a1d946fd438b9e361d347164259863237ac21682f9022e378c0e180a71bee152409a8de5020e041405280ef005e31cc12c87a3105a2ca48b2807900f6003c6f68df908f2184489c826b0cd60e2c379442d965237cc21680a71bee03bc08b8de309a609643d1882d226e0c646f581c30a9204d46f2810500b602940179165131a003c6f6847905e618441358713072510b626980a71bee03bc08b8de304b21e8c41683191bd6070c2a480a504e210b46f7847307a6003c8b244d3863237ac08b8de30386029c6fb8549014a) (ReplayFast.packedGroup 6 0x56c6a3420382aa053c696416fa22e292a09bc7590782376209ac57f09663742099c2df125d04b64d288f6822f0ccc99d4107855a03b63f0834881c31be49a240af8cfa19b2054c4df21fd029e9248a96814b1cb427840818d124bba033c6ef0dce0e4201bc68d0bc61f7200bc687047e426a008c501038a2142007c2fd1fed003628080d90b3a05bc3da912510661e1c26780070111002e34484f8800b2f745f28bdf17d1000e2a48ede800300046f58a1b000a000a000cdf1000237ec68480051bce02bc0058de9007a12fc6ff85cd1d6d002e00082d904e637ba002c001002e03ac6f782db1be60b5c6f682dd1c020b646f580af020e378c68480051bee002c3ba92511381002e00b80eb1bde00146fb800105b237ac4b9899a800b000416d8df305ae37b416e8e0105b237ac49c8f66800703b400b4001985e00146f5800f020e378c00b80b91a12038400081511be2379c1bd8f648003020400780051bd600040088def020e378c00b80d11a1201648938037000600fc01e91311bea37a41b1820e8003041c6f1801701a202e468480a501c231cc03c8077015200040058ded1bca01a410b8ffd0eea423c89c912b0cfa04cc48083471575001600781071bc6342405280051bd2045c3bd87bd1be200341f784031bce06d44759123030a01dc12c400d9a1203840028de9040a005c06880b9001e045c3ba911f04aa0d8c00680671bde1f9c6f6918b020e378c0538f1b132a06ec6f2400d820e378c0028de9040a045c3ba911f04aa37c4007801701a2342402c8151025a379c42884030019045e0028de91a1200f40838de3002e0344034806d02a2379c25f85b2800b041c6f18017016a3424052811702a2379c2d981350eea0bcc6fa8005220e04dc03c807b1bda15946fc4137802e041c6f180d11cf237fa002c017020e378c684811702a2379c2d981350eea0bcc6fa8053000a20d40758def001e3e7c068918b04aa18440968131026e37dc34a86c30a7e130c74e8e00800b34241798df5002e02d405980a50406001401a82e7086637da09ac00f1a12041c6f181171be205446f38403002e034402c911f001a1464428400d80f201dc0068ded1bca248412a4117801e041c6f1801701a2342409a83ef022e1dec12e87bd1bce06d447585af03d1045e00b80d11a1201a40408001022d09762018df0826b003c0838de3014e146408bc0671bde041c6f1801701a202ec684805910a2452c89391570eea45b4002853d238a462c24c84690c2212546fb40a7820e378c00b80d11a1201e403b80a91bda3794490910e80cf003c0838de3002e034468480eb1bce06d48878df106c61004008807900ee24aa008c1071bc6005c0758de7036a37ec06880bb1a12016442891270eea000c01f91c5026a209c6fa84a71bfa14f43b18df6801f041c6f1801701a234246f981c1001e37bc0758de702a2029c2a2800f802e03446848059020e378c6f981c1001e452c8b6913710a21dd408b80bb04ba37d41478deb06ce3cfc8998629052637ec308806700220b9c5958df70a7a202a147c117020e378c6f981c11a12016400b80d1001e21443ba825d1bea0a3c01b803d1bd2083e1078017017202d40598d09014a09ac30880351c9610cc6fc912d1bed0a3e08b81071bc637cc0e08d0900b2005c068800f10a21dd405280e1224e27346f383830b650976684803f04b9003e08b8df3020e378c00b80b5014a01e403d8001001a37b46fc800f1bd208442a78df504ba1dd488f8293123637aa12ec01701a2342405280e105e601a42d982cc801f0bfc1118279002e37cc08b825d1bce16cc68480791bda003c00080d10f56184436184bf00da1dd4411882f06ca1a64700425d9a1201dc6f28001020e378c05280e102a2265c1bf4117820e378c6f981c1002e034405a8d09014a0d8c08b8deb04ba01e403d800b1bda37e410b828f1bea153c6f4838b0b66379c0a883768717029403c8ded042e01ec6fc8017016a153c6f4800b00020d8c0838de30382034405d8d0906ee3e7c1c1877522562cac29e87630b7637da1c1cd09002e034465a4377826644348e1428f84ba002c0008363020e378c0e0801701a234241478def01d637ec6f384b302a240cc035428f84ba01dc6f2800b06c6041c6f180171a120294070828f0b66379c1f8899723310a3e00b80d11a1212cc14783078efe20fc90a428f85e6342212ec1071bc6070400b80d11a12016442887751bf609741798df484bb041c6f181c11a12005c06880b5016602946398df106ee0e0c12e8de9007a12fc276425d841e25f208bc1071bc637cc0e0801701a2342479f8363020e378c6f981c1002e034405d8d091f3e05446f385b301d637bc12e828f1bea1d8c6fb84a7022e0004006842301550a3e01f82f3096613b43ba800d223e095212ecd09002e041c6f18f9f049e37cc0e080d1017202d405980a501c231cc29e8719110209741cc8de50c221bc486f828f0b42384421d849909864bdc01b8055047a13b44b78aa0851f041c72e41498b9a1702083c1070aba05244218017020e03ac6f38dfb051e14f41838df70aae37f46ff81b920190c1e0a488231bf60a3c29e8d09094e13fc8f74149820e15743ba8017020e03ac6f38dfb051e14f40688d09026a37f42ab8df71bfe13fc0dc813705ca37c45058df2826b)) (q (ReplayFast.packedGroup 6 0xf140ff806104063c941ad85d30dd6134a298c9570a623c2c4c545318a62254c4c345318a623d144c1468380c609ea070c68301c114c64ba853100ca18f48b9897e92d3178c211495b82ca168a298c98b0e9e255c298872492af25d44ad89871e8a260c4ab89690c7a25fa4b4d35f12e9256e4ba895312af262c383936507564b3c05049538c82260c387806500c6191c787897e929b1bfc3808940929719b433982f712dd03760ee91a301ba058a4a3c337066a2baa4a1c4551ef924e6111856492670fac46449318062008c4798a351b1924be61d828716f924ae03f916a924b249472780e51c89249606b80d920552036391845c8d8f46f41f645b1975a2ec42d88baa84b3092c734416f84b205ba0b8c1bd0d8e0ecc406911d02e1248e3a5934a92431bcc48fc53b0a7200d228fc51f1049246e0758407065d19be8448c1c8bf319f42fc82970cdd24561e1894c922714ec084460581ca12c44fa417f900218140bf43a580ee47021cbc3a5000106061cb8181018620bc97c490d889e4c42483c07900ea38f240ac81524060f3a480c75511f31b5427a80e911d923de3a4904891e70e7479248ed89ea395c27848eb8e263a6a31cc43d0c71236e0b281e091b30c7c3978eb08437437410d885091971c442198f99092110fe355846a83c307841fa4325864a10fc1e38a8a918f0c7c75848b98e221d0499f85d89163054c690489b8e5e226a192c3250ad61cbc2ea48ad8d5e11aa44ec5ad17351ce605f92f70e71223e117823d00691ce638c912111b10c9639783250ba9160e0e58e42864b223c2c08583087e0f1c1e18739113a0c941e58fc2864b0c945248a55145228ec0b4842f100a434c8c186450a1a193471c8a52864b075c0888325114316b45ff432587ea206440d87f1110e0c9244ecaff162219343228b0f1c722c2a39cc3c7078629c41e18583078e1604447872f14f62a5c54387110e820f2c44e88a10e721c72450ca170dfa143471c864d04b9227687886fd152238e4326894e911f10fc1e383c3077e29fc3978af9173628c45af81110e221d0419a816923060f2c8af443f878e0efc21f488994aa2a5c0888b1090fb2dd43208b7090a30f341dc443f8e5e3b6c3888741087e21f2332d24114e1110e58a85af14e510fe38c85330e661cbc87c8edb0e8221441f483eb1102168428983db088619940bd8e5d005e10fc31085fb26fa1ae2440c5331db61c441ed856290fb073c26942e185ca0b847e7486d94be28dc0ed8a1c90a314cc76d87110e8247f4423c1cf072d210e708883587b63b6a419c6eb0dca1bc49ac4181820a06021bfc24306fd0a4e1728292905f136c9b8482b8d0a35c240ac5052041204e25f896a88071b8420147618d121d82400c4ff14090e6e3a4839a8fdb43f48c947eb81a624c23f3c03913d11e9e38a87a68817053c20540f3830e03ca2cbc74b0b2d1f9633c90308fc31c4412b4183839a060a3eec75724d51f4e1e292fc8fa3017c64547cf86824c123e5c0d71e6515d60de8ed68ae715cc2ba47b58e924a523d2c687241116de3ac8ac2812302448ba457f8fb613d225bc8f904f912be02790e4837706ec4c744ab8a0e173482f883711291026108908e87fb0ff4204873689471ba4842449d838a232a09ac1350afe12ac251849d1b9104d609a85b7096e12bc6e745b7a0d212f46e24135826a41aa201c6e70dde100a276c5b709d91e861e687648f3f1c2c76d91e91f9238423cec3cb20f51e5e19381f108491e5637b88ec8f2708444f247878996202c2644765866e41ea3b0c45522b11cee37b8f288e73223440e8a2a8dbb0f341dc81871f551b062bb92d68d373f0c00791948d330bfc8d14135826a41d228dc51b02811a5e26f872d0ce61bb42d046958b4a16840e786e90e891a3e08a85a48cd7275435891bc8ccf1154803465389be168429d811f00a2012470146338eb239322b9c6330ae6291a319ca3b0aee2f12314c05108b9188e07581fe880b04c4202434d866a0d3230fcf771e0205446c4460d84ea0f8e17c826a855b0f8c156460b867246b22e8c5af14dd0de633c83788b970cdc43d45c389fe148a054c0a90dda382a033c0670c6117062b7915a8b770c9c21241b5836a07922d9c1510ec1150e07585428b2f1c3c2c8c6b50e79159622a8dbc8abb01949844559878a476221ec43d091d155600f802f023d151605c8eca8a7f00bc0198d7f08b91466028846c8a1b2a44527811116151426387874089a7482c3a044cf9a5234ac1528d2689130b9450444798a0e3e4a23bc2e709fe3f3223ac28724e1118607e91d68847196c83183b6880b04440af87a521b9100e21e849287ef1be497c86f287e30f34841880107ed00160028a4507e2192c3228c4887e329141f88c4e87ff19ec2c843f18bfa291462943df80660a6414f82f71f8d0f4e26f901487a33dd42ff8f90873f1a04728439b8d3e1cfa1c6c74923490e2e9a3925d19ae114494143238eae1a0c19141598d4605621c1c3c325f20d7a1bfc60b21e9063e7aa818f1d550dde242836584ca18ca0f1c6090e6a078a16fc68901c10b361e1823b1b190ab61de83390ae20e6c8c0841c851f1cd4329425d952a044458742599c3e49ec2be8bea84ab020c03182fb2439085e39687350839083e78e8ec1029a36e20b7c16f14a9080e99a82031cd6) (q (ReplayFast.packedGroup 6 0x2d489d8455002a031c209831b00c60064012820a80af031c00a831b00c6006401286f90dee093402b841304f5015e00c86f9018e005418d80250dee09340318057080209ea02bc0c7002a02d405083c1035e13ac37b832900c601848f98057023a04bc062897f11a104be65983671275047600c86f9018e005418d80250dee0934050818507de018c6558c5f197200f42d9405780ca018c03080571946324c6408ca118b2327c03d850501b600ec0ab81b7224e0b9464b40b580ca131c89d40a181423e740b589a90b0244ea050c0a100c60064011812f023a02d4107827a816b0284114812f002a3bec45d86ff01690286114812f002a0e844a680a1016b22a405a88a506663cf487740a1845200541d0894d018e104c00c8023025e047449d8061045a238c48e811702220282116c8dd0aee045c48b42298032008c097811d018e005418d806111a223bc4ec892d0222083c11483a1133a15944aa89050a8d08a646880c7002a018c03082031f4a15ac0ea8407071e10144aa420f818e005418d8019004a09cc1268f071f4a1bdc208412f818e0054194806500c60e9c1078e551c2e167c0978a0d12d627f2097c0c7002a0e9c1de820f06c2018c0328e170b3e04ba107c0230032047a105c24d04f50776124868725fd04be121801506520774097896f03bb18f43238a02825f0054194824313ed031e09780c682c719ec319415f8eae3ac2063c917018e005458383a11275031e89d89c300c6264c2b580c6829f4d7c89d412f802a018c1d3827c825719ec72640dd8d020ec2062c1510296315a05ac9571169028647888b1029d009e111908c802b22d489d8975004e1604390812f13a20054107856b014202d444287f10256057c0a580dd073a25041b38151018a030c03283ed0c3636fa06ec0dd123904be0af812b029625d4050856b041e04c4097846712b904be49d839d122d04ae10789750ad61c84050913b004e160405a888b0ede22143f8815f03ba04c449d839d122e04ac0898163007a0d3a095c0150a62083c4ba856b0e42028489d80270b0202d4446881d02be0774098893b073a245c1fa88850fe2082c14987cd10221f241fc82d9113226d4095812f0dfe015c3af852f0bca21ec19a83e083bb25d489d80270b02268206ed18312c502d638e915b0dfa2742013c01502be14c4390820f018602d401189a903fe077c013915301421c844ba856b0a62018c4da86fd0d31009e013861b1369009e032907f1add00560af80a10e3625d40138531018602d4032806301ba26a40ff81df1ef6359c0a68e891efe00547bc803f08521d6c23b4015818602d40ff80631ace01947bd80a10e3625d4107802700463ef42c69153068a14f47b8803d10260dcc23b87770c7a00543e1822c81bb25d40af913b0b020284390806500c603740ea81511b1e07742a4919d07b907760af80dd02a2261206ec15f03ba03742e2820f004e018c011846f0b0a26140a682291efe3a248a993691ee108a62e280631ffe3a9c0cf82291c6d26160318d948b0b25d40af913b0b0215244d0446f8b8a01940318ff31b1e3dec0a68ea1033e38cc114c0391d6d0776032806303ba13fc2808ff483bb01940318ff30a163ffa0afc06500c601841148f0502be13fc784415f80c601841148d41041e009c298815f03ba008c0ef81571cca454c77c803d00da1dfc41f80a108de3c24320852682bf02844ba856b08de1bf438e888b0ede018c03082291a8201947828027018602d4774815f03fe00ec2e293671e1108a6114846f8e4226d2114c06500c208a430d8d4a845314c411481dd041e0194030802302ae11bc01e861b1cde454c77e446f804e01b43bb87c30142083c03280610046006431e861b1cde048c1a291531dfa08141164229814225d42b586fd0e3a222c3b78027018602d4032806102be058401d861b1de207fc2e28f2b1f723cba050d13b12ea262c89d89750b8a16144ba80a1041d037689d897501ba16040b589a881bb237445a913b12ea030c05a81f9130e26a42c385310e420194031806103ae26d44e189a101ba3ba430d8ef081bb14c4845888b0ede1c844da86fd1132008c00c811f018602d40fc89750ad6083c013806500c604c4095893b073a245c79e863701ba34947448e9108de08a24c1c7110b1d1c864ba820f130626144ce8ef70e121c8406184d2930b260c4ba8985131726a42c389c2930b26144c3c975041e1714050c0a1075616324c2c98312ea16162c289c293073d143878f11135e191c4de46998d3209e24bfc8cd1187191c4614977848642320a7c06111e234fc0a78d2492eb264c89d4973879a3eec841496f8c8227ca4b5c6470c76281a4a9c3c7013a1a241694489814601aa1eac74b253d083e45a895322761264298806500c60184011801912d6245c091889904063eb479d81d50b02083c4d0908b110a22343f8881d07ea0f2c1c7893b21ba04c41ea81131e32351c78084ff091125ae78589c292a744ec785895300c204b44b7806112d604b24b7c58126da49d44d4496ba69a16324a9cf0b1386254c08581d50a6225ac4b789570e021c74445876f02be04c48f6896292df030c05a81ff12de44ea4b5c0c3016a07fc89d896b12df16047ce496b83aa14c4031806112760e3c79c83cb0df62c944abc5771341254e06180b503f2) (ReplayFast.packedGroup 6 0x17d435b92ed1e96033c09e8683011e0c1413c89ff098e3ef47d98508860b002430e84c6825304a45f68a4d02c31bfc13281df0d3104a6132864d044609cc0948a5716f2308c0ef917b0fea1fdc3f88867111a206438e83f90ef21b5c35f8ad90fa6196a094c6ff0b8218dc4428883111622343f890d50ede20741a4917b0db60cc44b38a2d1e96077c18290e1022604a48d1854d02c20c040e284ec871f193408a83651e420994004838f10c209ec1e583eb07d20bd417f8fef0446033c18e887f10e62d8243fc73915e22c3455a8a25050e23c239ccfc107e50e3e132838f0e2e4ba443f8009257e12140a180c9016e218413d8739065d21ce57d8ac1176e0a1c15788730fa923c60ef8f8086cb120c35a836491df1f3c98948e384ca4a3246ed35d180120d641a856891a314d431948cd83ee16ea461c0f9023d22ee19488908ac33b6c29982c10b264c642b3856109163b1a45ac3c708c51abe34090548d5b1ab435780ce88d71ab473e851108d522c6814829e89d30f3427448a98d3e1b2a452c287255d2266187831d019d223e17d827890eb1d0c0e58e3490df037c2f0484d8392051a421c0bb019607e240ac59d102920463a684070e81164638885908fc71f8c5ed47f987d2248a3b2c3cd03be1fe43b247e38b562f5a107c4df041d1f76429923112a51f4e140845882d70f1c0b547458d721d123e6d31911ad10f69ba843c8c731bb437886388f8715541af4015802a24aa3c4c01512411d6e00a891e84b3005412c44af802a12ba39cc015111d1c8600a87388d37005434d466b802a19aa18bc015062d0e0e00a83828a7f005429f4461802a118234ac015194d1a0e00a90668c67005496143f7802a0fda0acc01502b1187600a897c8a9f00542a7400f802a003a305c01519ad179600a89d48623005418845b3802a4cda2c2c0152679156600a8b4e871700541c54531802a1f4a228c0151c95046600a811888430054305440d802a4b2a1f8c01525f10f8600a92f687bb00543ee43d3802a4b021cdc0151afd0cb600a84508627005490042f5802a3fea156c0150f1108e600a8a2e843f0054666421b802a28d20a7c0150471033e00a80ce806b005401a4115843e1c1c70282ad022a086c0a78115043e04bc919840c855b045410f870716ca2f2c7028421171d087e5e5811517a61a041ee40c7802a1a043a4869f0ce2137c06381b70d2a0c4c36841b78d021a7c26f83d307fe087c37382f50735053e71c814e82db00541e087490d3e19dc3388ecd0dbe095c1cd9337065a1b42063c0cb018d053e3888842822b2d9410d81b7179605b408a8bc907c20ab45628bd106ce2f3c143824915fe0cd411389a710ca49c40a7424987523c2a0b6cbcb036e2d9410d8249179205b41f0428d87c22f220b6cbd1171e1d1c37a8073158a0c0c1f88bcf02da0a3457f416d8e8e1bd40398ac5050e2e3c5e8830302d90fc626f867b087e18ec5e6424997a22e3c0db874716ca086c3838e9b079628ec2988a8703ae04745e7854715fe0b7c5628303050e0fc4124454783ae04444264531836e1e2c88c8bd1171e1d1c5b289910dea01cc56283030a622f3c14389df049114c600a86b1194d14160b28eda822b418408a44e9850e108a272c37d109d125e34490bc88df0fcc14082ff08b1119e2b592d287c316bc5434115802a1c1c8f485b707ce275493985a5220a045210dc3e10e0e381410d422d87823b5210dc3e1045a2f1c5b28bcb171e108454392a715fe119c0b4821b022228ea210c6810dea1d2482a807315fe2b142108467a4662cb2210d2270fde457484182871e6e2f3a206c7070e9247a499f919c880b39d45b443e1845a1a045e58bd307bb18f495d8bcc869f1d2403986df063e254c22c8211069e0da615089e505ea1cfa1a7c749063e1a0482440e18e920382116c1b7045a2d945e5834f15fe2f1c1568ac510ea0da42d68a8686d3089c19a83c123b20d9c5e78287134e1f7c40282af0faa0bfc3f1434f978e1c1c1d483bd1c2641b459683cb055a2b1443a83370e4e18745e28bcf0a5a0d3a1b3c3c10c390d3e38285df050e0da2156c68923e108b60db87470dea2f1c5b28bd117962e3c1168aff0b5a2a1c0398ac506060a36113822904931c34596422d971e1d1c5b28bc705be2b141818ac50b5616b45e48a870ab219ec5e7828702db277c0b68b2c84530f34460420f8cf610fa105c04d2149081e38982ac836f2f445e5864717a505ae344809d05a1053e95a8bcc825f162c7d8411d89be25b42d240c789ca1a3a061c67711ed02d62c787111db64c6470840a18d5638b2032c4df0cf6375c2d290950a7605ea031c67d0e6d01860e3819703f1015e02182a9040e021c8c8828c804b005408d92fa804703dc0a1401993ba050a00ac01500320eb4785801980ae006400a80a10782018402b934d00ca44ec06380b5002a028401290f707fa132427780571c12008c061858d26da437a030c74d0841015e06380a1016a053c00a802521ee44ec19481f5032e10444c989a909d2163481d92ab24f2191c92d401980320054011802502460e9c341402580c2009402b80b5002a02841e080c7035e13bc2064061804a005406383291f4a2344466814f1185009689d80150142031c03280630826101c20c81f5004a385c2cf90551326125c437858c804b)))) (q (q (ReplayFast.packedGroup 6 0xb2e047868505950e0637f86fd17dd0b2e465872f12fa0e84047860f059614dc125871b02de1634305856512964b6c4458381117a235c0fe895d1da23a54752861b03b624745de488b811e21fc2b2853712fa0e8430486ef0596182c125888b12ff086c3f1488b8e3605bc2c681fd1a72222a4bec08f0c120b2c29b824b0e3605bc2c6860b0e2617bc45e87410e5e1d3446b856512db252c4ae8ec28597023c342808f12da0024304860f0dda3ef402880f9122e44e446582710e5e0b2c29b824b0e3605bc2c6860b011e159496d87e30b4e13ac5f08e2b15921904563496d8e2625b4396874092db1824307878d0bdd14de04780090cfe1d2412c86a712da0fac29b497591b21e924b6c74911952536004853692772b143228ad0910f2b2c56647a78e961b64389800904ae14da390c4c714021cf2337c4531ef9182e047871304ca092c30591b50659182e04785e91ef910de07d811e865b17a4787843324d109663a486ca8497096404786f700121e9c3378721048608cc4a5824b0c064bc4196424b801219bc3d3808f086e0964390824312964ae411982451276092c3428f7d07161bb42788e5d11ce1992125c6f7027a0e1401a860b04951c8604785650cde1e9c047843704b2252c1ce890503c61cd439788871b7a116c22986ed0e42253212cc259011e4ae422a8259011e0024342896d027a0e2a4b7d1a70c8215f24b6c08f04b236f4111893b07d60fa41e5843700121a147be86ed0bda397424080cf024a43cc38f816522c24dca4b5c27f06f609e24a6c7130e7a27ec72e493b8012253409e893a929b1c4c4a6932b0dde3df24a6c60f0e5a232e389874084b3023c3d387130dee00244a682590e963f0c46591a912d608cc48f861d0a6a0e1472e496ba35221fa471c37d071209ea29bc3171d6109664a6808f0f4e1bdc38d80090cde164c29b82450466180c12c83e10866238a29bc71b0b2614dc04748e39e861f8a29bc87f0a6e238a43fc68510fd25364a689638d0a023a4aec3450a1a255e32289558c822f424a6c7a7011e0024303860f0bda247c4a691951d3a46a24a6c08f0c1e181c37685ed0012247c4f888e2923b19043268b928f670fa435487b28f4f023c37b85e925e209943d386851239252e4a586411601252e5818645163925060b28f4692771a141c5465d850e3d1c4c4865c925b1d64849492b8eb61682491c4c7116613c2482c2431b1915f6603857d14a510de38c86f7001217ac33c908d0fca2414773925d123e153c21b894a8fc71f8c320864d17991f8e3f189218c8a305248fc245046600d248ec009213649741228034922f1bbc373860b01ee0e62489c8430bad241637b85eb25e123c650086ca91cf4b8486148e38e324cba0edc8e703ae076c52e488b94761914527442180121082443c87f01ee3882210c0350c16114c803414f829e17b4210487f8012183c229839a90e73b1c987832b063e23b2430c32902bd1fde86880fa8db31c4c36c47d38c7a2e823bcc75523f50d961b28bec8aef2fbc2bb8a4e8edf15ac8e84739976a19145c846db8c96458a047c08f0e261d24004828311221a9c18b86d987d61d0236bc5ab17f11a6634587b28d071d2433b88a88cdf1a043a4800912661f8418b86d48c67434497845f59166131a2e0c5af1521167e5fb85ad151d159e299930c8a9b1d5c10b86cc8a8f002406781f7233909a638b8391072609a409c8e3e89db1cd472043778866499a1a5c095019d006e3aa801a82c31d54448412980a609e2047c08f085e04a4047864b02c20ddc08a416182c2023c182c647031f301c2d78a9482c305841a5808e82c3023c3238265025212142cf88e30dda48640048c0724f23b6c0bb84c708ae18ca094c08f0c8e4164094816104ca1c5c0478647161e1be419c839d059a0e441ca88bd03a2050c00c802f01ee17c48478b75031e2b541438c188253023c3238bf102c2023c3238129129e0c1408885770c8e43c45ba4305811e191c5294161811e05841828129811e04a4217c64720b10e3e2d58c328697191c3258bd0825304a404786470b5e301a094c08f025205863238a948253384c38d808f0c8e19bc0948a53180e2fc45878ba5211622145ba87f122f6088c0b0408f981e0e3c047834b0e360fe695c8004871f193408a834b011e0dde24285811f8646e42b3838923610d2e60780931c26023c1a582650b2e1c5c004934d25a63a6c0ea82f50ad60f2c4308279073a088c1bb8a9917522de4589854714ad0dde72f86ff22b6223440e863707ea2bea1b2c5771499019e38b82ef05e2019a1a5c08f1c260d2c6128bb90e263a6c1e5836514c50d2e1a586411842023c3208bb50e263a6c1e58a6106cb4d3484581d514a10d2e047830580121d2c2cb87f90d29023e0478c00843705dc48941298e2e0f1419c800911e624c41ce8d8d04ca086c1c883950f4e4a82047cc0f11ba023c1e286410c9a00244798d8d0436302c95f8114811f384c04780938c82302a047d2c7071e2e7c46e864d258e04541b282650012023c1e583eb07d2033c5848093044609e417f80e901d60fcc40c881b0fe2200c443871d0db20d2c08581a702ca10bc5b740939f8a1ce40ea81df060628b45109161078e024c8f0408f91ba4b1c584864d022a0d9479082650e2e0024094921911c612141bb86ed0dde) (ReplayFast.packedGroup 6 0x15de28683cd0a8d15362b384d28a1f057c2a685791c72143c1b2863d0aed15d62ba8b6e8af316048e8450f9c72057c2a6850f011e1d2444892b905fe110c8ce81d523461f4c5cf450f86521b3c35486a70a1d153671c91df11d21d2404783891122421c17f854c8aeb2ccc6068acf22de2e7a2a6c88d103a0e249b7932726e5151e5be863d16fd143e2a381ef2339110e37e84428a1b023c5a6863d169512a6194827f04fa3da417d82f90a991276225824104620ec224ac5670a664b84931444b878a1e641b0811b07e10ec61e2802507e20d6a148c50f0939086e19d87c283c715ac265415f82be078c10d85ba83c7057c10d864d1241057e0af81e305220f142254291876219fc10d815f092a12a43aa801b0d4e090c84f894d112e21fc14881790a0b1bb42d144a983c60a321d8c11503c7057c10d849503c60f14322864b011e1a045a48b530762173c2b5857923a21b6a24ac08f11fe08ec18f87ab04f1110e37f87011679078e322864b02be086c38d868103c60ec49b78c0b213e114c439859303fa076c25441e38e3600243aa91d100362244353832b233a1a6c2c7415f8436057c2dd815f03c6110c1e3844b96920452221c1e30ef20a340afc21b0c9a19140af8c1484ef08fc4a9415f83c6086c047871b092a236418f823f0f4a1eac13b815f075d09162e08c0283c7110c0f1824504361dbc2dd424583c6086c2dd81e308861d542868ac516ca2f3c12288bb171d078e221821b0c9a19140f1856b23a230520f1c1e30c8a110c10d808f161a252c55b8af315da1d5412288bb15f9078e322864d0886086c28285750e0217b40f18ae318a209145de81f50782112a2f6c57511d217b42e745378eaa002429b45ed8cfe0e343aa8009240a088c44b86e704ae1a522e7c6450c96086c56e8c471706091439c45758c8a1934325821b011e00245a98b590cfe1d541c6853780361a9c34a44438e3615ec2218aff088615d4286821b0a6e16ee4aa8bcc8a6f481411181150e9214dc5628b65179e09145c7457588860a32286c08f1659110e10d86452502191410d8443092a2c2c322864d04363054047821b0e92191459a92050446143429bc8970cfe4332221c6450436110c282c21b0c8a023c2828b348a1b086c6098ba1127609145b845058a1a42c224ac6450c96302a233c74b0a11112e878871d021622140d48803128110864238e9a880b173c6984375939636e4256904a8437086c00b821b0c5e0dd424a8bd1158a2f3c0478b2d15fe10841118bc10fea1eb42028b8f06060abc5b24405892a2bfc0478b2d0842088c5e087ef22ba481410d846708962b1438d8bc9147a1014282927e88cf119c1464495843618bc1ba864d011e2ce410d8b0f092a1084111846724091256603857909290e1e37b8386892b125490244ed8242000224ac2230e45112e37b844a880b1c6c6028f470809112e342892c88431c8c10d4389966216bc53b438185fe1a2c2764375a692086a148c67f08a6139c480424ba0da17942c285ba848b0a1c30942338e960b7a10dc1150c9a192c71c8c0e8407192c08a41e3971219145b341078bda19ba047c24b011e041c7908683211a1f94111824308aa0e041c44107811e041c121871b0496078c2b2820283c7041c04782430aca023c0838243073a0ce43cc8e1303fa092c38d858d120a1cd4397871306ba427c028811f01ee0e4c1f5821b03c6182c201812d17c217ba10dc0092496156412c41078c161c4c0478009020e1e9c1ba82450466086c22583e9092a1d2c38986f708420a44954873c892b3d443ad87b10b41112e3898e9b020d0e264a5871b0ae61c7444287f122f621f21bac08f0aca086a165c3c70e75086e083824b0e36080e2c792d2820f182c125808f020e04e634284551245041e083820306fa086c1e5860b011e384c09c871b0446092c0b7858d0e26252c16583751a7207549758fc5092a24745f08b968407023c38d824b0b1a15d4083808f043608fc880860b0272092c38d816f0b1a403c1f587130dee17f41b1894b06ea080c1c4814300323f9407b8603080643247619047209a1f2408984291042112a101c2cb04050dd638d8a4f0c8a17ba165c2230dee042c89791e501f618dc24986030dfe1bf486d8bd4820f092c38d858d011e15d4389821b011e0914210932b0d0a0024165826f06ea182c70981390e3608fc111824b0b1a1bdc4a585370192033400c849517c2180c27c808510fa2b145e88b8f179e0cd41818287020d17be5208a428a6f092c45e808f0c16384c11f871b02de163438983630fae1d0439788d712ba3b247598ea5214e3a12210c0090dde1082165c08f04360914125871b0b1a1c4c29b88bd059615d622a84ca8597023c37b871304360b2c09c860b047e092c38d816f0b1a0d8c4b6818520863b0c7b0931b0aea403a29bc009072617bc210c66f07c104e6047813904350dd637b912f122e03ea165d12f01f603dc2f741398cfe0964353874904660914389894d08420fac1a081392655086e305808f0aca092c6de92db0a6e252c43f82cb0c1e0df41ba871b02de16343f1888b043625747688edd094a0a32445c60b0a6e023c2b287e31b2621fa307c963011e182437782cb0e3614dc125816f0b1a182c2b2887f11c6183c4bf896c8c1f023c30585370aca21fc09092e10fc5)) (q (ReplayFast.packedGroup 6 0x18ac7f843a98942163c1d489ab1e5a12a2473c92706761832471cfa71c5e0aa47e748d987524202250c0470941235e2198be0919b00c4010811e919702e406481fa91931a142298e7090fb0ce443e42b5856a49b245dc03b00720002450c27d07c61072306c60d0839218e43184bf096236ca44ec75911991ca61028dcd2279128644e84a10ad615cc1d48728894309245e983a7113a09241de84a10f22092a250c58f077a00141218e550f6e008402884930942411a44ec3a7014e162c840488b94b2307c0ec8a9a91070a1c56b487f91422a5a43ec35906b6013c100487385e21ae2250cdbb09424132431cdb909724112307c60f06c10eae38483ab0e49211e3898f509083227453f480f85823b6c26d817700691fde132827a85f70bec39f45638a661c442b1454d8e22153218ec5e90639172e29585ca8fc716bc5f540558136115c02a47d7816602fc19747c992722f022afc5930abd1f0e3748e9a8f5741f4228808082bf057c59c45838eaa3f0c9a6858324691e9e3fb811e84bb097452947a596be0a1c55f46af8e921aba3c7cfc30e9615d406592348edf1514156476785da09aa3afc1c7062d197632e8a5b22822eba333c74f0ccd1916830864480cf0bb4033453f878a24c2015c02b0a7d052628081488737041c1cd44218dd6108239cc74d040d1bfe177891a8dfb1c447cc46db8e961b62360c05f0f1d0f761e083dc8d6b0ce44204667a6f2199a23bc4a708ed14fe00f853e829306e40a4400d837e003208cc119089519be43c87cc8cbb2a0450c81df153d18de1d385e904864a6c72a860f80a21eda301c689012e4422168c2d30c060b42305c16b12a6180e18782a088431bc421085a28be708e40d445e78d6a17922bbc09900a914be5a385ab16a104f619c8717073a09941ca86f9027a3d041e94467848201441b04371965e16b453b41a394f216b45a0415f9662289c5939285157104964438bfb050e045e5b585ab16d9044e3a593412699043e5c4863d1709011e0898641008e023c59a860b008e04942a340478346044c32380470a5e472a023c52f08ce045c0d1870102261904323815f011e302c38e888313622c246008a4d135a3034199920521624aac023810f06e219bc5f6452f88ce15da1b8c7f3026241ec1b8820505ca462c3e4875f0bce14bc3b345778226191c32081a3181618dc08b44678346044c32384672396119c30781a30226191c0af80090aee300452692ab08fe12741d38b9f03be47b45b7447f8be611fc22785391aa1119e23381a30226191c30144678c1e119c31bc0090c89119e0d181130c8e002431b8b9f151e119c0eb8a4c88cf3eac1e584668c6f0ef4125460f83464454089431d8e1e1e220d1c15f236a183c0af8125022619040d1896f0aca088c9028b0a8347183c0d181168467098413c4113846604940af8637022615f42a38c0f180e18f460a92790cba2c3c8589205246e042c1118ad512a60f1c04e816b10a60c6c175831d0d5306b497580148cbb023c32e866f8e2a19ba32ec57d0e36294c84388830fe616345f886a9074e1972354c08f001212743608031028919be24284948227057c95c81250c6e303c31e8c190bbe294c2a389bb137e253c2f68bf1026219bc5878333211642c469a92050ee2220c089810f0a5e08943f9875f06e21f24172918a8cdf04945f88637181e18f460a8a530a8e08cc004908b11061fcc1e2824b0cbb2e943d08b7484970e9c3ac824a8c8b165c3a591cd0d6e1a5231bc1250c6e15f40af808f1672183c5878939240918de11981a382be1d2c1c3882b0346175a119c233022e183e0af82430ac917be5dc863d17791606612863d1851092e3878597049508ce1198125031e1d642c0818f0ad617522c0c125031e253c1198759022e151c60c8a95181e16b484385df17fa221416f880315aa2dd419b82870b960eec295895a846704942bb894f02be17bc38e88851006160411981168bdf4ae42f64581824a151c60c8ba515aa45bc5ba4117822e17bc2c08641161517be0af91b5022e16043238b088b03045c0928b0e83c716043208aa4822f057c04785ef022e19043238c0b166a11542b2822303c6481208bc577024a057c047894f152a305431e8c0f08aa078c08b45ef8bde182e8da815e8bdf04942f786471cbe182c85885468c1717bc32385770c07057c95c83648bdf15dc092815f011e253c54a85ad022e2ff42b585ed0a6648ba08bcb39022e294a2f6d2e317e1173e61e863d18811606556863d155115de092815f0b02063c8da85768b83023c5aa863d16b116060c785798c8209122bbc64711b915d67e1880f2329151e0478b390c8e2cca092c1250e9247ea0eec3c303b914de42e864e8a1f0ebc25b450d8d4e1b3a1c5c5e320c90496286867f0a1e057c004838b0cfe115409288e7098d143e286815f0e9219fc9bd450d8a1e14343a48681234a14da286ce3911d2477c2ba8e390fc2143c3a480090d020a0c44890550d16143418b88c90ace0f2c95585468a1b143c3a4868120aa224471c87e123be002431e83170ace1b5c443850d246e2c522a3c08f0a8e30ec56d8c39125e251c4b44575811e38e4221850f0e921a04141889120aa1a2c17f871d110a200c2ba808f08861c74446881d110a218c401863d17420fcc2bb86d716162dc4609865d15a1) (q (ReplayFast.packedGroup 6 0xdc44208c4b0c2647b41e69087066e0a040eb8771111a052c0a8881d07e60bfc2678a6e823b375c08e87c282bf02bc1ce80470cf611dc82a815f2396496434b82810495057e0af86470af9057e057839d008e19ec23b90550c8e2ce45298701210e2214446881d16ea057c8f681df180d057e401867b173a057c2d583371736137c34b843f05022e841dd85dd02ca10e443d4477860a2372233c67b0161118636b8c02888b49e460344398a56382a212ca6516ae2e1c3b28c2688130a040b280a883b328e40ec8a84880725bc38e43e78be23db45a2863087bf0d9432385ec87a717b460e43bd8cfa4c1a1d8cff10d950d7612188970dde0d72123c891257a0cac8c7809f003e091a1d3c1790b450dfe21a891309cd0d8660d888316ed0d6e11d860a869714f423b4235806600c421c87ab04690c5624e85f707be1112142c03d10dd092e5b78b9f0c262cca124d0ab1839091e13f876704f508d633d90ff094219b20ecc1d903ae2eca103c63b14d9058e204864d0c96298a095c0c9016e0cba057c74d040e04ac882812b074e0ef43c8824b113a119c11a8243048202bc1e983f106b603f407c85a3254e058c1bf82490c760a120b1c04702c604aa11ac3a7077a1e44095824b0e9a3e84375833b0c1a20442eb40af874e02941de8791025622740188021023e0d6c37886eb0dde108483685e5015e0f941f3847b0d8e478c123412b82561e441de83a7046a08c412083610dd61c3c1ad8315006a0ec407c84a908060c9c21292ad15150c561de83a706c21c44387874d0f22029495384610b1a0c541f283e70695119e19492470a1a16ca230c031074e0d841de86eb06b608d4120811e884b1d342d988730e850d861d38235025608c412082430f22029495383bd0df241b41b08425006a0ec41f8858d06b610dc07e90d10992120c31685b3064e09f2212c361014a4a9c2c6844f09950d861d38791046a04ac1188241254e0d841d8813486c341b41f380a5006211f429a9262815f17dc01985e506c21ac427180ae86c341b42f2908f084904ae3a6812a862b1e5c20f841d062a0d82212c6b109c61092225c6ef088a0fc21a5c44f098a22cc23d834b09e5111626e90fe884b17dc33a436183d6033c23d8360872b159c27082c086c3113c2634285955e16b461a4249956216b461b4235874e08d413f4247889e111211ac327062a0e9c49386eb0ae21e44052886b0bca179c2418284826b011c05340dd8ca62a2a052c0a5220a037208cc44b046a091c1d840dd8f2202941d380dd02320ef412188c881bb02941de83a704920d6c08d813501ba164c08a86cf0c1d09263c886eb074e04d41de88e10dd61bc408a857b0b26157c23384b6814b09242dc8249026a1c641d38339014a0d841ca83bd0df2099435a81630c650d861de887c849309240528759074e04d41de879108c210940f787b706c20d6c37886eb067a0cec2b48759074e04d41de83d309162282230c79106c204d41d380a5077a0d6c44e831504920cf41e98461080e4d32230c6eb0de21d641de841f03de033c3db84870ad10d8612483a70486013c08f803108ba218c08a4249814a0e9c09a84610f22249c37586f1077a0d843ac8425115a4444124856888c30c5405283bd0f22092c1d3886a814b0e9c09a80a501bb1c2c47040a58e72037423085191d8e0e9c1de855d048608c4120921b014a228228cc79101ba0e9c09a83bd091614641b0835b067a0f4a28cc13501ba11841d382498df209fc027835104620924312827c88c303741d383bd0f2211841b0835b231e0cf423384f308760f4a230c0dd0f221184763831b1546232c1218241243613ca230c1350e2a1be4317811508c2146431b44618c5e045406e83a7077a119c31b40dd81ba1182456c3bd11cd11863c88461115a43d400248ad826a1bac45648cb874e157418a886a88c304d438a83a7077a232c118824108c222b41ad44618e2a11842af48cb826a1c541d38927115b1bc42af486b924e09ec19d826a8abb0e9c13f446788ce15723dbd11126860502367c8d708b918de2c9860f896e130425a84bb1b910dfe55585ad186109267da88d1006904d6124858f11b204d41bf83a70c1e114c04681188c1f0ef41bf83a708ce117446b811486ff0dfc2b98115096f1b3c25884b91bbd100e13e88a1096e0f8c3ac840289c31384067441b90d63622204ca6d0c922992201c8cb08350ea67058a8a826b183c1d3827f0752090c12082310476100c09a811482ab3f940aa8f008807117421a867b1f8e17dc2508672826b0ea41d3860f0c6e08ec20187b70269100e3ed8ff1080619b433a8409042d1ede118860f074e0ef4480858e8c6f183c1d3827f07520ef431b8241046208ec3db88ad02291ede2f8845d086a1eda456c23b04624ad42c783a9026a1f6c2f887b78cf643fc45682988c1f0e9c1d483bd06360c5448b85710436183c493836106f21bbc99087b70042246c48e826b04f5247695a858f026a045248dc7db24ce19d248bc3290486245c00283a9122e090c08a858f17c21f6c2f88fef21fd245e1d383a90ea6058c85146158c2a185c30d90508c2b3f7c30a8fe892031d4c79692b5114121ae7ef84a71fc5128617b829887530ea425083a710d51b3e83784bf1b950ea61d383a909420ca4121827d0d9e24045f081149203) (ReplayFast.packedGroup 6 0xba414842598d560f52125c2dd0ed1091e228892a8487418420642418e2e440480c829f053a4244458821d019a11947a5855b0c7108ee37b873684632dec2d58b8083b316442f241a38d3e08320bcc3cb0fa905a6355820c827b1acc35880ce82372fc40988b3881631d341f2934a815f0374023409189be0aea02ac7e5008d006e00d80b1012202bc02a90570235015600d80af06721be4048839d1e82015414b89c70939046e00d839d027a1fda057c0af0122046c0b4801b02f21c5424a84850ac105e608d8091003602bc0b485330e2a22042c98485106905a67e1874b1db6073c91a411b8236015492d409180360244058c7470755024605881690672006c132923f0e1e0e440e880550122050c014853f014d05a602a80af034602460b4801b01221c5c19c80b104ca48fc37c88ef117a14120b4c01b01221c5c19c80b104ca015498980290a7e21fa08dc01b0e960b7c1a980af1c7201540ec40dd8e960282058c055015e0e7405881a28123024400d40c18e1e044a058c01b073a024638780af02250096122868d1525006e95380550162009400d86af078a1be4048833911e624146c6811b0462092c92d87110e964ae42ba811508da1bf42024091815e006c357802501621e3c02a80dd0122046c0b48799067603020b4c78f0e2205a492d854d1db6158c396819d0ac205e424a40dd815e006c357802501621e3c02a8231048203060ef925a812302bc01280b100361abc3c783c500aa0d7c19d925b03be15342b392b70e5a158404881fe8163006c01283c500aa1be423388d324b5009600d83c500aa02bc37c86af004a090c166823b06b61a242ed801f0162037429880c08487006c35783c500aa090c482917e84870154012801b0d5e02bc0eccb7716762e9c56b8c1d06c22112012c01b078a1be42338025062a0e740ec4025815e0f14829823b0c0600920ecc0af00360f1437c84670d5e015406e89770181068e5d381a314a905e626184f88037006c12187490d0205e477988ff063e1bac19d88f706d105e60ec817904861be434182470e261a043d38051009213e2123c01b048605e40ec87490d02492c99287130672047c01480f704b20e4c1f5855883b3006c0bc83390e26090c37c8e2106ba08c412081d90d0206dc41785fb08ee1e220ecc17904861c4c19c87490df21a0c14192a908f506be3a488a882f302bc02a824305f605e42c68243035e0a0c3538786835f07644178179015e015400d81ae83b307640bcc2430e92006c05788d5048e044c9a686e9108622442d1831702f21502123c749048e0a0c23d869f06fd0a5e02a887e848701540538055015e090a0d7c49303fa163c2b98bd31f1206bc826401b8df2006c1e1868901620154053401b815e01541ce829700360bee2c180a6852f0154053801b073a0154057878f023a21fa00dc0af073a0154053874b0486006c46a869f0d4e0a5c089934d0dd222443af85a2852f47442c7847b06fe17d2121c74b10fe04749a688430a8a1ae443a4235a2321ae210dc3750229078e289873c83b719cc33686b31fb1076602a8a9c835f222c0ec846903b5068e59d8bf316ee1d94604418184d60f8c17d40c1818218ec5c58bbf188630ac5ad876514d105a63dc91af0192032c3a2415fa122440439f412d87da1d0208cc4d301c3072c3a040c181822eea06ecb8d14da2f0c5ae8c2d0eca3112060c425187d015605786f90e36057c166823b0786011c33e85db00aa426c35585f1257603041ac891501623f1c1ff811907e201440fe80dd251e16340b78879025a068c323886d07a1037638d8637022903060af804700aa1aac2fc85f10e1e19f42ed83c304761be47e38f1504e20b4c04d838301f600d202ac0dd0182015206ec0e102bd030637c815f015e011c33e83c3016208ec30185db004b02744a9816b061e0a5c060811b004a137411a83d881831aa40d740558df2057c023867d078602c420480af0df2057c16680470cfa0f0c05881fd0e36090c2ed823b0886086c2c6816f0806221440180dd02d2015446684cb08ae00d446180fd075101561e1835f067a051402a844b03020a0415b80c082d31c6c00240dd8df2057c05782cd008e19f41e180b10886100c44288030476090c2ed83bd050203741e180470cfa0b4c04d835f07060cc441781e3021e0d541dd816921062d0a0d1c65d145a068c51940dd81ba011a0afc15f0487090c245d08d008d0b9e01e82e6818334e40608a111426420c50a4487872e3a5a23ec0470cee4aea23dc68111f111de04180b311d9057e0af83718d06011a18ac3c50df2119c18a424b9c4e484416041dfa0ae203a0afc08f02bd062e47586db108e0fa43d8868e82bf057c02386f903160f14233418b82be092c057804702be0d4c0ef80af02be011c08e859f26520dc442083cd210e47b4442888d1006207442883f3031629bc181863d1559057e0af804708ee0c561e280af20a60c5221ccb550c822d4a204c8d315150f9e428840921050d562f786470c822ed2087ce23021d0d4e38786ab07cd057e1a9804702be1abc0db8a8a834747b40d14353808e057c0ebc69f0035057e1ce80af03ae057a125c74b008e19ec82a811d0b3d077e2b5874b0e3622e432383d283af1be43a580470cf64154233835306aa075c2b588b907bd075e023811d2652))))) (q (q (q (ReplayFast.packedGroup 6 0x1fd43f781d502ca2154433915d07ce420c56982810c02177c22380090d7e196405484cd0de214ec5fa92a50eb61cd404c84f6851b2b3c00d8ab3004a2af41e6833504462f04460876d22c21fd43f781d502ca2154433915d07ce2b4c98d86010bbe111c35f86590152133429d87852549091604692e1073908de0bb853b1c15063e1de8024826b0f440ff4107804a0ef444340c792a61e4c22c40a78dea1d3c57a878b014e00941e38887157e1cd43a780c7159e48cc55c83cd0e0e06dc12b838d0d4a2b4c56885df11221c0c17f832b240e0fcc06788190b964c32054c8870152169c9738ad2818f029c01283c7078a2acc55f87350e9e48cc55c83cd018e0bfc44841059f6215342c540c7a4662ae4443874f1182088c9458565112e3a8c37390e90f3e162a053c025078e2af2048c22309150096063818f1516009404888dd0dee1a1439b8747014e011c1cb86ab0af1024601283250712006c3328333018e063c05780a70dea1d1c8fa873715261a241c7822701224dbc95a89a7048a219423a93728123006c3328325015e029c37a80250e8e1cdc344838f044e0e24063818f060608a49b94025864a0e2400d8665004a237405780a70e0e381419882370e0a0c9405780a70e0e1cbc1c4833315161d043c5868b09a6073c2d285a3099a137c2958a930bbe45c496c4025811a2a2c1ce853b064a0e2400d866506661cbc09a838f0e6a4974046839d020e0074063808d0e66063c5458165020a4dcc18e802501224232012c245152600941c5410795164ce40638735020e1ccc00d8665031e0c9476d8e0b0b4e2a4c26683a70446117c3fa886713da091438785e9236a49a4146830504de3c2c2c48be088bf0c945e08388874f063c2b2909b051a190c122439d820e247c1cd40c7951623543a480c711ba1e541ce853b26720e9c187c3171135031e1878749018e47ec1c740c7844e0c941c483330d0202bc05392bb048a1c1c54580c715261d2442b863f088e0a34873890d0e410c9677b808f014d0c3e00d8664846f1f8c544423580360f22084c8430a8a00547cd810883031a1c37b8017118e08fc3b08237211a3b9c37390bb064a1c3411a8181061e09e2192d08d008e305c5e98643183904d611f87610e760c9477386e705a242342c590d70269114e29585a725910b468aa809d078e1a1c11f823705a11146228810b23061fbc3f8915d103211bc3ea4451813a0f1c42981ad03aa236a227ce5f0236222204bc11d0d121d2c37187330dbe168c7a88741039e0bf414a809722524d3407582ce8897006c5864443885611e43c0808886bf0d7c58d43838706121a21fc71b011e0d541d7443d8d7a148a086c3c10dee04321ecc3d9211910e62fe81148863165c36d87f9019d10be078856c884b22ec035440d9fde1b32204c8bb00d105162ab814487cb1c1c3a383e523d11016047811a880723c426343d984220a647f7931b0d4619dc366437989be0f641bc4305887a123a032c30500c90fb6113833510ad0fae05c80b707d90f960e884d287c713f444a43df8936170a1ead12b10461524285889f0a390f460e591e8863715042d142358e8e1c1c09680cb046909de18d827686eb1ba41ba43c3805e007412643bf9fbe142c7f34235846a1e2a1a0c71906810ef637a874700e50eae3a8870c827346d409c43798d0a17ac1bc84df03b50ea632d83cb0d310e7633f925d264a041c01a426784ce1d6a1cbc5eb07fd0e568ee8303110d0e4e11180368723114c22d83e0862b1c5c18a41598cee0564365438f8ba22b321c1c001072e0aac754434186824cb21bfc4d70d1d0dd637686f111dd0dc633d811d012a0da626f84f486bf2c8431d8b1e86bb013c1264315a47e03dc989409b8136115c0054295a1d64ce40674203a3aa471208dc0470d06046c2fe82028237046c02388fd052a02bc2fe831503da07cc1ef842f0be21ab4947431582360a542b585d8852b02bc023811b062a23f414a801b06b50a560f6808109b208e444c829508b10d6e04e83c710a606ac07c8fbd20f90d6637484d28237191c2be80af06b2011c08d84df0101046e023835b0be217f432581151dea1c6c05783550036191c1ac83af078e16343378f1f0236294a1adc63d0c8e17f41c785ce86b3191c2be8315808e006c2fe835306290d5600d82308647137422785f7253908c61188047001202bc1aa809d0cf645f41e0832320110d5647486470afa191c58785fd0a8e191c91b8ad4867b1a241e0874d21320274429897901f20cf46eb931681cb11640728952867b465c3a0432383e207ac18d8459052a033c26c8080861b137c33d809509e90c1626f81750b49097607b92a48463441405740e584220da2057c25d0e02192c2fe81150c8e0394023867b06e210bc793843f0be23c544628ef50502137c057824f08be0c14118908320b64d82182cbab175a16c45d8852d0ade152a12ec5fd0c8e011c34185c10d5617c41ff80af0a5d039600d86470c96011c19e8323060a0efc151867b07de17143ac873702420974646831b190e039418684310a510cf619e8647008e1a0c0c7433d808e18f4323811d03ae0d4c61985ad15590cee2db85e486630c941e443158c7a191c58b85c1246e2b8a17dc08f087100b6016839484d30d0413442cd8036386215dc2f1111d0a5e00d92448523) (ReplayFast.packedGroup 6 0x8dc599808d073903ce04a8105006e043459c8303004a2a3459180650e8e153409680f3041e3ec459b858b236a2ccc113810e825b019401b8025151a1d1c2a68095164604140868b39060618ec599808d1f620e742c582370aca0e4c59b410d806e009404a82a3151a2c8c0328681036e1abc3a48047166e2b9c2a68b3b0e0e095c7d8858b0506243433386a508062ccc22383ec820b00dc0328b2681e700dc59a40d780ca2e82054c065174500de04780370e9202a4386925a815300dc34092bb0e92023c38680250d5e02545888b77182e035c8bd8223044e02a46084037811e002403280950546009407981051dee2e9c60e8b77182e0c0c31d8c110d0a0e7492e801d046e05dc14f81df18364ab414380370d1a16340b78223204a0aec35c4105811e0412079c08f01e6041677b925a81e7002404a82a3041e03cc37b8685236a17a4120860708b60e44110831c81e7023c086810501e5043677b8c1c820b041404a8227011e019477b8ba716ee306c181810e820b023c08240d78fde45743fa886724b62ddc04a82a3036e306c2f1828701ad041677b812881e73bdc60840d787521f5204ccaf900cb009404c8065008e035a032c74d00c9039600d8ae681af035c09483ad1e5a0394012822d06ce035c00d8b0d161e2b9c19b80f301ca025414383b7100e219c06b9271256a2c2a079c753004a0f041e5841f083a1c1c40840e58216035e012810d01ae3044012809516de0d9c60682870e0e03940bc906c81cb009404a8b6f045a303c1b3880710ce30341439271256a302a06bc0250782035c3a68737004a0f0406b8ee5012a2ddc0798c1b01ca04141e586df0e561d02079c0250132035c186800901e61b7c33540f3804a03b61e0859881cb00941e080d71dca2ddc19a802507823b9404a8b7701ca0f2c0b68c1b0bbe0a1c72c842281cb026401283c10eae425487591970eae095c39f930d07b9035e06b8095044e19ec340812d066a03cc14380e50796288a072c095050e03b417f821701ca1fd443392af0d161ea2079cc190c7603ca096cb750c764ad45b840ed866a025411380ed055d035e04a82270cf62ddc60d80d7021f0abc47287de81af0254340802501322ddc33d8c1b020a0f2c1438335044e061417f8217074229548bd885723122cec3fa87ef02ca1eb443390d50562197c9578edb01ae011426686bf185a110c22990cf188904162ef8287066a089c3ea8423100e1eb415786bf183903ce95a8c1281cb025411383a322f6489c5914099813219ec3408685088a4964023925b256a18ec2304099804a0f0404c8ee524b5026600d809924b2023c1184099821a009204ac1050132009404a80f301ca1a2419e849720ba07c40f586e1027a0ffa079c095004a026413b80f324b60d5492c40e581321a2404a8025092e1d3482e86e30dbe4ce4986831101c902660798098820b384c04a40f39f6e025604a810501e5042e00d8aee820b04145d3810f0036009404e925b00120f1c5888b77025e05ac096828102161f740d687d9103104be19a809d078e088c117823d22f61d6c3f7930d2672457444c845905020eec0b281ad009e042c389845107960f1c2318edb03aa4d548d082ff08b208443ad932b0b4e136c1f0412da3061fbc8ae8335078e05ac4a9828105fe0eec8d0816503aa118a087c105167600945d38b77021e04a600d8b10821f0f3422841078eb64bcc01a4105804a011c33e810523ba02741b44105811e009408282d102364962082c047004a0b44047834f0036083c0878b17023611441e68b3281e7025404cc88715ae026456786850916011c26f85eb03b502a63898b4904ae225c37690eb014f4c341874099880a2b5a04ac107031e2afc04a8ad11dee2ae404c870300362acc55e83cd066a0f9c402880321a61ff440c90dd06de0fd40a58a1e8133063c00d8ab3014e041c04a8ef715722b4456a802515a60264567808d073a05dc29d85a7099a27b443280b321a61f2204cc18f012a2b44053863b15a9025677b8611031e00940838abd00362acc19a80a715aa2afc2ca8ab9079a0914567828d0152089404c8095099a137c56985df0f161a2c96c842310ca21a414490d30ffa207440490dd07ea214407981b30f5e44dc8b6918b26c20dac38291851ae502ce76d812e8133041c0c78abf014e2b5455c802500362acc55e83cd048a0a340b283b9100a434c86e810b013204142bb80b2820b00940838747020902ce03f8025020e05dc0c78abf157a2ae41e681650772200c40c83f305fe029c56a8245051a11fc0594099831e2afc0128107157a2ae41e6801b02ca0ee4401881907e60bfc0bb807f014e2b54122828d0e121bd44878099016708cc01a4099831e2afc0128107157a2ae41e6801b156605941dc880310320fcc17f880521a6437408581e103aa05d4384809902523ecc131812c812b041c0c78abf014e2b540128245051a1c2481d85a70de214e429d81a70e8e0d4c7d8815f0b1604d45fa80b3012a4b7c01a41a78b4e14ec29c802500360914182933308ba048c9998709034e06a403e872f006a435c2619290860b2b54012801b1566091414683050fde4374085878503510c162d3853b0de2009455e801b22ba420c1408bf5254a1cd427b933101321d6a054c01b1566009455e83cd066a2f04460876d22c2)) (q (ReplayFast.packedGroup 6 0x146c07980b3020b3f940ad8d8881e700240328fdf094a3ebc7f08d8906e6185417885131f3503960e4805681af3a7c1a0836300323ddc0e48065199207e41f784071fb6146c2a0833f1e9a06348d58fcf05d60a84990867d0a8501fe0228fdd00361e3202bc03912ca1ddc3c180d901123adc0c285c503f501162588e2f1b12011401b82f31d6e1ddc3c185af2181013e8578f00806f14047f3401980323622016c2eb004f0adc14c401983aa055c0ae861f1d3e3f9407b8fe70032009c2ab8145028622f418a80cb1e9a202c4598fdd1fc216742558fe2804f07540ab8e9f0c3e009c016803580360482016c01b01ee07547de92a31c1213e2013c1d502ba3f941df801902ae3a7c30f80f701b6073428d81271c5e27bc45e85530a7a4c640e68fdf01ee00e40138fe1005a00dc7d1402d8a7a1c6403f8fdf199200b410a804f029e187414b8fdd13ce0a8c28f86a0804f22f42a993190e32073403f80f7199211042578027005b1e640bd4027917a14f407b8fbd006e3f7435088250f0643047f1401983aa05747f28fe70372055c74f861f01ee036c02c806519921bc437586ef006a38bc03a8039004e0d8c1c2833f06723f6c7de8fdd006e015c7ef83bf0032035c7a6807f03060f6c45e82c1030a00b429e8087095e3f8c471817e81af00e47f381b901b6062422180d71fc1006606482d50032452c29e91490d41035e04181651fb600e47f3805901ae021c7e782e101c9021e03a829907f60a8c7f4808705d21daa02bc0f71992155c0a188bd017a3d340c484431fc210ec45984af0c623e9c1fd80571f9d00de07b8fbd1fba12cc7f14027806a38bc0ea815d1fca055c74f861f01ee036c0139213263221e40a280bd01923d3429e8fdf077e062401b80d79e9a3f6c7f380d71fba0144091835107e23e9c213843500ae11cc7f08fcf104a167441988310caa135206bc429059211ca01ac6ef0dd607540ae8fe51fce06e40ab8e9f0c3e03dc06d80591992012406b81d1039a3d340798879028a10dc1df8fdf0a7a01dc7ed80c9009201f40328cc9030a0694082821d006a109c20d84732292452c16d82e91fae3fa415b903d05360d9c09b83230b2504167ef8fcf0f8226340099149083611ca079c04901ee3e52072c3b300ee224c0b840d78092187c07b8f95004d02de0a68e9e816704042ab90ae815313f47f040a78d863f8a04ac503087901967f180bb016e02e47f38501012a17347bb82ad01d636247178fd700ca3f8c06883070fcd02567f380a7012a38ba053c0e904f902666c482e71f4d02566c480391fc614040328eb6811b01646c440659fc612fc6c4403793ce006c7de40279eee362430f81570f723a7a012c08d00ca035c01b80a7013202540548065050e277c01380b30d0a0bfc19b80250e9e1b3434584e90bc641543528b0a8133019404c40b380ca023401380b301af006c5874027804e011c09440b380361d3c34080a7006e0254054828713be0bfc8b7880710ce01945849261255d02a6032808d004e011c0128c19161a306c340874f20a90196053808d006e009c0238095016601940548c1918363034113822905fe4d5a054c0650166029c0468095004e00dc023916f100a434c9138c0f182238e476a80d7181501960598037014e02340328027008e02545d280a9174e2e7c1438ed5044e489c3fa87ad10ce0abc1c092ae8167029c046803706c601940138047012a00940598445174a307460c87471f6245bc2a6880521a645ec49c858a81670194013804701ca47740598ba681cb2d2434280a7012a009c01b92bb01ca02cc5fd80d708c102ce3a4803706c60194059802481cb029c01b8027008e025460d8c1701af0cdc14385e313be0e0427440a7811a0094013803706c60194023811716ea2ddc3a780a716de02ce383854d1f62095c333858a814f02345ba8009004a025401381170d0200dc0238b771d7e0f1457792270fde2dcc2ef87072576095c5b8924d0a56029a046c0d70216009401380d7006e011c5bb81170666039404680f30692088c2b2839b02ee02ca079c09500ca009c06b8b5f0606011c5bb87f110324a5c1f940e5806e0ccc04a8065004e035c5af8303008e2ddc5b98b6f24ca489c11383cb0fea215c3d68867088e1ea4159868b010a4acc96c40d780ca00dc013804701e62e9c19b809501520a1c06b9297076d035e04a802701e602a41438065006e0394402880721a6219c913917b24e22e7c111872301ad03ce07280950546009c01b804706060f3411489df07e649941118287024a206460685651836200c428816501650396072809980360262072c037004e025418189df050e112a013c095054619ec012802709be03942f581db06f211540b3839700561282072c027041e00dc032809501e6041407280d70c762e7a082c0f3004e083c5b8863b16dd03ce04a82a3004a009c0db867b006e0d8c0328b75174a303c1f3811b100a30748698747244e415458740278cf600dc1b18065012a00948ee8117079a009c92c811b24b61d1c82a8b05044e4994114844505fe030a013c03700ca477408b83cd012a0a8c07981a3088a0e541f9881900361fc4582802722f503ce08b806523ba00dc04a82a30502277c18184450e920f62072c303079a438c1f34037806e039401b8a8d004a03cc59d80470236) (q (ReplayFast.packedGroup 6 0x45a40648fe31b12037c02c806500ae3f6c0e0827d006e0c4c4c68fce80cf07240a380671f35016e00680131fba3624455877f107e1dd4411916901be0164022842d00fe3c0406a81c91e9a01dc02d84ff00263f74041806522960b5406785131fd21a441ef407f808a013c00680131fba362445587752256021a027c0991d3e03bc078804e808b004c7ee800d008a1dd405140458a7a004c7ee8071104644ac4008fdf00823f9a009c07101323a7c00684eb1c5e004c0228fdf1fc601fc06c8193031a3ddc7a68d89083610943ba80d51e020f547f340d581fe42ba038cfe71fc6362406f80708113064c03f40719fca026474f8d89007600347f184bd0b921404038405fa44a01aa018c0310a41011626187da8083026474f800d0a7a155c9378f00802714f404c8e9f001a004c02285571fce3c040e18d73216a1dec3f58d8880273f8c6c4841b0082004c7bb404181323a7c0c9805e802714f47ef841b01b2003404c8e9f008201ac27f8775104611cc00980891e023f7c27f806501c902260068ee3216a021e28e8fe6808b3f9c02284990fb614f428884eb1fc638bc06c85010112021c780408980ea026474f800d00ca03c40e188271ae60b543cd80150f0603547bb40459b1212643ed853d01323a7c01d800d1e9a13ac7f180871c5e0364780818d008a0222069c53d0a9222f4780407180e201aa05ec00900ca149c4b086bd1fae08647f4406780ce09f205bc8ab23aa0f8a059c6850229026604c8034815b1eec8b480a39156362204ccd89013238bc0cf8f77033a3d340d980250b8a00340c28fe301c607943dd91690146471a054c4eb01521482051c4bf1fc502660c2807e810f3f8c6c484bd0836155c7f2407f9b123f8c01c800d097e1fac06990ca80bf038c00680391eb90126071800d040501162cd81ba807f362400691ea806317247f340198032483c53240198c7a081a006cfe3007e00c47ef84ff001a00647bb80650092171403f81f9008a362420d80a300be019401f80191eee012403f81f9008a028c056875907de332400680311fbe0a8c6f082c505863f5c4a4809880ff00647bb81c91e0200fc0068d8902aa05342e98e9f22f20b7c09040458092171401f80311fbe13fc00680191eee07bc6c4841b01be011402fd17924aa3a7c00e804d029a14847ee8f01107210a40a191490a7a11ca022ccc900ca00647bb800d007e01240f78d8901be1d641f780311fbe13fc02f82c51bc23e9c15e82c30089012600c8f7700ca00fc0fd81c91e0207f40068cc91b12053474f849722f100fe0188fdf09fe003400c8f7700ca067c0cc8e9f1e9a362420d814d00763c040e4803f03fe016c0248fdd0852072401d834b00c3384c0a3405b837e3f9a024cd8900ee3324277834708223f6c7eb82db141101167eb89091f9d00fe00680191eee067c74f8d890b8a00ec018841b26ce3f7a018c00d00323ddc0188e9f0092067c100800d00323ddc0188e9f22f21a24151819f1b1201147ee803f01be01640328cc91e023f9c28081c31bc2071c0e58f4d1fb601dc02d8fd705b64b1202dc2b700a30b8466840319b1201147ee84b301be00647bb814d02b63c047f28557215e22f40188f4d00a222cc5008fe71fc23fa42ce905f106e0252028c0191eee36240a68f010392056c7f28557028e01147ee80b3215e00c4028800d00fa0194241826900af0bd413e40519992051c1ba84b309263cd408a4045801a00647bb8065199210cc0228e9f029a056c7808fe50392155c2618147117a0dd493387db17ce3f9c7a685a91fd23f842ce808f097e1af45ec90e917a10116219819f22f213bc6f081c902aa130c31481dd0241003666480451fba015c780800d017a032c6c48155029a3a7c028805b0866130c3b18629217212442a885e907ee03ec7de405b9c5e00647bb800d038e3d347f38fdf0836015c7808549102a3f840228fdd1b12053474f805101ea072c7ed827d006e032c02d80d900ea3324030807f030a06840f587c10d9204ac8d98fce80ff3f6c7a6811f0aaa233407e871f07f619543e88fce801b015c00681551b1101867f486150d7a0a42006c0451fba09f402b807f1e02016c71780d900323ddc0328cc91b12053474f8fd31fb6021c0fc862300c206140d085d31e9a003439b408780323ddc0228fdd04fa015c03f8f011b12053474f8fd3010e04dc01a408784fa00647bb841900ae3c046648065008a3f7403f8d89029a3a7c7e98fdb00b638bc06c81fb030a065c8498f4d001b03d47f38501001a1f047f08fcf0cc60bac15c829c80ff3c04664936b00361c4c3e78fbd016e362202bcd8900fe106c00c8f771c5e072401b806500ad01fe00c8f7700fe4d5474f8e2f117a3d340c681c9028603bc0228fdd010e130c08240878fb63f9c0068fe080ff00647bb81c900fe1ee474f80870aae0412043ce2f00323ddc0e4807f0f723a7c02093191e9a063413e80370a7a03647ef805f010e3f8420d8fae810f00647bb81c90f723a7c02093191e9a06340a080ef005e035c7ed81bd0f823f3c175808681af07240a0802905ea0b1c388874b03c501fe29e827d1c5e00647bb807f1d3e010406b81850012023c08582f5058e03cc39385570a2a12047f28fe923a212ec35e8be8821738bc13e807f01ae061474f8041068214f400c8f770392) (ReplayFast.packedGroup 6 0x1d2c3a18e9b0dd21684289800f05aa013c2d181c720c204f402382551f863cc48f4801b0b2a126401483af001a017430d904e80bb003402e89250b8a01f478e8e071e2e140403a81c50b7d01f6006805d124a3f0c2e281c300fa241c825903f0a2e409a03ec1c30a1615244ed85bc80f701bc7e18e9b0dd2168c798874b0e8616843ae88b323d2006c00a8071009e03440f980e7075e086c24c844f00023b047558eb51a5a39ac7628ebd00ea140416b81c30a921b02037c04f07d6072c02791cf039601c403782f9009e1e2c00d83af04f901c67e9806a80df3d44374829480d703ac3a58e9b0e861ba417885a10a26003a00ac04f0e9600542d285a1038e0d62014c1990edd005600a878b0e9617548ca88b322e602d200ac05720c2144c0148239023a1ae2007d061002a003c3e185a280531d2c0c080290dd2168c00d804f070e066c1e4404fa0c21d2c709806b00de4d340fa81ef0b0a013c0fb869b0d1e033c8f48e9b0e86133412a86b305e20bdc00d86e90b46074c2a0802f003a027c2ea858f105615ac1268275081e113c8cb838315ae0d5456f8ae10f8a2b72037d34d019607d41bf406ba20a025c24b40699f62161c01240679e920092032c05700490186383898280b734ec2a48d2080af467446a87550cfe1b5402d8057056a1b2c00d832912ea1e5410f83c880bf09bc196405b8eaa38a402f805b01d6015c33f87550c124a2411d86ed00c2072c18f81f90416066c2d186a7051d018633f86090dce1d543a0405f8652016e3aa8eb080af19fc0d740518cee1034106404f83ee07bc0588597019d0136427874080932224276404181620102022c6810da101062f4867902d23f6430440338b8a0092010c0330042093201fcb1706bd00de01482388063134c1f4874080533d4417e8e9a802702e4178922c801b00346c480370932026474f803b1fc6037c035877f107e004c7f084fd005200c47f24029806e126404c8e9f1b1200ec014803f1eee004c7f0807b001a01942618fe31fba037c45580b7001210ac80287750efe17fc40f883f1f4e134482f8605012a19547eb8fe9056a14540078fe71fb616d40284037806e01047ee84b91b1100de04c8e9f1b1200ec006806f00263f840208fdd0856026474f8d89007600dc3bb4041805210cc020853d091e3f9c7f192671b1200fc7bb80131fc200346648045117a21341ba8f4d0b52167425f8a3e808b3f9c6c48fe301be3fa427d80991d3e00ec0098fe100f6003478081c3008a3f5c16e91be808b3f9c78081c31b12037c7f480cb019a016401f8f7700263f8403d80991d3e0034022877522d244ac129842f1fb60d8c7e540459b12037c04c8e9f0076003403440419fc6026474f8d89007600a401f8f7700263f8400684fd01be12fc0358bc50efe20fc0208f010392155c05e8fe70b923f92020c00d1b1212fc04c8e9f0076037c0358775225635cc0e18fe6805300a47ef80131fc2026474f800d1fc6362420d803b01be017a014c0450a7a00fc7bb80410392026403290af0052040c08080610211011629e803f1eee01040098fe101323a7c00681851b1200ec02780d51e9a3f9c7f1841b037e167406f841680833c047ef80131fc2026474f800d1b1200ec022841b00820f3a022cf011fbe15247f34041905220b485a877f091235ca01fc08d1fce3f8c2e680e300263f8428381b900f6026474f800d007e06546e3403f808238bc0228fdd009a00fc03e8fe71fc6173407180131fc2141c0dc800d00ca332416a80491e02015c038805b1fd20b741718fd71f9e019c76c86bb030a14943df81e480e3106c8b48fe301c6026474f800d2616362202dc4332472145493387150c42033c2ab855b07ee1bcc467813b101a084c1a14057808238bc0228fdd009a01f47f38fe30b9a038c0dc80131fc2026474f800d00ca1eec41c81e503d242a40c281870602027c7a68fd7056e0afc07f817d048e3b842d040499fce3f8c2e680e30372026474f800d00ae3f5c02d86bb00ce3fa402491370f7633d2024c0991d3e03c40228fdd007e3f9c006804880cf0b540208e2f008a3f740328cc905d20b8c7ed8fcf056e13bc1fe832e80b7026474f80f1008a3f7401f80411c5e3f9c7f185cd01c6004c7f08507037200342928839107a20ec89b88490f7a4d4c205851d03ca14f47f28fdf030a1d8c96d8ed90a2a18447f489e30d25015e04c8e9f01e201147ee803f1fce3f8c2e680e300263f8428381b900f600341258fe9014e149441c913700934d4c28e853d06ee3f7a01fc045007e3f72022c0131fc23f9c7f185cd001a02dc6c4403f893201047178fe71fc61734071803f107202a2020c09901123a7a01bc82108721122009cfe3006e3ddc7f380131fbe01c4022853d00821e8c4258148808b3f8c01b8f771fce173428080e3008a14840248d8880273f8c0098fdd093613fc01b8f7701c6026474f800d1fce015c0dc85cd03ca14840c388391e9a4524069880080af004c7ee800d015901160098fdd0932126c3ed8fde806f004c7ee8083001a01947f180451b12016406f88ab0eea488c027805b1fbe144421d88b300ce3c0401b80cf002a06c40e58fe71e9a40dc7ed8501074a0ba417083d71fd219a40b9859509cd00de032800d01063f8c022805b1fbe144445980671e02004c7ee8d891156)))) (q (q (ReplayFast.packedGroup 6 0x6c5888c110bba1b143f7922a80971c4c388811b06ca1c4c01b811b00362c24599800f0df61c7490290b1110a2234401881d16de1b741e68973151e1144567400180960d740004037806e1d340c08047006e423401b86850bd6076c26c931d00aa0cec0124055806e00943738f7d08aa01847294037804a4414709803706aa167a00bd2eb1f35005677b800f801e01545c78ba5002a190c5d04015802a2e9c0078ba500aa19345c74015802a003c04b8ba4802b005c7d8806700aa2c9c00a858a80ab01545d38069004a4b3c373894280ab0154034c069174e046c5cf400f804a1de402b8b9f157e006c57c808d174e003c5d085dd24662c9c7a4922717321fbc3628003173502365cf87d3001f003c23e8ba6801f0094384800f00362e8c57c9233164e0ccc9148b8f00ae2e7c3bc8161157e0244113808c802b1d1c3838363009a28c45cc813100362be41998abf0132026c3f7922717822e7c1118fb1211a1c1c3a3801d002a057c77581571a85026e3f9929720f5026619990dd0fde1fcc3ce8e9a812f2e7c01292cd0c922e3a04ac7b50e92016a00ac7a51745004600a80108127005480b407980f233c2048c27321d1023642b84b909623602044c74b0301021e856927c80ab115402a408381060aa41558cd2810732ec1538cbc80f311346444077a54a048203ad15306ae29aa020c0ff039a0c6445e855719bd00fe444808f089d0056041808f010600fc03a80891032010403b83f3079601e44b887490d3e1ffc00a89b70c7a259a03cc08300ea0104323864112ce26dc00b835280ef010401f808305fe030c4b883030c8e23d48aa896680eb02243fd8041010600fc03c80750e024d844ef824f05fe01dc00d80c31e2a24a432089b680ef01e4041803f00ea01dc8c4822301121c044ef82ff0ff64d8412783ef0e360b3203ac041010601dc03c801b12164624111811b211a251201fc03f0083011c041403f8d060104041803f00ea27e4709835480eb0104043801b1252020c047848b12a2088c11f80751205021e430803e8083020c01f808f06aa00dc0238041010e278203ac07500f20232020c0830c8226dc00b803f0106011c3208041136d022600d880312be383c48c40878b5a19ec4d886f701da237a01fc083011e021c1a28937010602444c0803f100a0222048c11b010502365ca8bc0811324447078958810727140418024810f006c48840838106006c48c8f490ea225ec45b89a312be383c40287fd0f421c3449e4083804a1d644e28087010623ec37a8072810700944e28eff0b0e029448c8083116d021e77f8587014a246445b80870107237c088808312bd021e77f8587014a24643ac83c123b219ec68189b9136201d403c87c681073774707407f8242113c03d407d82c628ea03dcc890e6d01c604e812080df0bd43a0406b80de191c03585c080df01bc17d8131184101be31e864105f601ae098858080c701ac124917f0236024a00cc01914ce29843238c1680bb1d2c070934c80b71564067873f05de1b42028c37d1f7e1392027c3c700c501263f089330f66033a01fd0d301222f0201bc003004900d63a381810229003e34e800e803b174c08c401580a24232007c7090e9e171c33b921e8017229449f931e80071d2c00780a1008e017401b80350036003c8e686b70e9602842848597009e418400585a3039e033c00a934d055a2224001831b07924404017801d1a0609341c18ad68007002c3a5800f0142473435b90610a12168c0e78597269a0ab434484f900ba00d400d8889009e033c00a80d1084200dc38786110b8a0c6c1ed84d32252025c00e8f35059e189c190846d066212645f98003007e3b4c7378eaf1d4214040e18132807f13fc02d88bb1d6d000e76780031ce5002e01a92d30a66002c024858f0a7614cc007870f009e418404d934d022642bc01f404980ba00d400d804f0e96003c28483cb01420f24681888916222b5c5bb8049044e3042024c335069a1fbc8ae931f1835002e29986ed00ba00d400d800f25a6473435b874b0a12165c71c804f11120ebc2c786db269a0dec0ea82ad2362130c0058ad7009229f45428ab114ea0c0c8d04049801e4b4c83080350036013c1d786db0b2e473435b934d055a1d2c05085330b1e14241bd86ed2362130c0058431002a09e4862805d009214ec0bd8889006e06441b08e7a80bb1914007403f84ce128a01bc01b001e191409040359dee003c02780c0802b03ac9a6400fa69a41843a5800f002a065c2d185a50dd2078c01b4015806a003e00a800f11d6211c3a5871320c2017401b82430a261ac42d285a103360664371803f00e61bfa01fc74b1a0600fc279406b811e45fa01fc5a502ca4b4c160858f0b421c4c121801b11d60f2c4239061007e031c848403f8a72115c083825f1dc2088c01f9161008e2dda02ec01b001e23ac423874b0db6013c0fc868f01d6039c02e806b0cd219847fc87370dc61bdc18d802f003a09344b5406b82c2062a02ec89b06e2062a00ac3ab001f013c3a5800f0e0e0f44269400f809e003c00a81cb00ba3d4437486df0b460fac0fc819b073d017600a801b009e003c83086a705fa0bd42874015801e01ac0b0400f802a01bc03d800e8053006c1d7400fa3d21d2c3a18e9b0dd2168c0e39061027a011c60b85a11f861d744598071000a) (ReplayFast.packedGroup 6 0x31941378c5d002e2b9426182d318d213ac49a8c6a803f1bd42b5929307a5005e62e85ff18cd004e002808318f231d41528c76801b001413c400985b2096c055400580121bd40098017002a003400285150456009c633400d802e007c6344005802e00141388c64800b008400480130dee1cac37a8731001a0ec4002400d8042003400480150dee1bd400288af063e305c3258adc80431b8436f863124a61cc4370801300121f6c336801704da31c462e857f008e005c00980090fb631ac37b86f5114e1b4c6338c610bfe195c6264017802e002400987310fb600b42bf40178012005400986f5098212b42c78cfc801b002400a80130dee1b8436f86f905460034010925704da49a42498016804f12d42c78c6e802f009c24f84ad18cd0036019800d002e002400a802f18da00d62568cfa8067003400b8009002a228c017c00900261cc43ed802d914e13c200bc009002a004c3988c7f0afe31f42538c54801b003404282a3003e005a015c4b9004712c46364017801200540118017004f33dc25c8c688047002400987310afd007e0048015095a002400a84a518d9005e004802b264100360428009002a004c398857f001a12b463082a918b9003666082a919a9002600480130dee1cac37a86f9001a006400b8121007e320c62b815d0046323a00bc00d0032004c39886f9002e316c00f88bd18b2009c062401f802e003462d801900261cac37a8d53003e31640a98c6f0047175c2c64017801a005c00c827304e2126400987330df2008c6548cab0066007c6498035254a06ac017802d01be32da016c03d040a1bd41da8775223e0a4c659840100520d8c921802d195900d637c8731004d00ce3998c830352053445e8c928047003400c80130e6605440ab8023035222f46404023801a005c00c815d02a2036c13982710932004c37a87310df2007c6528c950b1a00f41da85c50ef61ef4011802781f206747de84f88047325c06d81850dbe1b9439986f50df24a940d58c91005e06cc0f383ef00520d8c1cc924305de009c64c401f8e661be445e825c80331bd401b4017801a1bd400b803718ca32c4399872b0e621be400c8157039a01ec07b8076802f003437a8cb10932004c632801701b629548e2808f0ef6051c02187bd193a061401981b4802f32c4399872b0e62319400c8157004601ea006c6e10dbe03ac00b8035008a0034308848319d618d4929826d0a2632fc6328cef050a33b2006c0eb002e1bd401a801f008e011427d8499182e0124006826d197e31943f6832903fe33bc2e293688093186c30b8ceb0a2a33ca022c045019d00d636f872b019601ba00fc6e10e624c8c37a80eb0dee1b7c39580cf003e11ac03140178dea09c42098029006a03ac36f86e50c46463400b81cb073100d6138803503da104c07586df0e561cc404a806f0e8239240f18080806b1bd4209802901d61b7c37284711d760e6200fc0cb0176056200cc01f1939004e0098019064e002401a40438dee1ccc39586f50e621be403f40358dbe1cac0ec40138032004c39892ba802700d409587d70032184429e86e100260cbc0748049090a4a1c138826d19de319463d8cbf19d6010c1b940498092005491d8cef097e3192009c6e10dbe004a01ac04900321bdc399872b0dea1cc437c804d0c32013c0e581cf03a2105424280291962327403e814b116a00d2027c5911131013600c872b0a110126024872b0db1012600c86e10dbe012405f8013819a004a024c0190dc21b7c39986f9009203ac13281f925aa033c24686348093009439585d6808b1b7c39582ef05e21cfa01ac12100f5007e63281511961006600c86f70dea0fe401240198dea003c60b801906520cac0048a55003e088c13d80492475007e18f86df0dca007c91d827318ba32e430d86171982331428a8317027e32541cc8151039632a200fc53d0dee1ccc39587310df209ec632800d0786186c8978ceb00f222fc03d401984e20ca417686f70e661cac37a87310df23194004801904d6007c017812300f6113c01a8c9d029a00de0078a54806b1ccc0a093190f9a032c2f94019865600240244015802a045400c8709004a1d443928f490166426c02f8c84802b2f3400c8fb7002a00d400c401580323bdc562801b165a006408a8b65066e1bd405983e524ba3c2c0328bd114761c1c3818611002a2bdc18183cd13be0a2c1f98281161a206c10681670bd642343f287fd247221c42a7836d06de03ec30d8eb9029a36a200ac01916ca005400c811500ca2f4418186f501663c2c51d870705162f3c181925d0bd642343f2887103b6088c2a7917b01f61fc412892b080332f4c007c025011e015c007804500961d2c023804f006e0374165871b07f200a400c804d00d63272007c047008a003c2f5835300a9003e0478047008a00dc00d800f080a2ccc5678c0f16120c0c38d804500c63c5412c824f0796021a030c6950bae144c3b984f4808b012c12b80470ce2011202bc08f015e000c02b859e808b19ec3a5869f008a0174195805a80af1d2c6818037046a023c05780030112167a025c0250e0e1c3c388804b00ae018460b8c1d0c8604e45e94061804a012c02b870f0dce01564a185bb12ae193460a404b804a1d2c00187070dbe012c02a807310fd0156383870f0096305c012800317fe1c4c59d871117e6)) (q (ReplayFast.packedGroup 5 0x1c1c7028ef7000d00060008060801b00041cf4009800201ca003c7510e0e3ec400e85d6800b003c60b40018002001458c40018032005c0088001000e1b0c37a8cb702ae00da003c001003e006400886f70df200343618c8d02420d6c03a40018fda00040138ccf003e005c009801500221b8437a8611250e001c0118c8d001216340b78d048047001492786f70df2048403a8185033e0a8c0118c7e804f0064361801080131bdc37a86f9007600241b1802903ea113a011c0391f061f9a010c00f1839007e002800104f9005e00b8019801e4b7200bc0110d8631b2009c001000a09e424c86f70026005c6338c6d24ae10cc2528c68802f008c009c4bf002600ac67c4013897e126401a86f70002333c00887310866229c92b937718fe330c3088728801b00040064011800a338c6318001198e493c00c80130eee1e0c8b4877500b2001466c8017190e056c0ab814d19ca32bc64d801f0042039c0288cdb05ca00446734021800a321c37b87330dea1be40d6803e803f00143708fc90082336c27f809319cd005e00286f90242061400b8f8518f1005e37c8121000a4a8c0cf80f7195e054464d4013800a1bdc37c8013076a1f9c0368cbd18f200ec6438cd900e201d2009c00505e6337437b8731093212f42538ce519be10cc45386290afe321c2048557029a326a003c001000a31b46678ce31986493c104914480031fb40038005000209bc66c4007800e00140008c6319c612fc3088cbd10261df413f885d005d001e002800118c6338c25f801501be184439987310d7a33a43158cdf098e001c1378cbd102600f43bb85e10f0633842758c7905a6005c009808a802f19a480c4007800a3364000c611002e000435f86c31a0e18ac67d84ad002a131c002924f004e00f41da85e10eee34043c184eb2001000600b8611003e126400082dd004209bc0178005249e184442c885f10461dfc03683b5000e009c66288770c563302010c00105ba184400b801f093233bc0198cf310b2217c31588230efe33ac4b2800710ed00063088017003e126413082650df22c3c002924f0dee0084013802d04fe00cc42d885f0fd21dfc18489650fce0a8c01d800080671264308800f0ca100b624c8005249e1bd4016802f8ca2193c37c843e805b216c3f4830b07de00a2013ccc304de33ba010c03d0156205c3be82270a6d007e37b8015005612b425f8cfb19f2486c31588a700a6341c63f801f1985005e37b8c6d0d86005c00a802b094a319c63488a7243618ac62a805318e2317400fc2dd0f95005e63686c30c22007c0078c6f093231b436180050dee1ccc37a87310df2194462788591046) (q (ReplayFast.packedGroup 2 0x1d2c00c804b0d0a1cf400e8000803f001c8828002803b03240184003804a000c00e400b844e45ec3fa87ef10ce457419a800a801b009400688d50d02075c00187490096095c02e828f00b603a40b0400f801e304200ec00f10fd006600789c6802f003c5884015801e2b5a009c00f16ed00460078c1a800f) (ReplayFast.packedGroup 1 0x25000e006c00b8025003e1d2c001800900260054006802100960004007863b001600141a980108003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35368 : (runProg 6 (evenMask 217) (s35368,get4 s35368 0) p35368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h68 h76 h84 h93 h102 h104 h106 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35368 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R Z7627 u111 111),(R u1 Z4 1)⟩,⟨(R Z810 u76 76),Z4696,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1637,(R (R Z5768 u42 42) u106 106),Z1637,Z1637⟩,⟨(R (R Z2585 u54 54) u58 58),Z6900,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3854,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,Z4985,Z1023,Z1023⟩,⟨Z1796,Z6102,Z1796,Z1796⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7061,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4236,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1191,Z5358,Z1191,Z1191⟩,⟨(R u7 Z1986 7),(R Z6654 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),(R Z7217 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z650 u93 93),Z4447,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1375,(R Z5569 u93 93),Z1375,Z1375⟩,⟨Z2273,(R (R Z6801 u68 68) u104 104),Z2273,Z2273⟩,⟨Z3372,(R Z7424 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3633,(R Z7675 u111 111),(R u65 Z23 65)⟩,⟨Z859,(R Z4778 u76 76),Z859,Z859⟩,⟨Z1656,Z5802,Z1656,Z1656⟩,⟨Z2651,Z6940,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z302 7),(R Z3982 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1075 u93 93),Z5037,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1822,Z6206,Z1822,Z1822⟩,⟨Z2854,Z7100,Z2854,Z2854⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z4284,(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨Z1222,Z5415,Z1222,Z1222⟩,⟨(R Z2052 u38 38),(R Z6731 u68 68),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3116,(R (R Z7254 u28 28) u111 111),Z3116,Z3116⟩⟩,⟨⟨Z690,(R (R Z4554 u42 42) u106 106),Z690,Z690⟩,⟨(R u84 Z1425 84),(R (R Z5612 u42 42) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R Z6824 u68 68) u104 104),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3428,(R Z7479 u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R Z7735 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z904 84),(R Z4844 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1703 65),Z5844,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2671 52),Z6978,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4022 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1116,Z5241,Z1116,Z1116⟩,⟨(R u52 Z1838 52),Z6374,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2888,(R (R Z7132 u28 28) u104 104),Z2888,Z2888⟩⟩,⟨⟨(R Z540 u76 76),Z4334,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u121 Z1277 121),Z5482,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,(R Z6751 u68 68),Z2198,Z2198⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7301,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4580 u42 42) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1542 126),Z5647,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2426 u63 63),(R Z6850 u68 68),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3488,Z7533,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3801,(R Z7782 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z947 84),(R Z4889 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1766,(R Z5982 u68 68),Z1766,Z1766⟩,⟨Z2748,Z7038,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4084 u42 42) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),Z5300,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1908,Z6510,Z1908,Z1908⟩,⟨(R u121 Z2951 121),Z7174,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z571 u28 28),(R (R (R Z4384 u42 42) u93 93) u106 106),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1340,(R Z5515 u93 93),Z1340,Z1340⟩,⟨(R Z2237 u111 111),(R Z6770 u68 68),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3320,(R Z7358 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z778,Z4627,Z778,Z778⟩,⟨(R Z1579 u63 63),Z5696,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2515 57),(R (R Z6878 u68 68) u111 111),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3531,(R Z7591 u28 28),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3596,Z7639,(R u1 Z10 1)⟩,⟨(R u1 Z823 1),Z4704,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1641,(R (R Z5772 u42 42) u106 106),Z1641,Z1641⟩,⟨(R Z2608 u116 116),Z6910,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R Z269 u38 38),Z3861,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1038,(R (R Z5012 u42 42) u106 106),Z1038,Z1038⟩,⟨Z1803,(R Z6130 u28 28),Z1803,Z1803⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7069,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z436,Z4254,Z436,Z436⟩,⟨(R Z1205 u20 20),(R (R Z5376 u42 42) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1993 7),(R Z6713 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),(R Z7222 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z654,Z4460,Z654,Z654⟩,⟨Z1384,(R Z5578 u93 93),Z1384,Z1384⟩,⟨(R Z2289 u106 106),(R (R Z6808 u28 28) u68 68),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3378,(R Z7449 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R Z7691 u28 28),(R u65 Z28 65)⟩,⟨(R Z885 u20 20),(R (R (R (R Z4816 u42 42) u76 76) u93 93) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1663 1),Z5808,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2657,Z6953,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z308 7),(R Z3990 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,Z5044,Z1082,Z1082⟩,⟨(R u52 Z1826 52),Z6294,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u127 Z2860 127),Z7107,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z493,Z4303,Z493,Z493⟩,⟨(R u84 Z1226 84),Z5435,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2056 u38 38),(R Z6736 u68 68),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R Z3123 u116 116),Z7266,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4562 u42 42) u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1433,Z5619,Z1433,Z1433⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z6832 u68 68),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3437,Z7492,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R Z7748 u28 28),(R u65 Z66 65)⟩,⟨Z908,(R (R (R Z4860 u42 42) u76 76) u106 106),Z908,Z908⟩,⟨(R Z1735 u38 38),Z5854,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2678 52),Z6986,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4032 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1123,Z5255,Z1123,Z1123⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6410 u28 28),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2913,Z7141,Z2913,Z2913⟩⟩,⟨⟨Z545,Z4350,Z545,Z545⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5486,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2207,(R Z6755 u68 68),Z2207,Z2207⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7314,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u71 Z736 71),Z4590,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1547 u93 93),(R (R Z5665 u42 42) u106 106),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2459,(R (R Z6858 u68 68) u104 104),Z2459,Z2459⟩,⟨Z3500,(R Z7552 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3809,(R Z7798 u104 104),(R Z162 u20 20)⟩,⟨Z961,(R Z4896 u76 76),Z961,Z961⟩,⟨Z1773,(R Z6002 u68 68),Z1773,Z1773⟩,⟨Z2761,Z7042,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z363 71),Z4092,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),Z5319,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z1956 102),Z6530,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u121 Z2956 121),Z7189,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z609,(R Z4402 u93 93),Z609,Z609⟩,⟨Z1361,(R Z5530 u93 93),Z1361,Z1361⟩,⟨(R Z2241 u111 111),(R Z6781 u68 68),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3326,(R Z7378 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z783,Z4638,Z783,Z783⟩,⟨(R u127 Z1597 127),Z5705,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2535 121),Z6887,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3547,(R Z7596 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3610,Z7653,(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z4736 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1646,(R (R Z5777 u42 42) u106 106),Z1646,Z1646⟩,⟨Z2613,Z6920,Z2613,Z2613⟩⟩,⟨⟨(R u102 Z286 102),Z3868,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1047,(R (R Z5016 u42 42) u106 106),Z1047,Z1047⟩,⟨Z1814,Z6170,Z1814,Z1814⟩,⟨Z2832,Z7075,Z2832,Z2832⟩⟩,⟨⟨Z452,Z4263,Z452,Z452⟩,⟨Z1210,(R (R Z5380 u42 42) u106 106),Z1210,Z1210⟩,⟨(R u71 Z2016 71),(R Z6719 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7235 u111 111),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4476 u42 42) u106 106),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1389,Z5592,Z1389,Z1389⟩,⟨(R Z2293 u76 76),(R Z6812 u68 68),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3386,Z7464,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,Z7706,(R u65 Z32 65)⟩,⟨(R u84 Z892 84),(R (R (R Z4828 u42 42) u76 76) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1675 1),Z5826,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2661 u116 116),Z6962,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3998 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5054,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u52 Z1830 52),(R Z6310 u28 28),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u127 Z2865 127),Z7112,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z503,(R Z4314 u93 93),Z503,Z503⟩,⟨Z1235,(R (R Z5466 u42 42) u106 106),Z1235,Z1235⟩,⟨(R u57 Z2102 57),(R Z6740 u68 68),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3204 126),(R Z7278 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z705,(R (R Z4567 u42 42) u106 106),Z705,Z705⟩,⟨Z1459,Z5635,Z1459,Z1459⟩,⟨Z2402,(R Z6838 u68 68),Z2402,Z2402⟩,⟨Z3446,Z7505,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R Z7753 u28 28),(R u65 Z70 65)⟩,⟨Z932,(R (R (R Z4864 u42 42) u76 76) u106 106),Z932,Z932⟩,⟨Z1741,Z5863,Z1741,Z1741⟩,⟨(R u52 (R Z2691 u20 20) 52),Z7003,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨Z334,(R Z4042 u76 76),Z334,Z334⟩,⟨Z1127,(R (R Z5272 u42 42) u106 106),Z1127,Z1127⟩,⟨(R Z1894 u38 38),Z6446,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2928 u104 104),Z7154,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z551,Z4359,Z551,Z551⟩,⟨Z1322,Z5491,Z1322,Z1322⟩,⟨Z2217,(R Z6760 u68 68),Z2217,Z2217⟩,⟨(R u126 Z3302 126),Z7326,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4602,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1556,(R (R Z5669 u42 42) u106 106),Z1556,Z1556⟩,⟨(R Z2479 u64 64),(R Z6865 u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3506,Z7569,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3824,(R Z7818 u104 104),(R Z166 u20 20)⟩,⟨(R u84 Z1001 84),(R (R Z4942 u42 42) u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1782,(R Z6026 u68 68),Z1782,Z1782⟩,⟨(R Z2769 u125 125),Z7047,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4196,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),(R Z5334 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z6554 u28 28),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u121 Z2963 121),Z7195,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z623,(R Z4411 u93 93),Z623,Z623⟩,⟨(R Z1365 u28 28),(R (R (R Z5546 u42 42) u93 93) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2249,(R Z6787 u68 68),Z2249,Z2249⟩,⟨Z3339,Z7398,Z3339,Z3339⟩⟩,⟨⟨Z798,Z4668,Z798,Z798⟩,⟨Z1614,(R (R Z5758 u42 42) u106 106),Z1614,Z1614⟩,⟨(R u121 Z2544 121),(R Z6891 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3564,Z7612,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R Z7668 u104 104),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z4745 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1652,(R (R Z5783 u42 42) u106 106),Z1652,Z1652⟩,⟨(R u52 Z2621 52),Z6928,(R u52 Z2621 52),(R u52 Z2621 52)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z3935 u42 42) u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1070 u93 93),Z5023,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1818,Z6186,Z1818,Z1818⟩,⟨(R Z2850 u63 63),Z7084,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z472,(R (R Z4275 u42 42) u106 106),Z472,Z472⟩,⟨Z1217,Z5405,Z1217,Z1217⟩,⟨Z2036,(R Z6725 u68 68),Z2036,Z2036⟩,⟨(R u121 Z3060 121),(R Z7250 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z680,Z4496,Z680,Z680⟩,⟨Z1393,(R (R Z5608 u42 42) u106 106),Z1393,Z1393⟩,⟨(R u46 Z2304 46),(R (R Z6819 u28 28) u68 68),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3422,(R Z7474 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,Z7719,(R u1 Z36 1)⟩,⟨Z899,(R Z4836 u76 76),Z899,Z899⟩,⟨(R u65 Z1695 65),Z5838,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,Z6971,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4012 u42 42) u76 76) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1106,(R (R Z5212 u42 42) u106 106),Z1106,Z1106⟩,⟨(R u52 Z1834 52),Z6350,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2874,Z7121,Z2874,Z2874⟩⟩,⟨⟨Z531,Z4324,Z531,Z531⟩,⟨(R u121 Z1265 121),(R (R Z5470 u42 42) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),(R Z6744 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 Z3246 127),Z7293,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4575 u42 42) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5640,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2408,(R (R (R Z6843 u28 28) u68 68) u104 104),Z2408,Z2408⟩,⟨Z3470,Z7513,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3793,(R (R Z7763 u28 28) u111 111),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z941 u20 20),(R Z4874 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1754,(R Z5962 u68 68),Z1754,Z1754⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7022 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4064,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),Z5279,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1900 102),(R Z6494 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2941 57),(R Z7160 u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z559,(R Z4371 u93 93),Z559,Z559⟩,⟨Z1336,Z5500,Z1336,Z1336⟩,⟨Z2225,(R Z6766 u68 68),Z2225,Z2225⟩,⟨(R u126 Z3306 126),Z7337,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z771,Z4614,Z771,Z771⟩,⟨Z1565,Z5685,Z1565,Z1565⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z6870 u68 68),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3522,Z7582,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3833,(R Z7831 u111 111),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z4960,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1791,Z6058,Z1791,Z1791⟩,⟨(R u126 Z2803 126),Z7054,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4204,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),(R (R Z5342 u42 42) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z6610 u104 104),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7202,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z638,(R (R Z4430 u42 42) u106 106),Z638,Z638⟩,⟨Z1370,(R Z5553 u93 93),Z1370,Z1370⟩,⟨Z2259,(R Z6795 u68 68),Z2259,Z2259⟩,⟨Z3353,Z7415,Z3353,Z3353⟩⟩,⟨⟨(R Z805 u76 76),Z4683,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5763 u42 42) u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),Z6895,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3572,Z7619,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,Z7634,(R u1 Z5 1)⟩,⟨Z811,Z4698,Z811,Z811⟩,⟨Z1638,(R (R Z5769 u42 42) u106 106),Z1638,Z1638⟩,⟨Z2596,Z6901,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3858,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1025,Z4986,Z1025,Z1025⟩,⟨Z1797,Z6110,Z1797,Z1797⟩,⟨(R u126 Z2813 126),Z7062,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4243,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1197,Z5360,Z1197,Z1197⟩,⟨(R u7 Z1987 7),(R Z6662 u111 111),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),Z7218,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z651 u93 93),Z4450,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1376,(R Z5572 u93 93),Z1376,Z1376⟩,⟨Z2274,(R (R Z6803 u68 68) u111 111),Z2274,Z2274⟩,⟨Z3373,Z7428,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,Z7677,(R u65 Z25 65)⟩,⟨Z864,(R Z4780 u76 76),Z864,Z864⟩,⟨Z1657,Z5803,Z1657,Z1657⟩,⟨Z2652,Z6942,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z304 7),(R Z3984 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,Z5040,Z1076,Z1076⟩,⟨Z1823,Z6210,Z1823,Z1823⟩,⟨Z2855,Z7101,Z2855,Z2855⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4288,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1223,(R (R (R Z5421 u42 42) u93 93) u106 106),Z1223,Z1223⟩,⟨(R Z2053 u38 38),(R Z6732 u68 68),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z3118 u116 116),Z7258,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z692,(R (R Z4555 u42 42) u106 106),Z692,Z692⟩,⟨Z1427,(R (R Z5613 u42 42) u106 106),Z1427,Z1427⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R Z6826 u68 68) u111 111),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3430,(R Z7483 u111 111),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3750,(R Z7737 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z905 84),(R Z4846 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1704 65),Z5845,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2672 52),Z6981,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4026 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1118,Z5244,Z1118,Z1118⟩,⟨Z1846,(R Z6382 u104 104),Z1846,Z1846⟩,⟨(R u52 Z2897 52),(R Z7133 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R Z541 u76 76),Z4338,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1282 u93 93),Z5483,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2200,(R Z6752 u68 68),Z2200,Z2200⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7303,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4582 u42 42) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1544 126),Z5650,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2427 u63 63),(R (R Z6851 u68 68) u104 104),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3489,Z7540,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3803,Z7783,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),(R Z4891 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1768,(R Z5986 u68 68),Z1768,Z1768⟩,⟨Z2755,Z7039,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z343 7),Z4086,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),Z5304,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1909,(R Z6514 u104 104),Z1909,Z1909⟩,⟨(R u121 Z2952 121),Z7176,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4386 u93 93),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1341,(R Z5518 u93 93),Z1341,Z1341⟩,⟨(R Z2238 u111 111),(R Z6772 u68 68),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3321,Z7364,Z3321,Z3321⟩⟩,⟨⟨Z779,Z4628,Z779,Z779⟩,⟨(R u127 Z1586 127),Z5698,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u57 Z2518 57),Z6884,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,(R (R Z7592 u28 28) u104 104),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3606,Z7642,(R u1 Z12 1)⟩,⟨(R u1 Z825 1),Z4716,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1642,(R (R Z5774 u42 42) u106 106),Z1642,Z1642⟩,⟨(R Z2610 u116 116),Z6911,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3863,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1041,(R (R Z5013 u42 42) u106 106),Z1041,Z1041⟩,⟨Z1805,Z6146,Z1805,Z1805⟩,⟨Z2825,Z7070,Z2825,Z2825⟩⟩,⟨⟨Z440,Z4255,Z440,Z440⟩,⟨(R Z1207 u20 20),(R (R Z5377 u42 42) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1995 7),(R Z6715 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3047 121),Z7227,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u46 Z656 46),Z4462,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1385,(R Z5579 u93 93),Z1385,Z1385⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6809 u68 68),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3382,Z7454,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R (R Z7692 u28 28) u104 104),(R u65 Z29 65)⟩,⟨(R Z887 u20 20),(R (R Z4819 u76 76) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1666 1),Z5809,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2658,Z6955,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z309 7),(R Z3992 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,Z5045,Z1088,Z1088⟩,⟨Z1827,Z6298,Z1827,Z1827⟩,⟨(R u127 Z2862 127),(R Z7108 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z497,Z4304,Z497,Z497⟩,⟨(R u84 Z1227 84),Z5440,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2083,(R Z6737 u68 68),Z2083,Z2083⟩,⟨(R u126 Z3200 126),(R Z7273 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4564 u42 42) u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u84 Z1435 84),Z5622,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6833 u68 68),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3441,Z7495,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3757,(R (R Z7749 u28 28) u104 104),(R u65 Z67 65)⟩,⟨Z910,(R (R (R Z4861 u42 42) u76 76) u106 106),Z910,Z910⟩,⟨(R (R Z1737 u38 38) u42 42),Z5855,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u52 Z2680 52),Z6988,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4036 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1124,(R (R Z5269 u42 42) u106 106),Z1124,Z1124⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z6422,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R (R Z2925 u104 104) u116 116),Z7146,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z547,Z4352,Z547,Z547⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5488,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2210,(R Z6757 u68 68),Z2210,Z2210⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7320,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z739 71),Z4594,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1553,(R (R Z5666 u42 42) u106 106),Z1553,Z1553⟩,⟨Z2461,(R Z6859 u68 68),Z2461,Z2461⟩,⟨Z3501,(R Z7554 u111 111),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z163,Z3818,Z7799,Z163⟩,⟨Z969,(R Z4898 u76 76),Z969,Z969⟩,⟨Z1776,(R Z6006 u68 68),Z1776,Z1776⟩,⟨Z2764,(R Z7043 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z368 71),Z4100,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),Z5320,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z1957 102),(R Z6542 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2957 121),Z7190,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z615,(R Z4404 u93 93),Z615,Z615⟩,⟨(R Z1362 u28 28),(R (R (R Z5543 u42 42) u93 93) u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2242,(R (R Z6783 u28 28) u68 68),Z2242,Z2242⟩,⟨Z3328,(R Z7383 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z787,Z4644,Z787,Z787⟩,⟨(R u127 Z1598 127),(R (R Z5754 u42 42) u106 106),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2538 121),Z6888,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3550,Z7598,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,Z7654,(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R (R Z4737 u76 76) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1649,(R (R Z5779 u42 42) u106 106),Z1649,Z1649⟩,⟨(R u52 Z2616 52),Z6921,(R u52 Z2616 52),(R u52 Z2616 52)⟩⟩,⟨⟨Z287,Z3875,Z287,Z287⟩,⟨Z1049,(R (R Z5017 u42 42) u106 106),Z1049,Z1049⟩,⟨Z1815,Z6174,Z1815,Z1815⟩,⟨(R Z2846 u63 63),Z7076,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z454,Z4264,Z454,Z454⟩,⟨Z1212,Z5384,Z1212,Z1212⟩,⟨(R u71 Z2019 71),(R Z6720 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7239,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z663,Z4478,Z663,Z663⟩,⟨Z1390,Z5593,Z1390,Z1390⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6813 u68 68) u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3388,Z7468,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3670,Z7712,(R u65 Z33 65)⟩,⟨(R u84 Z894 84),(R Z4832 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1689 65),Z5829,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2662 u116 116),Z6964,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4002 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5198 u42 42) u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1831,Z6314,Z1831,Z1831⟩,⟨(R u127 Z2866 127),Z7114,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z514,(R Z4316 u93 93),Z514,Z514⟩,⟨(R u57 Z1239 57),(R (R Z5467 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),(R Z6741 u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3206 126),Z7279,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4568 u42 42) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1461,Z5636,Z1461,Z1461⟩,⟨Z2403,(R (R Z6840 u28 28) u68 68),Z2403,Z2403⟩,⟨Z3447,Z7506,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R (R Z7754 u28 28) u104 104),(R u65 Z71 65)⟩,⟨Z935,(R (R (R Z4865 u42 42) u76 76) u106 106),Z935,Z935⟩,⟨(R u102 Z1744 102),Z5866,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u52 (R Z2692 u20 20) 52),Z7010,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4044 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1128,(R (R Z5273 u42 42) u106 106),Z1128,Z1128⟩,⟨(R Z1895 u38 38),Z6450,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7155 u111 111),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z553,Z4360,Z553,Z553⟩,⟨Z1325,Z5494,Z1325,Z1325⟩,⟨Z2219,(R (R Z6761 u68 68) u111 111),Z2219,Z2219⟩,⟨(R u126 Z3303 126),Z7332,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z754 u111 111),Z4604,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1558,(R (R Z5670 u42 42) u106 106),Z1558,Z1558⟩,⟨Z2499,(R (R Z6866 u68 68) u111 111),Z2499,Z2499⟩,⟨Z3517,Z7572,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z194,Z3825,(R Z7820 u111 111),Z194⟩,⟨(R u84 Z1007 84),Z4947,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1787,Z6030,Z1787,Z1787⟩,⟨(R Z2770 u125 125),(R Z7048 u104 104),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4198 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R Z5335 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z6566 u28 28),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7196,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z625,(R Z4416 u93 93),Z625,Z625⟩,⟨(R Z1366 u28 28),(R (R (R Z5547 u42 42) u93 93) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2250,(R Z6789 u68 68),Z2250,Z2250⟩,⟨Z3341,Z7405,Z3341,Z3341⟩⟩,⟨⟨Z799,Z4674,Z799,Z799⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5759 u42 42) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6892,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3566,(R Z7613 u104 104),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,Z7672,(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R Z4746 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1653,(R (R Z5784 u42 42) u106 106),Z1653,Z1653⟩,⟨(R u52 Z2623 52),Z6934,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u102 Z292 102),Z3939,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1072,Z5027,Z1072,Z1072⟩,⟨Z1819,Z6190,Z1819,Z1819⟩,⟨(R Z2851 u63 63),Z7089,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z483,(R (R Z4276 u42 42) u106 106),Z483,Z483⟩,⟨(R u84 Z1219 84),Z5406,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2038,(R (R Z6726 u68 68) u104 104),Z2038,Z2038⟩,⟨Z3071,(R Z7251 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z681,Z4504,Z681,Z681⟩,⟨Z1421,(R (R Z5609 u42 42) u106 106),Z1421,Z1421⟩,⟨Z2308,(R Z6820 u68 68),Z2308,Z2308⟩,⟨Z3424,Z7475,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3692,(R Z7720 u111 111),(R u1 Z37 1)⟩,⟨(R u84 Z901 84),(R (R (R Z4839 u42 42) u76 76) u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1698 65),Z5839,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2667 52),Z6973,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4014 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1107,Z5214,Z1107,Z1107⟩,⟨(R u52 Z1835 52),Z6354,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2878,Z7122,Z2878,Z2878⟩⟩,⟨⟨Z532,(R (R Z4330 u42 42) u106 106),Z532,Z532⟩,⟨(R u121 Z1270 121),(R (R Z5471 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),(R (R Z6745 u68 68) u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z3255 127),Z7295,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4577 u42 42) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5641,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2412,(R (R Z6844 u28 28) u68 68),Z2412,Z2412⟩,⟨Z3471,Z7516,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3795,Z7770,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),(R Z4883 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1757 102),(R Z5970 u68 68),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7023,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4068 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),Z5292,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1902 102),Z6498,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2947 57),Z7162,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z561,(R Z4376 u93 93),Z561,Z561⟩,⟨Z1337,Z5501,Z1337,Z1337⟩,⟨Z2230,(R Z6767 u68 68),Z2230,Z2230⟩,⟨Z3317,Z7344,Z3317,Z3317⟩⟩,⟨⟨Z774,Z4615,Z774,Z774⟩,⟨Z1574,Z5690,Z1574,Z1574⟩,⟨Z2507,(R (R Z6871 u68 68) u111 111),Z2507,Z2507⟩,⟨Z3524,(R Z7588 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3835,(R Z7833 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R (R Z4969 u42 42) u93 93) u106 106),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1792,(R Z6062 u28 28),Z1792,Z1792⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7056,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4215 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),Z5346,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1977,(R Z6634 u104 104),Z1977,Z1977⟩,⟨Z3018,Z7203,Z3018,Z3018⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4431 u42 42) u106 106),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1372,(R Z5563 u93 93),Z1372,Z1372⟩,⟨Z2260,(R Z6797 u68 68),Z2260,Z2260⟩,⟨Z3355,Z7416,Z3355,Z3355⟩⟩,⟨⟨(R Z806 u76 76),Z4684,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1633,(R (R Z5764 u42 42) u106 106),Z1633,Z1633⟩,⟨Z2556,(R Z6896 u104 104),Z2556,Z2556⟩,⟨Z3574,(R Z7620 u111 111),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,Z7636,(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z4700,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1639,(R (R Z5770 u42 42) u106 106),Z1639,Z1639⟩,⟨Z2605,Z6905,Z2605,Z2605⟩⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,⟨Z1028,Z4989,Z1028,Z1028⟩,⟨Z1799,Z6122,Z1799,Z1799⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7064,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4246,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1202,(R (R Z5374 u42 42) u106 106),Z1202,Z1202⟩,⟨(R u7 Z1990 7),(R Z6674 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),Z7220,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z652,Z4452,Z652,Z652⟩,⟨Z1379,(R Z5574 u93 93),Z1379,Z1379⟩,⟨Z2276,(R Z6805 u68 68),Z2276,Z2276⟩,⟨Z3375,Z7438,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,Z7684,(R u65 Z26 65)⟩,⟨Z873,(R Z4793 u76 76),Z873,Z873⟩,⟨Z1658,Z5804,Z1658,Z1658⟩,⟨Z2655,Z6947,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z305 7),(R Z3986 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,Z5042,Z1077,Z1077⟩,⟨(R u52 Z1824 52),Z6218,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u127 Z2856 127),Z7103,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z491 u106 106),Z4292,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1224,(R Z5423 u93 93),Z1224,Z1224⟩,⟨(R Z2054 u38 38),(R Z6733 u68 68),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z3119 u116 116),Z7259,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z695,(R (R Z4558 u42 42) u106 106),Z695,Z695⟩,⟨(R u84 Z1429 84),(R (R Z5614 u42 42) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z6828 u68 68),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3433,Z7489,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3752,(R (R Z7743 u28 28) u104 104),(R u1 Z42 1)⟩,⟨(R u84 Z906 84),(R Z4847 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1706,Z5850,Z1706,Z1706⟩,⟨(R u52 Z2674 52),(R Z6982 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4028 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1119,(R (R Z5248 u42 42) u106 106),Z1119,Z1119⟩,⟨(R (R Z1865 u104 104) u116 116),Z6398,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7134 u28 28) u111 111),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z543 u76 76),Z4347,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1288,Z5484,Z1288,Z1288⟩,⟨Z2204,(R Z6753 u68 68),Z2204,Z2204⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7308,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4583 u42 42) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1545 126),(R (R Z5663 u42 42) u106 106),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2454,(R Z6856 u68 68),Z2454,Z2454⟩,⟨Z3491,Z7546,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3805,(R Z7784 u111 111),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),(R Z4892 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1770,(R (R Z5990 u28 28) u68 68),Z1770,Z1770⟩,⟨Z2757,Z7040,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z344 7),Z4088,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),Z5310,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1911,Z6518,Z1911,Z1911⟩,⟨(R u121 Z2953 121),Z7182,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z599,(R Z4398 u93 93),Z599,Z599⟩,⟨Z1355,(R (R (R Z5522 u42 42) u93 93) u106 106),Z1355,Z1355⟩,⟨Z2239,(R Z6773 u68 68),Z2239,Z2239⟩,⟨Z3322,Z7371,Z3322,Z3322⟩⟩,⟨⟨Z780,Z4630,Z780,Z780⟩,⟨(R u127 Z1588 127),Z5699,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u57 Z2521 57),Z6885,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3545,(R Z7593 u28 28),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3608,(R Z7646 u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),Z4722,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1643,(R (R Z5775 u42 42) u106 106),Z1643,Z1643⟩,⟨Z2611,Z6917,Z2611,Z2611⟩⟩,⟨⟨(R Z271 u38 38),Z3864,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1044,(R (R Z5014 u42 42) u106 106),Z1044,Z1044⟩,⟨Z1808,(R Z6150 u104 104),Z1808,Z1808⟩,⟨Z2826,(R Z7072 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z441,Z4256,Z441,Z441⟩,⟨(R Z1208 u20 20),(R (R Z5378 u42 42) u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1996 7),(R Z6717 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),Z7231,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z657,Z4464,Z657,Z657⟩,⟨Z1387,(R Z5584 u93 93),Z1387,Z1387⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6810 u68 68),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3384,Z7455,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z7698,(R u65 Z30 65)⟩,⟨(R Z888 u20 20),(R (R Z4820 u76 76) u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u1 Z1672 1),Z5814,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,Z6959,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3994 u76 76) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1097 u30 30),Z5048,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u52 Z1828 52),Z6302,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2863,Z7109,Z2863,Z2863⟩⟩,⟨⟨Z499,Z4306,Z499,Z499⟩,⟨Z1228,(R (R Z5444 u42 42) u106 106),Z1228,Z1228⟩,⟨(R u57 Z2095 57),(R (R Z6738 u28 28) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3201 126),Z7274,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4565 u42 42) u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u84 Z1438 84),Z5629,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z6834 u68 68) u104 104),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3443,Z7501,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R Z7750 u28 28),(R u65 Z68 65)⟩,⟨Z915,(R (R (R Z4862 u42 42) u76 76) u106 106),Z915,Z915⟩,⟨(R (R Z1738 u38 38) u42 42),Z5858,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u52 Z2683 52),(R Z6995 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4038 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1125,(R (R Z5270 u42 42) u106 106),Z1125,Z1125⟩,⟨Z1871,Z6426,Z1871,Z1871⟩,⟨(R Z2926 u116 116),Z7152,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z548,Z4356,Z548,Z548⟩,⟨(R (R Z1312 u28 28) u58 58),Z5489,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2212,(R Z6758 u68 68),Z2212,Z2212⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7322 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u71 Z742 71),Z4598,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1554,(R (R Z5667 u42 42) u106 106),Z1554,Z1554⟩,⟨Z2463,(R Z6863 u68 68),Z2463,Z2463⟩,⟨Z3503,Z7567,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3822,(R Z7803 u104 104),(R Z164 u20 20)⟩,⟨(R u84 Z997 84),(R Z4901 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1777,(R (R Z6010 u68 68) u104 104),Z1777,Z1777⟩,⟨(R Z2766 u125 125),Z7044,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4108,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u71 Z1161 71),Z5322,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z1960 102),(R Z6546 u28 28),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z2961 121),Z7191,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z620,(R Z4406 u93 93),Z620,Z620⟩,⟨(R Z1363 u28 28),(R (R (R Z5544 u42 42) u93 93) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2247,(R Z6784 u68 68),Z2247,Z2247⟩,⟨Z3333,Z7384,Z3333,Z3333⟩⟩,⟨⟨Z788,Z4660,Z788,Z788⟩,⟨(R Z1600 u93 93),(R (R Z5755 u42 42) u106 106),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2541 121),Z6889,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3551,Z7599,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,Z7661,(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z4738 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1650,(R (R Z5780 u42 42) u106 106),Z1650,Z1650⟩,⟨(R u52 Z2619 52),Z6925,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u102 Z288 102),Z3881,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1053,(R (R Z5018 u42 42) u106 106),Z1053,Z1053⟩,⟨Z1816,Z6178,Z1816,Z1816⟩,⟨Z2848,Z7078,Z2848,Z2848⟩⟩,⟨⟨Z461,Z4268,Z461,Z461⟩,⟨(R u84 Z1213 84),Z5398,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2022 71),(R Z6722 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3058 121),Z7242,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u46 Z665 46),Z4486,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1391,Z5594,Z1391,Z1391⟩,⟨Z2295,(R (R Z6815 u68 68) u111 111),Z2295,Z2295⟩,⟨Z3390,(R Z7469 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R Z7713 u104 104),(R u65 Z34 65)⟩,⟨Z895,(R Z4834 u76 76),Z895,Z895⟩,⟨(R u65 Z1692 65),Z5830,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2663 u116 116),Z6965,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4010 u42 42) u76 76) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,Z5202,Z1103,Z1103⟩,⟨(R u52 Z1832 52),Z6326,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u127 Z2868 127),(R Z7118 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z515,Z4318,Z515,Z515⟩,⟨(R u57 Z1242 57),(R (R Z5468 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),(R Z6742 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3208 126),(R Z7280 u111 111),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4570 u42 42) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1464,Z5638,Z1464,Z1464⟩,⟨Z2405,(R (R Z6841 u28 28) u68 68),Z2405,Z2405⟩,⟨Z3449,Z7508,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3780,(R Z7755 u28 28),(R Z87 u68 68)⟩,⟨(R Z938 u20 20),(R (R (R Z4866 u42 42) u76 76) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1750 102),(R Z5954 u68 68),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2719,Z7016,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z336 7),Z4060,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,(R (R Z5274 u42 42) u106 106),Z1129,Z1129⟩,⟨Z1897,Z6466,Z1897,Z1897⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7158 u104 104),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z555,Z4362,Z555,Z555⟩,⟨Z1326,Z5496,Z1326,Z1326⟩,⟨Z2223,(R Z6764 u68 68),Z2223,Z2223⟩,⟨(R u126 Z3304 126),(R Z7333 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z758,Z4610,Z758,Z758⟩,⟨Z1559,Z5675,Z1559,Z1559⟩,⟨(R (R (R Z2501 u104 104) u110 110) u111 111),(R Z6868 u68 68),(R (R (R Z2501 u104 104) u110 110) u111 111),(R (R (R Z2501 u104 104) u110 110) u111 111)⟩,⟨Z3519,Z7577,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3827,(R Z7823 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z4950,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1788,Z6046,Z1788,Z1788⟩,⟨(R Z2771 u125 125),Z7049,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4199 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R Z5336 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z6578,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7198,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z629,Z4422,Z629,Z629⟩,⟨Z1368,(R (R (R Z5548 u42 42) u93 93) u106 106),Z1368,Z1368⟩,⟨Z2251,(R Z6793 u68 68),Z2251,Z2251⟩,⟨Z3351,Z7407,Z3351,Z3351⟩⟩,⟨⟨Z800,Z4676,Z800,Z800⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5761 u42 42) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6893,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3568,(R Z7615 u111 111),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R Z7673 u104 104),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z4748 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1654,(R (R Z5786 u42 42) u106 106),Z1654,Z1654⟩,⟨Z2629,Z6937,Z2629,Z2629⟩⟩,⟨⟨(R u102 Z293 102),Z3947,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1073 u93 93),Z5034,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1820,(R Z6194 u28 28),Z1820,Z1820⟩,⟨Z2852,Z7095,Z2852,Z2852⟩⟩,⟨⟨(R Z487 u76 76),Z4278,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u84 Z1220 84),Z5409,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2047,(R (R Z6728 u68 68) u111 111),Z2047,Z2047⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7252 u28 28) u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z683,Z4506,Z683,Z683⟩,⟨(R u84 Z1422 84),(R (R Z5610 u42 42) u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2310,(R Z6822 u68 68),Z2310,Z2310⟩,⟨Z3425,(R Z7476 u111 111),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3694,Z7722,(R u1 Z38 1)⟩,⟨(R u84 Z902 84),(R Z4840 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1700 65),Z5840,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2668 52),Z6975,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4018 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1112,(R (R (R Z5225 u42 42) u93 93) u106 106),Z1112,Z1112⟩,⟨Z1836,Z6358,Z1836,Z1836⟩,⟨(R u52 Z2884 52),(R Z7130 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z535,(R (R Z4331 u42 42) u106 106),Z535,Z535⟩,⟨(R u121 Z1271 121),Z5476,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,(R Z6748 u68 68),Z2189,Z2189⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7296,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4578 u42 42) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1539 126),Z5644,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2423,(R (R (R Z6845 u28 28) u68 68) u111 111),Z2423,Z2423⟩,⟨Z3472,Z7518,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3799,Z7776,(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,(R Z4884 u76 76),Z943,Z943⟩,⟨(R Z1762 u106 106),(R Z5974 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7024 u111 111),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4082 u42 42) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),Z5298,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1903 102),Z6502,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7163 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z564,(R (R (R Z4382 u42 42) u93 93) u106 106),Z564,Z564⟩,⟨Z1338,Z5506,Z1338,Z1338⟩,⟨Z2235,(R Z6768 u68 68),Z2235,Z2235⟩,⟨Z3318,Z7347,Z3318,Z3318⟩⟩,⟨⟨Z775,Z4616,Z775,Z775⟩,⟨(R Z1577 u63 63),Z5693,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u57 Z2509 57),(R Z6873 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3527,(R Z7589 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3837,(R (R Z7834 u104 104) u111 111),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R Z4977 u93 93),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1793,Z6074,Z1793,Z1793⟩,⟨(R u126 Z2807 126),Z7057,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4216 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),Z5347,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1981 7),Z6638,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),Z7208,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z647,(R (R Z4432 u42 42) u106 106),Z647,Z647⟩,⟨Z1373,(R Z5566 u93 93),Z1373,Z1373⟩,⟨Z2261,(R Z6799 u68 68),Z2261,Z2261⟩,⟨Z3357,Z7417,Z3357,Z3357⟩⟩,⟨⟨(R Z807 u76 76),Z4686,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1634,(R (R Z5765 u42 42) u106 106),Z1634,Z1634⟩,⟨Z2560,Z6897,Z2560,Z2560⟩,⟨Z3575,Z7622,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3594,Z7637,(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z4702,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1640,(R (R Z5771 u42 42) u106 106),Z1640,Z1640⟩,⟨(R Z2607 u116 116),(R Z6907 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z268,Z3860,Z268,Z268⟩,⟨Z1032,(R (R Z4992 u42 42) u106 106),Z1032,Z1032⟩,⟨Z1802,Z6126,Z1802,Z1802⟩,⟨(R u126 Z2816 126),Z7068,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4248,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1203 u20 20),(R (R Z5375 u42 42) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1992 7),(R Z6686 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7221,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z653,Z4458,Z653,Z653⟩,⟨Z1381,(R Z5575 u93 93),Z1381,Z1381⟩,⟨Z2285,(R Z6806 u68 68),Z2285,Z2285⟩,⟨Z3376,(R Z7447 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R Z7690 u28 28),(R u65 Z27 65)⟩,⟨Z882,(R (R (R Z4803 u42 42) u76 76) u106 106),Z882,Z882⟩,⟨Z1659,Z5805,Z1659,Z1659⟩,⟨Z2656,Z6950,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z306 7),(R Z3988 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,Z5043,Z1079,Z1079⟩,⟨Z1825,Z6270,Z1825,Z1825⟩,⟨(R u127 Z2859 127),(R Z7104 u111 111),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),Z4300,(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R u84 Z1225 84),(R (R Z5433 u42 42) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2055,(R Z6734 u68 68),Z2055,Z2055⟩,⟨Z3120,Z7265,Z3120,Z3120⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4560 u42 42) u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u84 Z1431 84),(R (R Z5615 u42 42) u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6830 u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3434,(R Z7491 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3754,(R Z7744 u28 28),(R u1 Z43 1)⟩,⟨Z907,(R (R (R Z4859 u42 42) u76 76) u106 106),Z907,Z907⟩,⟨Z1712,Z5853,Z1712,Z1712⟩,⟨(R u52 Z2677 52),Z6983,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4030 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1121,Z5253,Z1121,Z1121⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6406,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2908,Z7139,Z2908,Z2908⟩⟩,⟨⟨(R Z544 u76 76),Z4348,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1296,Z5485,Z1296,Z1296⟩,⟨Z2206,(R (R Z6754 u28 28) u68 68),Z2206,Z2206⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7309,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4584 u42 42) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1546 126),(R (R Z5664 u42 42) u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u46 Z2458 46),(R Z6857 u68 68),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3498,(R Z7547 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z156,Z3806,Z7786,Z156⟩,⟨Z958,(R Z4895 u76 76),Z958,Z958⟩,⟨Z1771,(R Z5998 u68 68),Z1771,Z1771⟩,⟨Z2758,Z7041,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z362 71),Z4090,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),(R (R Z5317 u42 42) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1923,(R Z6522 u111 111),Z1923,Z1923⟩,⟨(R u121 Z2955 121),Z7188,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z602,(R Z4399 u93 93),Z602,Z602⟩,⟨Z1358,(R Z5529 u93 93),Z1358,Z1358⟩,⟨(R Z2240 u111 111),(R Z6780 u68 68),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3325,Z7377,Z3325,Z3325⟩⟩,⟨⟨Z782,Z4636,Z782,Z782⟩,⟨(R u127 Z1589 127),Z5700,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u57 Z2524 57),Z6886,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3546,(R (R Z7594 u28 28) u111 111),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3609,(R Z7648 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4724,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1644,(R (R Z5776 u42 42) u106 106),Z1644,Z1644⟩,⟨(R Z2612 u116 116),Z6918,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z284,Z3866,Z284,Z284⟩,⟨Z1046,(R (R Z5015 u42 42) u106 106),Z1046,Z1046⟩,⟨Z1813,Z6154,Z1813,Z1813⟩,⟨Z2828,Z7073,Z2828,Z2828⟩⟩,⟨⟨Z443,Z4262,Z443,Z443⟩,⟨(R u84 Z1209 84),(R (R Z5379 u42 42) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1997 7),(R Z6718 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7232,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4474 u42 42) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1388,(R (R Z5588 u42 42) u106 106),Z1388,Z1388⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6811 u68 68),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3385,Z7462,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,Z7699,(R u65 Z31 65)⟩,⟨(R u84 Z891 84),(R (R Z4822 u76 76) u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1674 1),Z5821,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2660 u116 116),(R Z6961 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3996 u76 76) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5049,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1829,Z6306,Z1829,Z1829⟩,⟨Z2864,Z7111,Z2864,Z2864⟩⟩,⟨⟨Z500,Z4308,Z500,Z500⟩,⟨Z1232,(R (R Z5465 u42 42) u106 106),Z1232,Z1232⟩,⟨(R u57 Z2097 57),(R Z6739 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3203 126),(R Z7275 u111 111),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4566 u42 42) u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1443 u76 76),Z5632,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z6836 u68 68) u111 111),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3445,Z7503,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R (R Z7751 u28 28) u111 111),(R u65 Z69 65)⟩,⟨Z917,(R (R (R Z4863 u42 42) u76 76) u106 106),Z917,Z917⟩,⟨(R u102 Z1739 102),Z5860,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u52 (R Z2689 u20 20) 52),(R (R Z6996 u28 28) u104 104),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4040 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1126,(R (R Z5271 u42 42) u106 106),Z1126,Z1126⟩,⟨(R Z1893 u38 38),(R Z6430 u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7153 u104 104),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z550,Z4358,Z550,Z550⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5490,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2213,(R (R Z6759 u68 68) u104 104),Z2213,Z2213⟩,⟨(R u126 Z3301 126),Z7323,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4600,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1555,(R (R Z5668 u42 42) u106 106),Z1555,Z1555⟩,⟨(R u46 Z2469 46),(R (R Z6864 u68 68) u104 104),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3505,(R Z7568 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3823,(R Z7808 u104 104),(R Z165 u20 20)⟩,⟨(R u84 Z998 84),(R (R Z4927 u42 42) u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1779,(R Z6014 u68 68),Z1779,Z1779⟩,⟨(R Z2767 u125 125),Z7046,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z387,Z4114,Z387,Z387⟩,⟨(R u71 Z1163 71),(R (R (R Z5330 u42 42) u93 93) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z1969 102),(R (R Z6550 u28 28) u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z2962 121),(R Z7192 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z621,(R Z4410 u93 93),Z621,Z621⟩,⟨(R Z1364 u28 28),(R (R (R Z5545 u42 42) u93 93) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2248,(R Z6786 u68 68),Z2248,Z2248⟩,⟨Z3337,(R Z7385 u111 111),Z3337,Z3337⟩⟩,⟨⟨Z794,Z4662,Z794,Z794⟩,⟨Z1606,(R (R Z5756 u42 42) u106 106),Z1606,Z1606⟩,⟨(R u121 Z2542 121),Z6890,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3563,Z7606,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,Z7667,(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4741 u42 42) u76 76) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1651,(R (R Z5781 u42 42) u106 106),Z1651,Z1651⟩,⟨(R u52 Z2620 52),Z6926,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u102 Z289 102),(R Z3895 u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1056,(R (R Z5019 u42 42) u106 106),Z1056,Z1056⟩,⟨Z1817,Z6182,Z1817,Z1817⟩,⟨(R Z2849 u63 63),Z7083,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4274 u42 42) u106 106),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u84 Z1215 84),Z5403,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2035,(R Z6724 u68 68),Z2035,Z2035⟩,⟨(R u121 Z3059 121),(R Z7248 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z679,Z4492,Z679,Z679⟩,⟨Z1392,Z5595,Z1392,Z1392⟩,⟨(R u46 Z2299 46),(R Z6818 u68 68),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3413,Z7470,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3690,(R Z7718 u104 104),Z35⟩,⟨Z897,(R Z4835 u76 76),Z897,Z897⟩,⟨(R u65 Z1694 65),Z5835,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2664 u116 116),(R Z6968 u111 111),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4011 u42 42) u76 76) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,Z5203,Z1105,Z1105⟩,⟨Z1833,(R Z6330 u104 104),Z1833,Z1833⟩,⟨(R u127 Z2869 127),Z7119,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z519,Z4319,Z519,Z519⟩,⟨(R u57 Z1248 57),(R (R Z5469 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),(R (R Z6743 u68 68) u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7287 u111 111),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4571 u42 42) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5639,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2406,(R (R Z6842 u28 28) u68 68),Z2406,Z2406⟩,⟨Z3469,Z7511,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z88,Z3783,(R (R Z7756 u28 28) u111 111),Z88⟩,⟨(R Z940 u20 20),(R Z4870 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1751 102),(R Z5958 u68 68),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2735,(R Z7017 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z337 7),Z4062,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R (R Z5275 u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1899 102),Z6470,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2939 57),Z7159,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z557,Z4364,Z557,Z557⟩,⟨Z1328,Z5497,Z1328,Z1328⟩,⟨Z2224,(R Z6765 u68 68),Z2224,Z2224⟩,⟨(R u126 Z3305 126),Z7334,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z770,Z4612,Z770,Z770⟩,⟨Z1564,Z5684,Z1564,Z1564⟩,⟨(R (R (R Z2504 u104 104) u110 110) u111 111),(R (R Z6869 u68 68) u104 104),(R (R (R Z2504 u104 104) u110 110) u111 111),(R (R (R Z2504 u104 104) u110 110) u111 111)⟩,⟨Z3521,(R Z7578 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3830,(R (R Z7824 u104 104) u111 111),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z4956 u42 42) u106 106),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1790,Z6054,Z1790,Z1790⟩,⟨(R u126 Z2800 126),Z7053,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4200 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),Z5340,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6602,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7199 u111 111),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z632,Z4424,Z632,Z632⟩,⟨Z1369,(R (R (R Z5549 u42 42) u93 93) u106 106),Z1369,Z1369⟩,⟨Z2252,(R Z6794 u68 68),Z2252,Z2252⟩,⟨Z3352,(R Z7413 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z804,Z4682,Z804,Z804⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5762 u42 42) u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z6894,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3570,(R Z7618 u104 104),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,Z7674,(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4774 u42 42) u76 76) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1655,Z5800,Z1655,Z1655⟩,⟨Z2632,Z6939,Z2632,Z2632⟩⟩,⟨⟨Z294,(R Z3976 u76 76),Z294,Z294⟩,⟨(R Z1074 u93 93),Z5036,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u52 Z1821 52),Z6198,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u127 Z2853 127),(R Z7097 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4280,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u84 Z1221 84),Z5410,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2048,(R Z6730 u68 68),Z2048,Z2048⟩,⟨Z3107,(R Z7253 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z689,Z4508,Z689,Z689⟩,⟨Z1424,(R (R Z5611 u42 42) u106 106),Z1424,Z1424⟩,⟨Z2313,(R Z6823 u68 68),Z2313,Z2313⟩,⟨Z3427,Z7478,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,(R Z7734 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z903 84),(R Z4841 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1701 65),Z5841,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2669 52),Z6976,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4020 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1114,(R (R Z5237 u42 42) u106 106),Z1114,Z1114⟩,⟨(R u52 Z1837 52),(R Z6362 u28 28),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2885 52),(R Z7131 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z538,(R (R Z4332 u42 42) u106 106),Z538,Z538⟩,⟨(R u121 Z1276 121),Z5478,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,(R Z6749 u68 68),Z2196,Z2196⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7300,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4579 u42 42) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1541 126),Z5645,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2425 u63 63),(R Z6849 u68 68),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3475,(R Z7525 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3800,(R Z7777 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z945 84),(R Z4886 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1765,(R Z5978 u68 68),Z1765,Z1765⟩,⟨(R (R Z2744 u54 54) u61 61),Z7037,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4083 u42 42) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),Z5299,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1905 102),Z6506,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2949 121),(R (R Z7164 u104 104) u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4383 u42 42) u93 93) u106 106),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1339,(R (R (R Z5511 u42 42) u93 93) u106 106),Z1339,Z1339⟩,⟨(R Z2236 u111 111),(R (R Z6769 u28 28) u68 68),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3319,(R Z7356 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z777,Z4626,Z777,Z777⟩,⟨(R Z1578 u63 63),Z5695,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u57 Z2512 57),(R (R Z6874 u68 68) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3530,(R Z7590 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3841,(R Z7837 u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R Z4981 u42 42) u106 106),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨Z1794,(R Z6082 u104 104),Z1794,Z1794⟩,⟨(R u126 Z2809 126),Z7059,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4220,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,(R (R Z5353 u42 42) u106 106),Z1182,Z1182⟩,⟨(R u7 Z1984 7),Z6650,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),Z7209,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z649 u93 93),Z4446,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1374,(R Z5567 u93 93),Z1374,Z1374⟩,⟨Z2262,(R Z6800 u68 68),Z2262,Z2262⟩,⟨Z3359,(R Z7418 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R Z809 u76 76),Z4688,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1635,(R (R Z5766 u42 42) u106 106),Z1635,Z1635⟩,⟨(R u52 Z2576 52),(R Z6898 u111 111),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3579,(R (R Z7624 u104 104) u111 111),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35368 ok35368)
