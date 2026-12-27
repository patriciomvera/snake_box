import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s10482 : Store4 := (node (node (node (node (node (lf 1161964990027153412) (lf 679987) (lf 127557845696550) (lf 1161964990027153412)) (node (lf 11812577444) (lf 3473755) (lf 11812577444) (lf 11812577444)) (node (lf 6778626117) (lf 125354795368476) (lf 6778626117) (lf 6778626117)) (node (lf 69825498701911) (lf 123157516910646) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 12215058583) (lf 16712130775) (lf 12215058583) (lf 12215058583)) (node (lf 3691405331) (lf 3457393) (lf 3691405331) (lf 3691405331)) (node (lf 1704141) (lf 119858310889516) (lf 1704141) (lf 1704141)) (node (lf 6913040483) (lf 116560715481146) (lf 6913040483) (lf 6913040483))) (node (node (lf 15033704600) (lf 2089185) (lf 15033704600) (lf 15033704600)) (node (lf 7010591510958326464662) (lf 3408255) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107603027) (lf 8264961099116549947444) (lf 6107603027) (lf 6107603027)) (node (lf 13208400238163494748198) (lf 128657088397396) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1324114368627269666) (lf 3309863) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 483373) (lf 2031736) (lf 483373) (lf 483373)) (node (lf 123709622509781) (lf 8043735278220454035508) (lf 123709622509781) (lf 123709622509781)) (node (lf 8523735147) (lf 139653681234026) (lf 8523735147) (lf 8523735147)))) (node (node (node (lf 1245321) (lf 1859763) (lf 127556101013566) (lf 1245321)) (node (lf 11812577444) (lf 3440993) (lf 11812577444) (lf 11812577444)) (node (lf 14228750533) (lf 139648446742556) (lf 14228750533) (lf 14228750533)) (node (lf 69825364451359) (lf 136351656640566) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 153933775577110) (lf 25233924214) (lf 153933775577110) (lf 153933775577110)) (node (lf 1482805) (lf 3375481) (lf 1482805) (lf 1482805)) (node (lf 7449747535) (lf 128654404042796) (lf 7449747535) (lf 7449747535)) (node (lf 15772459235) (lf 128655343566906) (lf 15772459235) (lf 15772459235))) (node (node (lf 2886000675) (lf 3318163) (lf 2886000675) (lf 2886000675)) (node (lf 12416639129) (lf 1277980) (lf 12416639129) (lf 12416639129)) (node (lf 14698602707) (lf 116560312827956) (lf 14698602707) (lf 14698602707)) (node (lf 15638257893) (lf 128657222615126) (lf 15638257893) (lf 15638257893))) (node (node (lf 12416589989) (lf 3391797) (lf 12416589989) (lf 12416589989)) (node (lf 368669) (lf 125354526933016) (lf 368669) (lf 368669)) (node (lf 136903762043033) (lf 9371900851529957670964) (lf 136903762043033) (lf 136903762043033)) (node (lf 69826438324327) (lf 127557845450760) (lf 69826438324327) (lf 69826438324327)))) (node (node (node (lf 12147990681) (lf 8121147495) (lf 15571026104) (lf 12147990681)) (node (lf 7449485359) (lf 3424613) (lf 7449485359) (lf 7449485359)) (node (lf 15436792007) (lf 100067101294636) (lf 15436792007) (lf 15436792007)) (node (lf 139653010940118) (lf 8486466144289054965814) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 4228128799) (lf 16712016057) (lf 4228128799) (lf 4228128799)) (node (lf 101167217918116) (lf 3473785) (lf 101167217918116) (lf 101167217918116)) (node (lf 6510223437) (lf 8265060173910305767468) (lf 6510223437) (lf 6510223437)) (node (lf 195719848542244) (lf 117661435084876) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 10773348927599370608674) (lf 3383707) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1116994424628740248) (lf 1523770) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 186922681647172) (lf 125356405981236) (lf 186922681647172) (lf 186922681647172)) (node (lf 1630363545429098570) (lf 139652607492186) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 58827831877675) (lf 3309887) (lf 58827831877675) (lf 58827831877675)) (node (lf 11732696719070832476190) (lf 94568469331996) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1558297154224275530) (lf 9150593965840568942644) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 17047609578) (lf 1044943975268007958) (lf 17047609578) (lf 17047609578)))) (node (node (node (lf 12080873624) (lf 8523800631) (lf 127558248759390) (lf 12080873624)) (node (lf 1466419) (lf 3441003) (lf 1466419) (lf 1466419)) (node (lf 5436399625) (lf 102266124582956) (lf 5436399625) (lf 5436399625)) (node (lf 15101272273) (lf 8634112154473037873206) (lf 15101272273) (lf 15101272273))) (node (node (lf 53328528744465) (lf 1720444884563640382) (lf 53328528744465) (lf 53328528744465)) (node (lf 11437512784544503578646) (lf 3219847) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15034097868) (lf 9150593961442522431532) (lf 15034097868) (lf 15034097868)) (node (lf 125909249589412) (lf 139651667968076) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 125906229502117) (lf 3293455) (lf 125906229502117) (lf 125906229502117)) (node (lf 12752216242) (lf 1736788) (lf 12752216242) (lf 12752216242)) (node (lf 12618104419007622332438) (lf 139650057355316) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1949931) (lf 126459138850916) (lf 1949931) (lf 1949931))) (node (node (lf 3288703019) (lf 3473749) (lf 3288703019) (lf 3288703019)) (node (lf 17047216310) (lf 112160655638556) (lf 17047216310) (lf 17047216310)) (node (lf 1794258) (lf 112162400469046) (lf 1794258) (lf 1794258)) (node (lf 24696717360) (lf 127557845647392) (lf 24696717360) (lf 24696717360))))) (node (node (node (node (lf 4630814725) (lf 1666396739890462770) (lf 14497021994) (lf 4630814725)) (node (lf 11812577444) (lf 3490139) (lf 11812577444) (lf 11812577444)) (node (lf 6778691653) (lf 126454307012636) (lf 6778691653) (lf 6778691653)) (node (lf 53332690001951) (lf 125356540198966) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 117659959230615) (lf 16577650871) (lf 117659959230615) (lf 117659959230615)) (node (lf 12282405043) (lf 3482023) (lf 12282405043) (lf 12282405043)) (node (lf 1679556) (lf 123156845821996) (lf 1679556) (lf 1679556)) (node (lf 7181475939) (lf 123157785346106) (lf 7181475939) (lf 7181475939))) (node (node (lf 123156108116120) (lf 2040033) (lf 123156108116120) (lf 123156108116120)) (node (lf 9076626847213796245654) (lf 3441023) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6107619411) (lf 8633895980591412068404) (lf 6107619411) (lf 6107619411)) (node (lf 127008828350631) (lf 139652204838996) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 15503646887) (lf 3195179) (lf 15503646887) (lf 15503646887)) (node (lf 483357) (lf 94568200896536) (lf 483357) (lf 483357)) (node (lf 136903762043093) (lf 8265096207105371308084) (lf 136903762043093) (lf 136903762043093)) (node (lf 7449960527) (lf 139654620758136) (lf 7449960527) (lf 7449960527)))) (node (node (node (lf 1216014783430770704) (lf 1728691) (lf 15570763850) (lf 1216014783430770704)) (node (lf 3288719403) (lf 3490145) (lf 3288719403) (lf 3288719403)) (node (lf 15302492357) (lf 6715425585324827770924) (lf 15302492357) (lf 15302492357)) (node (lf 123710025195735) (lf 139650191573046) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 153933305790472) (lf 25233924214) (lf 153933305790472) (lf 153933305790472)) (node (lf 3557187621) (lf 3408249) (lf 3557187621) (lf 3557187621)) (node (lf 7449862223) (lf 136350985551916) (lf 7449862223) (lf 7449862223)) (node (lf 15772475619) (lf 136351925076026) (lf 15772475619) (lf 15772475619))) (node (node (lf 1351717) (lf 3482023) (lf 1351717) (lf 1351717)) (node (lf 16711622839) (lf 98967589650476) (lf 16711622839) (lf 16711622839)) (node (lf 186922681647172) (lf 117659824472116) (lf 186922681647172) (lf 186922681647172)) (node (lf 16712016103) (lf 125358956118106) (lf 16712016103) (lf 16712016103))) (node (node (lf 15637815461) (lf 3359031) (lf 15637815461) (lf 15637815461)) (node (lf 1564735) (lf 126454038577176) (lf 1564735) (lf 1564735)) (node (lf 1117012018962530456) (lf 8265123228703135580212) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 61030076833839) (lf 14497021964) (lf 61030076833839) (lf 61030076833839)))) (node (node (node (lf 14295474329) (lf 8121147479) (lf 127557845942340) (lf 14295474329)) (node (lf 4228243495) (lf 3457381) (lf 4228243495) (lf 4228243495)) (node (lf 15436792007) (lf 8043600165833586163756) (lf 15436792007) (lf 15436792007)) (node (lf 193520556818512) (lf 8634040096878999814198) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 6375612447) (lf 16711884985) (lf 6375612447) (lf 6375612447)) (node (lf 1499191) (lf 3506553) (lf 1499191) (lf 1499191)) (node (lf 663629) (lf 9150503889449974857772) (lf 663629) (lf 663629)) (node (lf 195719848296484) (lf 125358016593996) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 12148121765) (lf 3162383) (lf 12148121765) (lf 12148121765)) (node (lf 1531963) (lf 112162668904506) (lf 1531963) (lf 1531963)) (node (lf 22817710148) (lf 126455917625396) (lf 22817710148) (lf 22817710148)) (node (lf 1630363545429098538) (lf 125359358771296) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10994520702001000833058) (lf 3457357) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 140200551866551) (lf 98966515908636) (lf 140200551866551) (lf 140200551866551)) (node (lf 14899962066) (lf 9150639001836842729524) (lf 14899962066) (lf 14899962066)) (node (lf 17047609574) (lf 127557845565462) (lf 17047609574) (lf 17047609574)))) (node (node (node (lf 14228553880) (lf 7986798679) (lf 14228553880) (lf 14228553880)) (node (lf 3691421747) (lf 3457387) (lf 3691421747) (lf 3691421747)) (node (lf 58829979623499) (lf 112161729380396) (lf 58829979623499) (lf 58829979623499)) (node (lf 15101206689) (lf 9371981917422762115126) (lf 15101206689) (lf 15101206689))) (node (node (lf 10625473221738958618640) (lf 1720444884563509310) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11437512780695877238806) (lf 3416479) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1835217) (lf 9150638997438796218412) (lf 1835217) (lf 1835217)) (node (lf 1892455) (lf 117661971955796) (lf 1892455) (lf 1892455))) (node (node (lf 125356406571173) (lf 3490073) (lf 125356406571173) (lf 125356406571173)) (node (lf 1556667) (lf 1785946) (lf 1556667) (lf 1556667)) (node (lf 12618104422856248573974) (lf 7822338320538517733428) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1925346) (lf 128658162139236) (lf 1925346) (lf 1925346))) (node (node (lf 3020251173) (lf 3490133) (lf 3020251173) (lf 3020251173)) (node (lf 1613893) (lf 116558702215196) (lf 1613893) (lf 1613893)) (node (lf 14899962066) (lf 116560447045686) (lf 14899962066) (lf 14899962066)) (node (lf 974947) (lf 118759605174308) (lf 974947) (lf 974947))))) (node (node (node (node (lf 1122313) (lf 2023635) (lf 15570763818) (lf 1122313)) (node (lf 1441965) (lf 3318163) (lf 1441965) (lf 1441965)) (node (lf 55531042086981) (lf 128653330300956) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825364451415) (lf 126456051843126) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 117659959230615) (lf 2039929) (lf 117659959230615) (lf 117659959230615)) (node (lf 12550840499) (lf 3359091) (lf 12550840499) (lf 12550840499)) (node (lf 13960323268) (lf 125355869110316) (lf 13960323268) (lf 13960323268)) (node (lf 7181492323) (lf 125356808634426) (lf 7181492323) (lf 7181492323))) (node (node (lf 2617548835) (lf 17047683296) (lf 2617548835) (lf 2617548835)) (node (lf 9076653869361651826838) (lf 3506559) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430150867) (lf 102266661453876) (lf 14430150867) (lf 14430150867)) (node (lf 135805189808295) (lf 125358687682646) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879637157) (lf 3178801) (lf 11879637157) (lf 11879637157)) (node (lf 434221) (lf 100065759117336) (lf 434221) (lf 434221)) (node (lf 119311441764505) (lf 8634031088580233429044) (lf 119311441764505) (lf 119311441764505)) (node (lf 7449960495) (lf 8486511197877514797142) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 3288604689) (lf 135255098540210) (lf 118761215950928) (lf 3288604689)) (node (lf 3288719399) (lf 3514795) (lf 3288719399) (lf 3288719399)) (node (lf 6912925767) (lf 98967589650476) (lf 6912925767) (lf 6912925767)) (node (lf 140202833862871) (lf 8486421108292781178934) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1286173) (lf 3080313) (lf 1286173) (lf 1286173)) (node (lf 169328347856932) (lf 3424633) (lf 169328347856932) (lf 169328347856932)) (node (lf 1712209) (lf 139649520484396) (lf 1712209) (lf 1712209)) (node (lf 1876069) (lf 139650460008506) (lf 1876069) (lf 1876069))) (node (node (lf 55528894275619) (lf 3514795) (lf 55528894275619) (lf 55528894275619)) (node (lf 12416622745) (lf 1409068) (lf 12416622745) (lf 12416622745)) (node (lf 22817710162) (lf 119858847760436) (lf 22817710162) (lf 22817710162)) (node (lf 16712016101) (lf 126458467762266) (lf 16712016101) (lf 16712016101))) (node (node (lf 15637880969) (lf 3522871) (lf 15637880969) (lf 15637880969)) (node (lf 69823216705591) (lf 128653061865496) (lf 69823216705591) (lf 69823216705591)) (node (lf 1117015867454570648) (lf 8634058110177997701172) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 140203773485287) (lf 118759605059606) (lf 140203773485287) (lf 140203773485287)))) (node (node (node (lf 14295670937) (lf 8121147447) (lf 127557845958726) (lf 14295670937)) (node (lf 1450033) (lf 3457383) (lf 1450033) (lf 1450033)) (node (lf 5436399685) (lf 8264961094718503436332) (lf 5436399685) (lf 5436399685)) (node (lf 193520556703776) (lf 8486529194683838267446) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 6375858207) (lf 1121531562716496056) (lf 6375858207) (lf 6375858207)) (node (lf 30239992635415) (lf 3539321) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510223437) (lf 8265123224305089069100) (lf 6510223437) (lf 6510223437)) (node (lf 127558718603460) (lf 126457528238156) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 15369347237) (lf 3211535) (lf 15369347237) (lf 15369347237)) (node (lf 34638576050203) (lf 119859250413626) (lf 34638576050203) (lf 34638576050203)) (node (lf 14295916741) (lf 128654940913716) (lf 14295916741) (lf 14295916741)) (node (lf 15973834978) (lf 126458870415456) (lf 15973834978) (lf 15973834978))) (node (node (lf 1417261) (lf 3391829) (lf 1417261) (lf 1417261)) (node (lf 139650796044470) (lf 100066027552796) (lf 139650796044470) (lf 139650796044470)) (node (lf 14899962066) (lf 9371999930721760002100) (lf 14899962066) (lf 14899962066)) (node (lf 24696963152) (lf 15570763802) (lf 24696963152) (lf 24696963152)))) (node (node (node (lf 47832447000599) (lf 7986667575) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959873587) (lf 3285391) (lf 3959873587) (lf 3959873587)) (node (lf 1495239061920104516) (lf 116559775957036) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1013431976446263456) (lf 9371999931821271629878) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 123705863938201) (lf 17114718399) (lf 123705863938201) (lf 123705863938201)) (node (lf 101717107957911) (lf 3359103) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728595) (lf 100067638165556) (lf 1728595) (lf 1728595)) (node (lf 13208400242012121219142) (lf 125358553464916) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1368103) (lf 3178785) (lf 1368103) (lf 1368103)) (node (lf 1532082) (lf 1835104) (lf 1532082) (lf 1532082)) (node (lf 9076798002144061571222) (lf 8265060178308352278580) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1957999) (lf 139653278580836) (lf 1957999) (lf 1957999))) (node (node (lf 24741897609229) (lf 3359063) (lf 24741897609229) (lf 24741897609229)) (node (lf 6778560579) (lf 117658213859356) (lf 6778560579) (lf 6778560579)) (node (lf 1826911) (lf 117659958689846) (lf 1826911) (lf 1826911)) (node (lf 974931) (lf 127557845680164) (lf 974931) (lf 974931))))) (node (node (node (node (lf 1677860873) (lf 2023603) (lf 118760007991358) (lf 1677860873)) (node (lf 1417380) (lf 3408225) (lf 1417380) (lf 1417380)) (node (lf 125908377247941) (lf 136349911810076) (lf 125908377247941) (lf 125908377247941)) (node (lf 69825364451407) (lf 128655075131446) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1253401) (lf 25233924214) (lf 1253401) (lf 1253401)) (node (lf 12550856883) (lf 3391859) (lf 12550856883) (lf 12550856883)) (node (lf 6376005711) (lf 126455380754476) (lf 6376005711) (lf 6376005711)) (node (lf 15504023779) (lf 126456320278586) (lf 15504023779) (lf 15504023779))) (node (node (lf 2885984291) (lf 3195139) (lf 2885984291) (lf 2885984291)) (node (lf 12416639157) (lf 1245208) (lf 12416639157) (lf 12416639157)) (node (lf 14698586323) (lf 112162266251316) (lf 14698586323) (lf 14698586323)) (node (lf 136904835916005) (lf 126458199326806) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12416508041) (lf 3211569) (lf 12416508041) (lf 12416508041)) (node (lf 434205) (lf 116558433779736) (lf 434205) (lf 434205)) (node (lf 123709622509721) (lf 9150539922645040398388) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523735143) (lf 972867688592605192) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 5436219409) (lf 8523817079) (lf 127557308973136) (lf 5436219409)) (node (lf 4228259887) (lf 3391845) (lf 4228259887) (lf 4228259887)) (node (lf 1884359) (lf 8043591158634331406380) (lf 1884359) (lf 1884359)) (node (lf 140202699612375) (lf 8412679167994082541622) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1310877) (lf 16712016089) (lf 1310877) (lf 1310877)) (node (lf 12416622771) (lf 3449251) (lf 12416622771) (lf 12416622771)) (node (lf 663631) (lf 8043699245025388494892) (lf 663631) (lf 663631)) (node (lf 195719848542276) (lf 116561923440716) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 55528894341157) (lf 3547567) (lf 55528894341157) (lf 55528894341157)) (node (lf 16711622809) (lf 1474612) (lf 16711622809) (lf 16711622809)) (node (lf 186922681647172) (lf 123157382692916) (lf 186922681647172) (lf 186922681647172)) (node (lf 136355080093924) (lf 128657491050586) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 828759099600830600) (lf 3277119) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 11732412989545260630046) (lf 8486511163792654336024) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 52232909840411) (lf 9150566944242804670516) (lf 52232909840411) (lf 52232909840411)) (node (lf 139654017663206) (lf 127555698081814) (lf 139654017663206) (lf 139654017663206)))) (node (node (node (lf 14295670941) (lf 8523800679) (lf 15571025994) (lf 14295670941)) (node (lf 1369121227842879504) (lf 3391851) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 4765294601) (lf 8633895976193365557292) (lf 4765294601) (lf 4765294601)) (node (lf 15101321377) (lf 8634103147273783115830) (lf 15101321377) (lf 15101321377))) (node (node (lf 53328528777241) (lf 1720444884563640414) (lf 53328528777241) (lf 53328528777241)) (node (lf 11437512784544503578662) (lf 3187075) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 794705) (lf 9150566939844758159404) (lf 794705) (lf 794705)) (node (lf 127558718603428) (lf 128656551526476) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 15369412773) (lf 3260687) (lf 15369412773) (lf 15369412773)) (node (lf 12752216242) (lf 128655343566906) (lf 12752216242) (lf 12752216242)) (node (lf 118761551708356) (lf 136351522422836) (lf 118761551708356) (lf 118761551708356)) (node (lf 15973834978) (lf 128657893703776) (lf 15973834978) (lf 15973834978))) (node (node (lf 26941055131685) (lf 3424597) (lf 26941055131685) (lf 26941055131685)) (node (lf 17047216314) (lf 102265050841116) (lf 17047216314) (lf 17047216314)) (node (lf 1818843) (lf 102266795671606) (lf 1818843) (lf 1818843)) (node (lf 24696963120) (lf 15571025946) (lf 24696963120) (lf 24696963120)))) (node (node (node (lf 118209782161559) (lf 16712130791) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691405347) (lf 3408241) (lf 3691405347) (lf 3691405347)) (node (lf 13960323268) (lf 117659287601196) (lf 13960323268) (lf 13960323268)) (node (lf 1859683) (lf 112162668904506) (lf 1859683) (lf 1859683))) (node (node (lf 15033704604) (lf 2089209) (lf 15033704604) (lf 15033704604)) (node (lf 105015642841239) (lf 3383707) (lf 105015642841239) (lf 105015642841239)) (node (lf 5839167571) (lf 7896026217641687826484) (lf 5839167571) (lf 5839167571)) (node (lf 13208400242012121219110) (lf 126458065109076) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 56628540203047) (lf 3195173) (lf 56628540203047) (lf 56628540203047)) (node (lf 483381) (lf 1917034) (lf 483381) (lf 483381)) (node (lf 9076770979996205891734) (lf 9150503893848021368884) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7449960551) (lf 128658296356966) (lf 7449960551) (lf 7449960551))) (node (node (lf 3288703013) (lf 3440987) (lf 3288703013) (lf 3288703013)) (node (lf 5704884293) (lf 123155772080156) (lf 5704884293) (lf 5704884293)) (node (lf 69825498701915) (lf 119858981978166) (lf 69825498701915) (lf 69825498701915)) (node (lf 811091) (lf 1071975469576732708) (lf 811091) (lf 811091))))))
set_option maxRecDepth 524288 in
private def p10482 : Prog := (q (q (ReplayFast.packedGroup 6 0xc3c10e830a805308b4159825b005101ee03f829f051e0984156807b041508de11b822c8473085423d423788460ab203fc1a303ee01e403f828d041508d60678234843303941a6420b8346074a0bfc46d06a105e62338354823b047406e8171841605e208ec171057608fc08e417583c211f20b8c13b02ea05c415d834682eb05c424182bb069e0d340bf834882e30394166411d8906047409d8171043209140a4834902ea05f41a3813503260d2c143808b827e022a10cc171069d072e0f08219046d05c623b811d090605c40a4846901ca093418f4171823a05dc0be81cb047211c20a5c0c90185047609d8271090605c413b811d06be0d9c1b7814b06e50476138813b090605c413b8279069a0d1c0a080ff023a110408d827b05a20d0a0bfc14101fe04c408e8441023609740bf82ae84f309c4241834884ef0d741a0837106c609dc1b5427182e204ec1cd827f01ca09c419b833b0666052e0a0814a823b03fc098811c84e30394138832f0626085407f845484e3039418d827702820c5c0a5c0ff0262046c08ec14b023a09c413c427f81ca0ce41988315066a09de07f8215057a11020e8c0ff088105c606b82a7027607441a7834d04ee09fc1ac8355068e046c0b8427784ee110407f834683a3120c1ad836106ca046c0e842a781ae04ec1cd847101ca072c233831b0642046c153439b890611a21bac46906910db6107821504220e6a0bfc37502fe0db2242c1a503be074a19fc21504260cfa210c1330841120e0098041808200ba240c21504260df20dcc1e1037108e6107826c83d307a4140823888ff07840fa4181838e08d2062c181018a06e223ec285085d109e0a2816302ad0c8e0f381f48397039419140f38396109a06bc0a701e6035a209c10d082511ae0728326811b0034046423b850208ea216c42d052d119623280e708d5119623282f288f7026c1014479820a0ae223bc0e5065511d6072832088e70d64238c0e5065911be0d0821108490d5e19580e506ad11b6072832488d70394178446981ca0c72233c0e506511196074830c88c7039c1a7444b88960c02230c14104ab0954116445f8692037c1d043a381be0e8a22ec09b01590da60d28211040507461b081d106c90c1e1838356840308040a6430781ce0c1a0e8c1d106d1116e155822c82a303ec0a8430986120d62153c2a702e1085e10b81e7046d07460e88362888f111c1aa430981ce0c220b8c14102e1116615c82aa88af039c17a4455857a054a229c1a3084910d621a82c088a304340de444f83c209420dbc1c9036d11360f082888887039c17f428d851a06c217bc2f70885112e01b82e888930d2407382fa85ef039c06f82f6888f039c182444385e6038c1a24413842e104a133c16504cd10561098442858b0b1420a41d183c207420bac1750416037220ec13503250936160824d083911161d080e305f5110e09f815884a3083c12844418282052a128c251046d108614181f48827079c0de42c5822e104a133c2230841097e12f82668407089c10182a88373083c11b408d808a0232062c0c5058902c602c81b901610236046806081b3029c06c443f828a088c106443d82060a5e0d181ae83f704040d741d182fe07ec0ff81fd03a20a5c11b41fb82fe07ec0b8443b82060ae20b8c17f02e110e602c8086886f04cc0fa442b81da0a22156c1a30361087610a82ac831f05040a6417b843a10aa0a3c14702f105260a4818f02f50ad602980868173085405c824f8456093c15a443584f60b46159841a827704ec09042c985a2038c1644433807a00ba210c01f028a108211cc217047110b62118228850b07dc141c24b05610956155808b84ba0532039c08b012e0954039428181d6035a0fdc283058a0a0414281e103a207ec11b42c1827e053215fc05301610a660f08238851b0a3414c41b9841206e215dc0a501b90ae612e828f035e07fc0a541d584ba052a0d4c1a903a90abe1438192854f0504216827e854b0aac11542a3828e05ca14ec2750531095e0d581d481df095c077418b8292062c0b9429b828a055a14ac0a301610a4e05380dc83e307cc0f881ab03b50a460d481da840f08f407c40c58516064a060c0c1040e0312146c2af05210a2e146828a85070a34141427b851a09ea142c2a3053509ce151829484e30a8c139426385460a4a101c2bf0405097e15c825e84070a94101425584aa098a137c14902f1095e14282708493038417b400b84ae002a030c24900c1094e15d82a70405091e14e826e800300040058253048d0ade06f83a8855b0504219424d849a09ea13ac2af0559096612c800a84bb0aec13a42558572099a129c2b904a900ee006803b0016094c12e42a1801a099214bc2c104c30aec14b424984c2002c124825884cb025c005826504a70adc129424b84960a82210c10f02bd0a26107842084db04dc144424f849e09b2219c14d057b09ec115824d849a0aca128c2510579030e00f80c288630844113423b841e08ea134c2bb04d1094612882a9045510be107822a885b09dc0a6426b857e09aa215c01d017109de157827684b7093412d427d857e09f2144c22703260ab41578288885302940584427843e08d2212c2290362108e155828f85760a3a102c20b040a032403180c2884308a411c82a9083f0afc15e441d842608aa20dc2150455) (q (ReplayFast.packedGroup 6 0x5b41fc82cd052e03ec0044067872a0e5c012838e808b08940e78211044e0ac4125827305560a3c0228297040603ec033808d00130024088823880cf01341c64045873209041c981a108260e7201bc023000a08940e78211044e0ac4125827305560a3c022804302da0fe41f982cd006e018622583d2806f0a5c02682eb060600dc10940458046001411281cf0422089c155828f00c2011420883f300de068c14b80fb02ae04f41298111016a08e4033840080df08940e7802304f20fca030c211044e0ac413983db07b200941e24045800a084411382b104e60aac1478045052e080c07d808d076200941da404d83be04541524045804608940e783c907be09e4086811307e100c614f8464804b086c10340078782022c1e44005818e001c0e28005004a00ae0728310804b089406881c9038a0394171831f003a00941f74005818e0cfc11280d1000e0724208816d04320714002834704c207841208472800f0014063822d0562092c0cc81bb009a120401482e9078a0e0c0e9801d045a0acc12d82a904d604b405582bd02f6093c015803101260114003806080bb012c043404d86a208b4014c2ab051e0ab40258087009e0a32002c0c70572031c1aa822d055209ac11280d10376120413c83db05da0e1c04d80bb013602e4049805d045a0acc12d82b104960aac134845d005200ac025804d00620014003806100de04bc1264199818e119406381c5088e08b4155828f0616080c14b812382460b42063c2b505760664063804b00ae08dc19240c7856a0aec1248017065e031c1998215044e0aac21d81b7064909c615882b30516092c03a813703a609b404181f9032a00cc13842f984820e2a17ac2f501d20c4213bc31f01d20bf2106c37701c60bd20ccc32901c20ea20aac31d01d20bea08fc2f901d20c6a084c32901d20c1207ec0b704ee111205bc39f01c60be2050c3a901c60c1204fc203075d02360cc811e800708340aa81088003003415682970006023407e80b7013e0284000433b88d60d4a180c30107490ce61e282c107790cde08e8324818b078406242ef86a6039c181421387ca007417742118422084a196c315060506160c2832c866b0a34027817e86670ddc0708310853f0474146c28d053e0c32197c31d01c20e82109c213042a0e4210cc1a7043104b611582ab04d211741c1403d82fa04b401e4325865e0c92100c22b05560974134820101590cc602b80c6832705940c94327864e03841d3430181c60c02197c0e107490c5e00b8248862b03a41934249849203a4071831886270584085829a861f0c04074832486170c2c18042f185e20e92185c0e706a10bc606f8350858b0414216426582c20a6a123c1e1010503c612380f0807300e41324125858a049216bc04b04f50afe14b812381f6048a11ec0a5019a0afa0ebc23d03ad0b5604a8084835f07fc0d740838496020c0fb428588f2116a13dc0cd085109862108226840f069413d41e38422077c14241cd81ba036c10480a7040e075a0b4c169044207320e9c1e3025e07d20a6c25d029901de11482ab04c20a1403b81d285a30b441a3429d88620a7424242d382c6064a168c0e705f10b3616683d681db03b41ee404f835a013a14fc075053d057e0b2815e859b0bb401b830484ef041413b42cb88b208b2162c095025a07e215ec01d00510abe21d845a846b022c15541cd839a08d2142c2850451045608a82ae857307140bc42af834206f20f6c1ed04ad0a9e025846e813b0274129424984920bc20fec13503e906be08281ae81ab102420280d507e905360fe814c832705140c942a583be07d20e2c055036d070e0e181c504190a7e14680e1068903b61c180ed074905c60b883e2852b088c0ae428d81ca037c18c4287826a0652141c02f0031046e16a82d302360b5a07cc29301f107c60f881d88503010400c40f981f2036a083c107024509fe0ee81d681070254041427785720a920c9c10702ad057e0a28223003e057a063c0c7052904ae12881f8825304ac0948192836f069c0db424d812a07e2093c1e7085500d609380350499020e0d18263010606c202fc05f037d09461418228849f026c12780ba8107012c0414239858a0fa210cc1070369067605380c0830b0eb403883e082e30eac0768388818705f412840c18446030a03ec01f018100f601e819c80f70154043405b85020a62027c17100f6086411280dd014e061400980d100b601f41fd804f059901f60b880dd00f6061402d8219044a029c00980d100fa0fea010c02102bd01f6165840300fa0faa0c2c219023a01ec0b080dd014e06140a38467047211d20c2c27700f608640b8811d02c2051c0c2835484f30e1c176801d079108e60d182388407068c0fd4117822e00aa0c2c34d04060d2c0c28358843305c413c835682e3005c03d409986da089a03dc0dd014a01ec0bc407f803a0fb203dc07b01ba029c052809904fe05c403f4203889e0d6203fc07f0432050407281a3067a0854101407b878209dc18e807b078509fe06e8279014a0d5a13dc1df08a109e6121811c84ef090408e427183ca0a8211cc0e5047108ee0c2823a84730c7c0a18239062101ee0f0807a84770aa420f823a849b023c00782648417082c113421d8836082e155828f0879052e111814a80ff01fc19483210622068c0a0823880ff) (ReplayFast.packedGroup 6 0x4c00a821505a20c24128802a804b00140128029009e00e4028c0230491013e0028011007300c4014c005004a00e400a8037042a089c01482aa8073085411382b1049600dc01282d1007204c40e282a505dd00de10a8227000200140238036809b037c1cf4047855609740c7826f05b5010e0a48244806f004c16c4025800a009401b8043066e0c3a021c011023e0a1400a8154806f00dc0128005001a085400a823d01f900de0308025804a085411382ab04ba0a3c021820b076603fc0a94025800a004c10a804e8047015c13d400180460004012804d000a085411482ab019a015c2148249005303340284025804a008c2324025804600040e2821504520ac413980370052039c0128302800300041e2805f086a0ef2000c05f00b2008c10a822905560004023808b04ed011e10a81a3084a0c7403b81df008d000610a82290562017c00082410416091c1e1405f809a0166011821504520aac147830b085a080c091405184ba0164058842901f6054c22240018002008c10a822705560974026805104ee0b040aa4051800210e410a800100a2089c155828f00da0ac41398025018e017a028c001009b0054002400d847a0c02005c23d088900060118005004e000410a8227056209cc00582f3006e03a40e2830c8017085411382b305160ac412580e70886013417e40018046014410a822705660a2c154826b0562092c13982ab051e0bcc1a7834b06a2038c09b826d004a074c09581f5032a03140c1800d03ca002c078800080a3085411382b305160ac4125846501ce110c072830b05fa020c09b826d03a60794095819503060a82027c22705560a3c033830a8087027c1de4023800a008c021821504520ac412582ab04ba09a400882c108aa0d2c07d80ff01ca11741d8831f00960072021c013042a08a415882730776014400881c506e9008e00280130046085411482ab04ba0a3c008833905820ab402e80428047001410a8013077a008c027832e80c30044002405380260012026c1d3026e09b40fa81f9032a060c0f2803a808f031c1df403988c60bfa015c1e1086d00260ff8254800b00240028386803b049404440058012013400282f4802f115c19e40058012001401580c70072011c120809905560aa412e841f002e0c441c2801d06ed011e0158039018e002403a824101320ac4154824b083e011c1c54017802e01fc1bd4039801200e4026c2b5005500e608e83328057002401c802b067900e603a8009067a0b9411682b10552092c20f803905f2011e0f08175089a06e401a81f4807308b4155803906f6053402e8200807308b4159828b0562092c155828f070201d401c8379020e0afc1c1400980120b7a01cc41d026a07f4143803303f204a404880388013013410a82270562092c1398053018e002410a8249065a034c15281e303be003c0234009842a089c158824b055600240028053018e005c21c806100e6085411382a9083e0aac12e807900e201fe052818b031e0f340f483d080f30f0c18e83bf02ea01e414e4073823a01c6193829d03c6061403c812706310186120811d042a0cbc19381a503be0a740fb807902920c6419081410139014e0268053051a11cc226804981d6036a023c1a5053a06fc024804680a70904018804d80f6002200ec07105390026004801d000a085411382ab04ba063c13783ca803b0874004c009003a031c10a83bd077e089c15582b1051e09cc125804d052d002600e8009018e005c1878215044e0aac14782b104e6092c14b804d0659002610a82270562092c1398053018e02a4002807307b201840b0824107ba07bc0f3800907fd018610a8227002e0acc14583d300c204dc0ca4073800a031c11382ab051e0a5c07d8265044e0aac14782970562092c1398073009a0f52039c271044d007600e833508c901be02e82ac80cf080c168401d842a089c1558269051e00740448095004605d409583dd026e09041e9401d80960ab422e8350800f08d41e04005803a08b41558005000d008e02e8452803b120400282270556097400e837b05820df200ec005044a120411382ab02d60a3c00e80c701a210440e48067004601b61dd843d0789019e173843d05d1007600282250902089c155816b0562092c139828f003a0eec1e3843d034a0f1403380a900ae0a940ef8009037a0fec1fe811900da0f9a033c34b01ca011418f401d800a120411382a904fa0ac4139801d05ce0bac09f81a506d204340e080b5082900760028481044e0aa415582b304b609f4158827304ba0074028813f082a045c0a74051804a0efa023c07900e500260d28009053a077c0f182a5008e01dc007809704be014202fc2ab077e022c1e3402981ce0bf2004c1a503d6017a002c029001200141088067002e0cec0218227056209cc0124043863e03941a54029800a019c02280050422089c158800900ce005c125802907b2015408383b50266010c0fc40678422089c154827d04f20f241ef810d02b2056c09e814302fa05cc1e74023804601fa022c2d503c500de1a5802506a5002601b8009008a00141088227056209cc18a802504ed01160048109000a084411382b104e60c0c01282fc806f0424004c03700120014223805505de078c021c095010100de21c8009800a08940e78211044e0ac413982ab051e00dc03380450086))) (q (ReplayFast.packedGroup 6 0x32000c231000100461198000801f033c000400d80021034117840e801308fc0004007827604e2001c001048604ec001810b084d000e00181690442058c00381450041000e0b482d30442058c01d81c7034e090c0da80030501001e005800102c6001406580f304ce0a02002c24300030b84000800b00120c2c0158464800300040a382db000a005c005802b05260a32002c0090002005c116800b02fe0bc400280a7078a08ec06b83dc8003003c0158007001200340e6800101b203ac012400f802a0a44009820f001e10bc15882a90496107c072801108cd004e0038471001f001c0078019001600ac239400f803200ac00f82db0522002c1aa842f03c205d422782b10512023c0c48187049611fc186800f00020384009401f801605dc0be844f06aa007c0ee81a90031007e0618176801b00240064019801600241a84015801600240bf401384b202cc077401183720a640ba803508fd0026009805d045a0aac1478031003e004400a8001045a029c13a80190012035c1dc401980220edc00ac015044a006406b8244803f00440164009841e0022008c011052600da008c22d05560a3c009806f00220adc008822d05560a3c00580490096021c00940118022002c01b829305ed00460f88011000d007615182da8027002c14681ad0526004a00bc0230027004c00c8001002b09040f84013801600040e682f080130b0c02d40078012001c0e68000800f005c0158009000e003600582f08013035c005801f0016117c006800b0012012c11682b104960bc414680150595002611682ab051e0bc400481b0801b002c019801300160904027801d050a0bc4006822c805b002c019401d803a00ac016401d801600b406b801c805b0904016401d845a0ac4125845f05e20a1416580fb005e012c00e8033809a0d1a017c22d05560a3c02482ad056d00a620b841902de0fda012c3dd089a0f6a00fc07b051900660198483000f00dc0008007075e0dec10a822b00520ac2003c037000e0b2a009c00b08bd0016012814500260064002801f02ae00e4017803f005600f4085403f81ea011c203402f808e00ba01cc01901f100be07a8044803f058400f80258026090c020401f848a006600882c90032037406d820903ad006611f8005000200fc008c01304820102002c011000a048409d819b00160a0a008c00500f60c4c0208042800b0014133815f028a070c0a540058022051400f8005005e028c00c401f82ca055a008c0050146004401780190192007c012401180f604ec0854005814e00140a2803902c2062c0cd8197052a02fc05e8121010e02140358050800b0044005843f010a0014043824100d2019424180c10031014606a811b0815013e1d1834e80930ab41aa404780160342002c1ab000900a6125826303f6067c014404582e2101a021c00b003100ae02a802a807f002c183403d82e200dc076403b843e0602010c10f004100e6241803e803f018c1118167003e01f40ce820502ba063407b4037827600cc017819b024100ce0058001006611940f68087054e0bba019c00105ee0c240198049051100ce0ee81e704ae0bba018c101036500ae0db8087052200ac016c00b006100ae120808700160a3401180a70522002c239822d0552107c0bc81e9067500a613f8436804b099c00c401780160a32006c2b1049607f40ee81a880170034121800a801b0aec15a800c800702bc001400d801a0ad400b8331002e008e1488000802f0aec18b82bb064a0abc197401581f60072003c101000d0036006832a802308240ed400d81c20eaa005c00b00220102005c2bb056a0922003c103075d00160f981d88003000400382f50002001c006800b000900360008017000f001c2198004801708f41064007800208b4155825d000e08941bd82c1031e0df4021837e800f00040028053002a005a000c007000204240308007000205e2003c0010016001c002823d0141002e0008447000f000410a8005000e004c1e0800b00220d54114809b05560ac4134825d049609bc05683cf009605040a8801c801700040058007000a059c12083e1042a003411482b10552092c20f81c507be0c8c01e8216801b0004002801307820edc1ed8105042a08a4155828f035e0752005c001000a0f5c10a82270562092c013802d05660a2c005813b076d002e09a81fd050e10740fc8129012200cc01d400780020f240008215000a089c00980068003002c01b8249001a00140118000801b002c01b8249006e002c1878215000a000411482ab051e0b5c156400b800210e40028001002200540058011043a0032000c02508ca00940008005005200c4012c215045200940158001000a00e402380008073064c02281c5077d00ae000800500720854185842d01f600ac0b2829a807300140008025042a08a4155828f007209bc0378461079500e611482ab051e004c15f83bc8057082c2244025800a009402b8011002a08540aa811f058a014418740298482059c10a8473007208a2012c029000200140128215009e015c0c5823d088a02dc11380ff05560ac412e824b048200ac22083d080af013c012821505a2089c158824b00560904184404f804a00a40008215000a08a40b38241055609740c5803907720f0c0e883d080730aa420f82b1049607840e5803d03e900a60128241000a) (q (ReplayFast.packedGroup 1 0xb3c00080a9004e006a000c003001e00040048005032200a400e40018002001a007c011000d00360078007801a001409b8006801b001416e4007800e) (ReplayFast.packedGroup 0 0x682c70016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10482 : (runProg 5 (evenMask 217) (s10482,get4 s10482 0) p10482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h66 h69 h74 h84 h96 h100 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u3 := (R (R u69 (R Z3922 u32 32) 69) u96 96)
  have u56 := (R (R (R u69 (R Z4460 u32 32) 69) u96 96) u120 120)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s10482 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u57 Z2947 57),(R (R Z7628 u44 44) u52 52),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R (R Z1123 u70 70) u85 85) u94 94),Z3738,(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,⟨(R u36 Z1724 36),(R (R Z4985 u32 32) u96 96),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2407,(R (R Z5436 u32 32) u96 96),Z2407,Z2407⟩⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R u121 Z3047 121),(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨(R u57 Z1251 57),Z3829,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R (R (R Z1974 u70 70) u101 101) u110 110) u118 118),(R (R Z5239 u32 32) u96 96),(R (R (R (R Z1974 u70 70) u101 101) u110 110) u118 118),(R (R (R (R Z1974 u70 70) u101 101) u110 110) u118 118)⟩,⟨(R u57 Z2509 57),(R (R Z5511 u32 32) u96 96),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),(R u128 (R u126 Z3293 126) 128),(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨Z1388,Z3882,Z1388,Z1388⟩,⟨(R u57 Z2089 57),Z5320,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2637 u52 52),(R (R Z5613 u32 32) u96 96),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z3505,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R u69 (R Z4464 u32 32) 69) u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2269,Z5374,Z2269,Z2269⟩,⟨(R u56 Z2827 56),(R (R Z5649 u32 32) u96 96),(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u121 Z2962 121),(R (R Z7739 u28 28) u52 52),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R (R (R Z1128 u70 70) u94 94) u118 118),Z3760,(R (R (R Z1128 u70 70) u94 94) u118 118),(R (R (R Z1128 u70 70) u94 94) u118 118)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R Z4990 u32 32) u96 96),(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,⟨Z2417,(R (R Z5441 u32 32) u96 96),Z2417,Z2417⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨Z1288,Z3858,Z1288,Z1288⟩,⟨(R u7 Z1987 7),(R (R Z5243 u32 32) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2538 121),(R (R Z5517 u32 32) u96 96),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u1 Z823 1),Z3326,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u84 Z1428 84),(R (R u69 (R Z4072 u32 32) 69) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2121 121),(R (R Z5342 u32 32) u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u84 Z2696 84),(R (R Z5621 u32 32) u96 96),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u84 Z1007 84),Z3564,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z4832 u32 32) u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2278,Z5381,Z2278,Z2278⟩,⟨Z2836,(R (R Z6879 u44 44) u52 52),Z2836,Z2836⟩⟩⟩,⟨⟨⟨(R u74 Z478 74),(R u57 Z3020 57),(R (R (R Z7764 u28 28) u44 44) u52 52),(R u74 Z478 74)⟩,⟨(R u7 Z1139 7),Z3778,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R Z5209 u32 32) u96 96),(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨(R (R Z2452 u79 79) u103 103),Z5476,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩⟩,⟨⟨(R u7 Z713 7),(R u128 Z3115 128),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1336 u94 94) u122 122),Z3862,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u36 Z2041 36),Z5261,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5599 u32 32) u96 96),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z886 u20 20),Z3341,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1443 u96 96),(R (R u69 (R Z4372 u32 32) 69) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R Z5346 u32 32) u96 96),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z5631 u32 32) u96 96),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z1032,Z3611,Z1032,Z1032⟩,⟨(R Z1577 u32 32),(R (R Z4924 u32 32) u96 96),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5401,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u120 120),(R Z7276 u52 52),(R (R (R Z2875 u87 87) u103 103) u120 120),(R (R (R Z2875 u87 87) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u74 (R (R Z487 u66 66) u73 73) 74),(R u57 Z3031 57),(R (R Z7849 u44 44) u52 52),(R u74 (R (R Z487 u66 66) u73 73) 74)⟩,⟨Z1235,Z3805,Z1235,Z1235⟩,⟨(R u36 Z1825 36),(R (R Z5222 u32 32) u96 96),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u128 Z2497 128),Z5499,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨Z776,(R (R Z3233 u61 61) u64 64),Z776,Z776⟩,⟨(R Z1364 u28 28),Z3868,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z5296,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z5607 u32 32) u96 96),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z908,Z3388,Z908,Z908⟩,⟨(R (R (R Z1496 u77 77) u94 94) u125 125),(R (R u69 (R Z4432 u32 32) 69) u96 96),(R (R (R Z1496 u77 77) u94 94) u125 125),(R (R (R Z1496 u77 77) u94 94) u125 125)⟩,⟨(R Z2213 u44 44),(R (R Z5351 u32 32) u96 96),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125),(R (R Z5638 u32 32) u96 96),(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125),(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125)⟩⟩,⟨⟨(R u30 Z1078 30),Z3712,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R Z4980 u32 32) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),(R (R Z5432 u32 32) u96 96),(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R Z7484 u44 44) u52 52),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7648 u28 28) u44 44) u85 85),(R u1 Z45 1)⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),Z3739,(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨(R u36 Z1726 36),(R (R Z4986 u32 32) u96 96),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2408,(R (R Z5437 u32 32) u96 96),Z2408,Z2408⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R u121 Z3060 121),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u121 Z1265 121),Z3830,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R (R Z1975 u70 70) u101 101) u110 110) u118 118),(R (R Z5240 u32 32) u96 96),(R (R (R (R Z1975 u70 70) u101 101) u110 110) u118 118),(R (R (R (R Z1975 u70 70) u101 101) u110 110) u118 118)⟩,⟨(R u57 Z2512 57),(R (R Z5514 u32 32) u96 96),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R u128 (R u126 Z3302 126) 128),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1391,Z3883,Z1391,Z1391⟩,⟨(R u57 Z2095 57),Z5323,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2655,(R (R Z5616 u32 32) u96 96),Z2655,Z2655⟩⟩,⟨⟨(R u84 Z952 84),Z3519,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z4771 u32 32) u96 96),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2271,Z5375,Z2271,Z2271⟩,⟨(R u56 Z2828 56),(R (R Z5652 u32 32) u96 96),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u121 Z2963 121),(R (R (R Z7757 u28 28) u52 52) u101 101),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u7 Z1132 7),Z3762,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z5193,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,⟨Z2428,(R (R Z5442 u32 32) u96 96),Z2428,Z2428⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R u30 Z1293 30),Z3859,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u7 Z1997 7),(R (R Z5245 u32 32) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2544 121),(R (R Z5519 u32 32) u96 96),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z864,Z3335,Z864,Z864⟩,⟨(R u84 Z1429 84),(R u69 Z4192 69),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5343 u32 32) u96 96),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u84 Z2701 84),(R (R Z5626 u32 32) u96 96),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u84 Z1009 84),Z3572,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1553,(R (R Z4833 u32 32) u96 96),Z1553,Z1553⟩,⟨(R Z2292 u100 100),Z5390,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z2838,(R (R (R Z6997 u28 28) u44 44) u70 70),Z2838,Z2838⟩⟩⟩,⟨⟨⟨(R u74 Z479 74),(R u57 Z3021 57),(R (R Z7813 u44 44) u52 52),(R u74 Z479 74)⟩,⟨(R u7 Z1146 7),Z3780,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5214,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5477,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R u128 Z3116 128),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1341,Z3863,Z1341,Z1341⟩,⟨(R u56 (R u36 Z2042 36) 56),Z5266,(R u56 (R u36 Z2042 36) 56),(R u56 (R u36 Z2042 36) 56)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5602 u32 32) u96 96),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u84 Z901 84),Z3382,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1447,(R u69 Z4380 69),Z1447,Z1447⟩,⟨(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R Z5347 u32 32) u96 96),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5632 u32 32) u96 96),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z1044 u5 5),Z3675,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1592,(R (R Z4939 u32 32) u96 96),Z1592,Z1592⟩,⟨(R (R (R Z2342 u101 101) u110 110) u125 125),Z5413,(R (R (R Z2342 u101 101) u110 110) u125 125),(R (R (R Z2342 u101 101) u110 110) u125 125)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u120 120),(R (R Z7288 u44 44) u52 52),(R (R (R Z2876 u87 87) u103 103) u120 120),(R (R (R Z2876 u87 87) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u74 (R (R Z490 u66 66) u73 73) 74),(R u57 Z3032 57),(R u74 (R (R Z490 u66 66) u73 73) 74),(R u74 (R (R Z490 u66 66) u73 73) 74)⟩,⟨(R u57 Z1239 57),Z3806,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1879,(R (R Z5236 u32 32) u96 96),Z1879,Z1879⟩,⟨(R u128 Z2500 128),Z5502,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z3234 u61 61) u64 64),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1365 u28 28),Z3875,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120),Z5308,(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120),(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120)⟩,⟨Z2613,(R (R Z5608 u32 32) u96 96),Z2613,Z2613⟩⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z3437,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R (R u69 (R Z4440 u32 32) 69) u96 96),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125)⟩,⟨(R Z2214 u44 44),Z5363,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125),(R (R Z5639 u32 32) u96 96),(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125),(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125)⟩⟩,⟨⟨(R u30 Z1081 30),Z3713,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1712,(R (R Z4981 u32 32) u96 96),Z1712,Z1712⟩,⟨(R (R (R Z2347 u77 77) u101 101) u125 125),(R (R Z5433 u32 32) u96 96),(R (R (R Z2347 u77 77) u101 101) u125 125),(R (R (R Z2347 u77 77) u101 101) u125 125)⟩,⟨(R u57 Z2939 57),(R (R Z7527 u28 28) u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R u121 Z2956 121),(R (R (R Z7650 u28 28) u52 52) u85 85),Z141⟩,⟨(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),Z3756,(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118),(R (R (R (R Z1126 u70 70) u85 85) u94 94) u118 118)⟩,⟨Z1729,(R (R Z4987 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2413,(R (R Z5438 u32 32) u96 96),Z2413,Z2413⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z3071,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u121 Z1268 121),Z3833,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z1976 u70 70) u110 110) u118 118),(R (R Z5241 u32 32) u96 96),(R (R (R Z1976 u70 70) u110 110) u118 118),(R (R (R Z1976 u70 70) u110 110) u118 118)⟩,⟨(R u57 Z2518 57),(R (R Z5515 u32 32) u96 96),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u1 Z814 1),(R u128 (R (R Z3315 u96 96) u120 120) 128),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1392,Z3885,Z1392,Z1392⟩,⟨(R u121 Z2112 121),(R (R Z5327 u32 32) u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2659,(R (R Z5619 u32 32) u96 96),Z2659,Z2659⟩⟩,⟨⟨(R u84 Z997 84),Z3545,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z4800 u32 32) u96 96),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2272,Z5378,Z2272,Z2272⟩,⟨(R u56 Z2829 56),Z5797,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7759 u28 28) u44 44),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z3763,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z1773 36),(R (R Z5195 u32 32) u96 96),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2433,Z5459,Z2433,Z2433⟩⟩,⟨⟨Z652,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z652,Z652⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z3860,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2030,(R (R Z5246 u32 32) u96 96),Z2030,Z2030⟩,⟨Z2560,(R (R Z5520 u32 32) u96 96),Z2560,Z2560⟩⟩,⟨⟨Z873,Z3337,Z873,Z873⟩,⟨(R u84 Z1434 84),(R (R u69 (R Z4204 u32 32) 69) u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R (R Z5344 u32 32) u96 96),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58)⟩,⟨(R u84 Z2707 84),(R (R Z5627 u32 32) u96 96),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u84 Z1016 84),Z3579,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1566,(R (R Z4834 u32 32) u96 96),Z1566,Z1566⟩,⟨(R Z2293 u100 100),Z5393,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z2862,(R (R Z7253 u28 28) u44 44),Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u74 Z482 74),(R u57 Z3022 57),(R (R Z7828 u44 44) u52 52),(R u74 Z482 74)⟩,⟨Z1182,Z3789,Z1182,Z1182⟩,⟨(R u36 Z1819 36),Z5215,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5494,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z3121 u122 122),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1355,Z3864,Z1355,Z1355⟩,⟨(R u56 Z2044 56),Z5285,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z5603 u32 32) u96 96),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u84 Z903 84),Z3384,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1461,(R u69 Z4392 69),Z1461,Z1461⟩,⟨(R u74 Z2171 74),(R (R Z5348 u32 32) u96 96),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R (R Z2766 u101 101) u118 118) u125 125),(R (R Z5633 u32 32) u96 96),(R (R (R Z2766 u101 101) u118 118) u125 125),(R (R (R Z2766 u101 101) u118 118) u125 125)⟩⟩,⟨⟨Z1076,Z3708,Z1076,Z1076⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z4953 u32 32) u96 96),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R (R Z2344 u77 77) u110 110) u125 125),Z5414,(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z2344 u77 77) u110 110) u125 125)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R (R Z7360 u28 28) u52 52) u77 77),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩⟩,⟨⟨⟨Z503,(R u57 Z3034 57),Z503,Z503⟩,⟨(R u57 Z1248 57),Z3823,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5237 u32 32) u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2502 u110 110),Z5505,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z797,(R u128 Z3246 128),Z797,Z797⟩,⟨Z1370,Z3880,Z1370,Z1370⟩,⟨Z2083,(R (R Z5314 u32 32) u96 96),Z2083,Z2083⟩,⟨(R Z2634 u52 52),(R (R Z5611 u32 32) u96 96),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z917,Z3469,Z917,Z917⟩,⟨(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R (R u69 (R Z4444 u32 32) 69) u96 96),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125)⟩,⟨Z2238,Z5366,Z2238,Z2238⟩,⟨Z2825,(R (R Z5642 u32 32) u96 96),Z2825,Z2825⟩⟩,⟨⟨Z1082,Z3716,Z1082,Z1082⟩,⟨(R u36 Z1715 36),(R (R Z4982 u32 32) u96 96),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2401,(R (R Z5434 u32 32) u96 96),Z2401,Z2401⟩,⟨(R u57 Z2940 57),(R (R Z7562 u44 44) u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u36 Z159 36),(R u121 Z2957 121),(R (R Z7737 u28 28) u44 44),(R u36 Z159 36)⟩,⟨(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118),Z3759,(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118),(R (R (R (R Z1127 u70 70) u85 85) u94 94) u118 118)⟩,⟨Z1755,(R (R Z4989 u32 32) u96 96),Z1755,Z1755⟩,⟨Z2415,(R (R Z5439 u32 32) u96 96),Z2415,Z2415⟩⟩,⟨⟨Z546,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z546,Z546⟩,⟨(R u121 Z1274 121),Z3835,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1986 7),(R (R Z5242 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2535 121),(R (R Z5516 u32 32) u96 96),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u1 Z817 1),Z3319,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u84 Z1422 84),(R (R u69 (R Z4000 u32 32) 69) u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2115 121),(R (R Z5341 u32 32) u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2694,(R (R Z5620 u32 32) u96 96),Z2694,Z2694⟩⟩,⟨⟨(R u84 Z1004 84),Z3546,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z4828 u32 32) u96 96),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2275,Z5380,Z2275,Z2275⟩,⟨(R u56 Z2830 56),(R Z6802 u44 44),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩⟩,⟨⟨⟨(R u7 Z344 7),(R u57 Z3019 57),(R (R Z7761 u28 28) u52 52),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),Z3776,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z5200,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩,⟨Z2439,Z5475,Z2439,Z2439⟩⟩,⟨⟨(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),(R u128 Z3114 128),(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110),(R (R (R (R Z702 u70 70) u77 77) u94 94) u110 110)⟩,⟨(R u74 Z1317 74),Z3861,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u56 (R u36 Z2036 36) 56),Z5260,(R u56 (R u36 Z2036 36) 56),(R u56 (R u36 Z2036 36) 56)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5598 u32 32) u96 96),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z882,Z3339,Z882,Z882⟩,⟨(R u84 Z1440 84),(R (R u69 (R Z4264 u32 32) 69) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2160 u10 10) u44 44) u58 58),(R (R Z5345 u32 32) u96 96),(R (R (R Z2160 u10 10) u44 44) u58 58),(R (R (R Z2160 u10 10) u44 44) u58 58)⟩,⟨(R (R Z2713 u100 100) u120 120),(R (R Z5628 u32 32) u96 96),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u84 Z1017 84),Z3610,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1574 u32 32),Z4884,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2310,Z5395,Z2310,Z2310⟩,⟨(R (R Z2872 u103 103) u120 120),(R (R Z7255 u28 28) u52 52),(R (R Z2872 u103 103) u120 120),(R (R Z2872 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u74 Z485 74),(R u57 Z3029 57),(R (R (R Z7838 u44 44) u52 52) u101 101),(R u74 Z485 74)⟩,⟨(R (R Z1203 u20 20) u32 32),Z3803,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u36 Z1822 36),Z5218,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u128 Z2490 128),Z5495,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨Z771,(R (R Z3232 u61 61) u64 64),Z771,Z771⟩,⟨(R Z1363 u28 28),Z3866,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u56 (R u36 Z2047 36) 56),Z5290,(R u56 (R u36 Z2047 36) 56),(R u56 (R u36 Z2047 36) 56)⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z5604 u32 32) u96 96),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u84 Z905 84),Z3386,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R u69 Z4408 69),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5350 u32 32) u96 96),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R Z5634 u32 32) u96 96),(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R (R Z2767 u85 85) u118 118) u125 125)⟩⟩,⟨⟨Z1077,Z3710,Z1077,Z1077⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R Z4966 u32 32) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),(R (R Z5418 u32 32) u96 96),(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R (R Z7393 u44 44) u52 52) u77 77),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩⟩,⟨⟨⟨Z529,(R u121 Z3046 121),Z529,Z529⟩,⟨(R u57 Z1250 57),Z3827,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z1971 u101 101) u110 110) u118 118),(R (R Z5238 u32 32) u96 96),(R (R (R Z1971 u101 101) u110 110) u118 118),(R (R (R Z1971 u101 101) u110 110) u118 118)⟩,⟨Z2507,(R (R Z5510 u32 32) u96 96),Z2507,Z2507⟩⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R u128 (R u126 Z3291 126) 128),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z1379,Z3881,Z1379,Z1379⟩,⟨(R u57 Z2086 57),Z5318,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2635 u52 52),(R (R Z5612 u32 32) u96 96),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z935,Z3489,Z935,Z935⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R u69 (R Z4456 u32 32) 69) u96 96),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2239,Z5371,Z2239,Z2239⟩,⟨(R u56 Z2826 56),(R (R Z5643 u32 32) u96 96),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u30 Z1087 30),Z3737,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u36 Z1723 36),(R (R Z4984 u32 32) u96 96),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2404,(R (R Z5435 u32 32) u96 96),Z2404,Z2404⟩,⟨(R u57 Z2945 57),(R Z7563 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10482 ok10482)
